import QMA1D.ResponseSparseOperator
import QMA1D.ResponseFullRow

/-! A bounded number of local terms determines each inverse-action witness row. -/

namespace QMA1D

open Matrix

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

set_option allowUnsafeReducibility true in
attribute [local reducible] referenceChainLength

/-- The ordered bit string of a numerical response row. -/
def responseRowBits (i : Fin 65472) : SpinConfig 2 16 :=
  (responseSpinNumbering 16).symm (responseCertificateFullRow i)

theorem responseRowBits_physical (x : ResponseExcitedState) :
    responseRowBits (responseCertificateRowEquiv x) = responseExcitedCoordinates x := by
  unfold responseRowBits
  rw [responseCertificateFullRow_physical]
  exact (responseSpinNumbering 16).symm_apply_apply _

private theorem response_reduced_row_iff (z : SpinConfig 2 16) (j : Fin 65472) :
    responseCertificateReducedRow (responseSpinNumbering 16 z) = some j ↔ z = responseRowBits j := by
  constructor
  · intro h
    have hh := responseCertificateReducedRow_some h
    exact (responseSpinNumbering 16).injective (hh.symm.trans ((responseSpinNumbering 16).apply_symm_apply _).symm)
  · rintro rfl
    simp only [responseRowBits, Equiv.apply_symm_apply, responseCertificateReducedRow_full]

/-- A column reached by changing the bit on a one-site term's support. -/
def responseFieldNeighbor (i : Fin 65472) (q : Fin 16) (t : Fin 2) : Option (Fin 65472) :=
  responseCertificateReducedRow (responseSpinNumbering 16 (Function.update (responseRowBits i) q t))

private def responseUpdateBond (x : SpinConfig 2 16) (b : Fin 15)
    (t : Fin 2 × Fin 2) : SpinConfig 2 16 :=
  Function.update (Function.update x (bondLeft b) t.1) (bondRight b) t.2

/-- A column reached by changing the two bits on a bond term's support. -/
def responseBondNeighbor (i : Fin 65472) (b : Fin 15) (t : Fin 2 × Fin 2) :
    Option (Fin 65472) :=
  responseCertificateReducedRow (responseSpinNumbering 16 (responseUpdateBond (responseRowBits i) b t))

private theorem response_bond_sites_ne (b : Fin 15) : bondLeft (n := 16) b ≠ bondRight b := by
  intro h
  have hh := congrArg Fin.val h
  change b.val = b.val + 1 at hh
  omega

private theorem response_field_neighbor_iff (i j : Fin 65472) (q : Fin 16) (t : Fin 2) :
    responseFieldNeighbor i q t = some j ↔
      (∀ k : {k // k ≠ q}, responseRowBits i k = responseRowBits j k) ∧ t = responseRowBits j q := by
  rw [responseFieldNeighbor, response_reduced_row_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro k
      simpa only [Function.update_of_ne k.property] using congrFun h k.val
    · simpa only [Function.update_self] using congrFun h q
  · rintro ⟨h, ht⟩
    funext k
    by_cases hk : k = q
    · subst k
      rwa [Function.update_self]
    · rw [Function.update_of_ne hk]
      exact h ⟨k, hk⟩

private theorem response_bond_neighbor_iff (i j : Fin 65472) (b : Fin 15) (t : Fin 2 × Fin 2) :
    responseBondNeighbor i b t = some j ↔
      (∀ k, k ≠ bondLeft b → k ≠ bondRight b → responseRowBits i k = responseRowBits j k) ∧
        t = (responseRowBits j (bondLeft b), responseRowBits j (bondRight b)) := by
  rw [responseBondNeighbor, response_reduced_row_iff]
  let l := bondLeft (n := 16) b
  let r := bondRight (n := 16) b
  have hlr : l ≠ r := response_bond_sites_ne b
  change Function.update (Function.update (responseRowBits i) l t.1) r t.2 = responseRowBits j ↔
    (∀ k, k ≠ l → k ≠ r → responseRowBits i k = responseRowBits j k) ∧
      t = (responseRowBits j l, responseRowBits j r)
  constructor
  · intro h
    refine ⟨?_, Prod.ext ?_ ?_⟩
    · intro k hkl hkr
      simpa only [Function.update_of_ne hkr, Function.update_of_ne hkl] using congrFun h k
    · simpa only [Function.update_of_ne hlr, Function.update_self] using congrFun h l
    · simpa only [Function.update_self] using congrFun h r
  · rintro ⟨h, rfl⟩
    funext k
    by_cases hkr : k = r
    · subst k
      exact Function.update_self _ _ _
    · rw [Function.update_of_ne hkr]
      by_cases hkl : k = l
      · subst k
        exact Function.update_self _ _ _
      · rw [Function.update_of_ne hkl]
        exact h k hkl hkr

/-- A Gaussian-integer entry of the certificate's non-scalar operator. Each sum has
only the local bits as candidates for change. -/
def responseIntegerStencil : Matrix (Fin 65472) (Fin 65472) GaussianInt :=
  fun i j =>
    (∑ b : Fin 15, ∑ t : Fin 2 × Fin 2, if responseBondNeighbor i b t = some j then
      responseCertificateBondPair b (responseRowBits i (bondLeft b), responseRowBits i (bondRight b)) t
      else 0) +
    ∑ q : Fin 16, ∑ t : Fin 2, if responseFieldNeighbor i q t = some j then
      responseCertificateField q (responseRowBits i q) t else 0

noncomputable section

private theorem response_local_stencil_eq {α : Type*} [Fintype α] [DecidableEq α]
    (P : Prop) [Decidable P] (entry : α → GaussianInt) (s : α) :
    ((∑ t, if P ∧ t = s then entry t else 0 : GaussianInt) : ℂ) =
      if P then (entry s : ℂ) else 0 := by
  by_cases h : P
  · rw [ite_eq_left h, Finset.sum_eq_single s]
    · rw [ite_eq_left ⟨h, rfl⟩]
    · intro t _ ht
      exact ite_eq_right (fun hs => ht hs.2)
    · intro hs
      exact (hs (Finset.mem_univ _)).elim
  · simp only [h, false_and, ite_false, Finset.sum_const_zero, map_zero]

private theorem response_field_stencil_eq (i j : Fin 65472) (q : Fin 16) :
    ((∑ t : Fin 2, if responseFieldNeighbor i q t = some j then
      responseCertificateField q (responseRowBits i q) t else 0 : GaussianInt) : ℂ) =
    embedSite q ((responseCertificateField q).map GaussianInt.toComplex)
      (responseRowBits i) (responseRowBits j) := by
  rw [← liftSite_eq_embedSite, liftSite_apply_spectators]
  simp only [Matrix.map_apply, response_field_neighbor_iff]
  exact response_local_stencil_eq
    (∀ k : {k // k ≠ q}, responseRowBits i k = responseRowBits j k)
    (responseCertificateField q (responseRowBits i q)) (responseRowBits j q)

private theorem response_bond_stencil_eq (i j : Fin 65472) (b : Fin 15) :
    ((∑ t : Fin 2 × Fin 2, if responseBondNeighbor i b t = some j then
      responseCertificateBondPair b (responseRowBits i (bondLeft b), responseRowBits i (bondRight b)) t
        else 0 : GaussianInt) : ℂ) =
    embedBond b ((responseCertificateBondPair b).map GaussianInt.toComplex)
      (responseRowBits i) (responseRowBits j) := by
  rw [← liftSitePair_embedBond (n := 16) (d := 2) b (response_bond_sites_ne b), liftSitePair_apply]
  simp only [Matrix.map_apply]
  let t₀ := (responseRowBits j (bondLeft b), responseRowBits j (bondRight b))
  by_cases h : ∀ k : Fin 16, k ≠ bondLeft b → k ≠ bondRight b → responseRowBits i k = responseRowBits j k
  · rw [ite_eq_left h, Finset.sum_eq_single t₀]
    · rw [ite_eq_left ((response_bond_neighbor_iff i j b t₀).mpr ⟨h, rfl⟩)]
    · intro t _ ht
      exact ite_eq_right (fun hs => ht ((response_bond_neighbor_iff i j b t).mp hs).2)
    · simp
  · rw [ite_eq_right h]
    rw [Finset.sum_eq_zero (fun t _ =>
      ite_eq_right (fun hs => h ((response_bond_neighbor_iff i j b t).mp hs).1)), map_zero]

/-- The local stencil and the exact dyadic scalar reproduce the physical operator
after reindexing it into the numerical witness order. -/
theorem responseDyadicHamiltonian_reindex_stencil :
    (responseDyadicHamiltonian responseCalibrationEnergy).submatrix responseCertificateRowEquiv.symm
      responseCertificateRowEquiv.symm =
      responseIntegerStencil.map GaussianInt.toComplex +
        ((responseCertificateShiftNum : ℂ) / 2 ^ 256) • 1 := by
  rw [responseDyadicHamiltonian_eq_certificate]
  apply Matrix.ext
  intro i j
  have hi : responseExcitedCoordinates (responseCertificateRowEquiv.symm i) = responseRowBits i := by
    rw [← responseRowBits_physical, Equiv.apply_symm_apply]
  have hj : responseExcitedCoordinates (responseCertificateRowEquiv.symm j) = responseRowBits j := by
    rw [← responseRowBits_physical, Equiv.apply_symm_apply]
  have hNum : (responseIntegerStencil i j : ℂ) =
      (∑ b : Fin 15, embedBond b ((responseCertificateBondPair b).map GaussianInt.toComplex)
        (responseRowBits i) (responseRowBits j)) +
      ∑ q : Fin 16, embedSite q ((responseCertificateField q).map GaussianInt.toComplex)
        (responseRowBits i) (responseRowBits j) := by
    unfold responseIntegerStencil
    rw [map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [map_sum]
      exact Finset.sum_congr rfl fun b _ => response_bond_stencil_eq i j b
    · rw [map_sum]
      exact Finset.sum_congr rfl fun q _ => response_field_stencil_eq i j q
  simp only [Matrix.submatrix_apply, hi, hj, responseCertificateSpinOperator, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sum_apply, Matrix.map_apply, hNum]
  have hOne : (1 : Matrix (SpinConfig 2 16) (SpinConfig 2 16) ℂ) (responseRowBits i) (responseRowBits j)
      = (1 : Matrix (Fin 65472) (Fin 65472) ℂ) i j := by
    have hInj : Function.Injective responseRowBits := by
      intro r s h
      have hh := congrArg (responseSpinNumbering 16) h
      simp only [responseRowBits, Equiv.apply_symm_apply] at hh
      have hh' := congrArg responseCertificateReducedRow hh
      simpa only [responseCertificateReducedRow_full, Option.some.injEq] using hh'
    simp only [Matrix.one_apply, hInj.eq_iff]
  rw [hOne]
  exact (add_assoc _ _ _).trans (add_comm _ _)

end

end QMA1D
