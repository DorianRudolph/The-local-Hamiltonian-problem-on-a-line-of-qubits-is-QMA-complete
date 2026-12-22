import QMA1D.SecondOrderSchur
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Count spectral values by intersecting subspaces with opposite Rayleigh bounds. -/

namespace QMA1D

open Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def selectedEigenColumns {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ι → Prop) :
    Matrix ι {i // p i} ℂ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℂ).submatrix (Equiv.refl ι) Subtype.val

private theorem selectedEigenColumns_isometry {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ι → Prop)
    [DecidablePred p] : (selectedEigenColumns hA p)ᴴ * selectedEigenColumns hA p = 1 := by
  let U : Matrix ι ι ℂ := ↑hA.eigenvectorUnitary
  let e : {i // p i} ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  change (U.submatrix (Equiv.refl ι) e)ᴴ * U.submatrix (Equiv.refl ι) e = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hU, Matrix.submatrix_one_embedding]

private theorem selectedEigenColumns_intertwine {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ι → Prop)
    [DecidablePred p] :
    A * selectedEigenColumns hA p =
      selectedEigenColumns hA p * Matrix.diagonal (fun j : {i // p i} => (hA.eigenvalues j.val : ℂ)) := by
  ext i j : 1
  rw [Matrix.mul_diagonal]
  have h := congrFun (hA.mulVec_eigenvectorBasis j.val) i
  let u := fun k => (hA.eigenvectorUnitary : Matrix ι ι ℂ) k j.val
  have he : (A *ᵥ u) i = (hA.eigenvalues j.val : ℂ) * u i := by
    simpa only [u, hA.eigenvectorUnitary_apply, Pi.smul_apply, Complex.real_smul] using h
  change (A *ᵥ u) i = u i * (hA.eigenvalues j.val : ℂ)
  exact he.trans (mul_comm _ _)

private theorem selectedEigenColumns_norm {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ι → Prop)
    [DecidablePred p] (x : {i // p i} → ℂ) :
    vecNormSq (selectedEigenColumns hA p *ᵥ x) = vecNormSq x := by
  simp only [vecNormSq, innerVec_mulVec_conjTranspose, Matrix.mulVec_mulVec,
    selectedEigenColumns_isometry, Matrix.one_mulVec]

private theorem selectedEigenColumns_rayleigh {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ι → Prop)
    [DecidablePred p] (x : {i // p i} → ℂ) :
    rayleigh A (selectedEigenColumns hA p *ᵥ x) = ∑ j : {i // p i}, hA.eigenvalues j.val * Complex.normSq (x j) := by
  let U := selectedEigenColumns hA p
  let D := Matrix.diagonal (fun j : {i // p i} => (hA.eigenvalues j.val : ℂ))
  have h : rayleigh A (U *ᵥ x) = rayleigh D x := by
    have hUD : A * U = U * D := selectedEigenColumns_intertwine hA p
    have hU : Uᴴ * U = 1 := selectedEigenColumns_isometry hA p
    unfold rayleigh
    rw [Matrix.mulVec_mulVec, hUD, ← Matrix.mulVec_mulVec, innerVec_mulVec_conjTranspose,
      Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  rw [show selectedEigenColumns hA p = U from rfl, h]
  simp only [D, rayleigh, Matrix.mulVec_diagonal, innerVec, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (star (x j) * ((hA.eigenvalues j.val : ℂ) * x j)).re = _
  have he : star (x j) * ((hA.eigenvalues j.val : ℂ) * x j) =
      (hA.eigenvalues j.val : ℂ) * (Complex.normSq (x j) : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]
    change star (x j) * ((hA.eigenvalues j.val : ℂ) * x j) =
      (hA.eigenvalues j.val : ℂ) * (star (x j) * x j)
    ring
  rw [he, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem selectedEigenColumns_finrank {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (p : ι → Prop)
    [DecidablePred p] :
    Module.finrank ℂ (LinearMap.range (selectedEigenColumns hA p).mulVecLin) = Fintype.card {i // p i} := by
  let U := selectedEigenColumns hA p
  have hU : Uᴴ * U = 1 := selectedEigenColumns_isometry hA p
  have hLeft (x : {i // p i} → ℂ) : Uᴴ *ᵥ (U *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have hInj : Function.Injective U.mulVecLin := (show Function.LeftInverse Uᴴ.mulVec U.mulVec from hLeft).injective
  rw [show selectedEigenColumns hA p = U from rfl, LinearMap.finrank_range_of_inj hInj,
    Module.finrank_fintype_fun_eq_card]

private theorem coord_nonzero_of_vec_ne_zero {κ : Type*} (x : κ → ℂ) (hx : x ≠ 0) : ∃ j, x j ≠ 0 := by
  classical
  by_contra hn
  push_neg at hn
  exact hx (funext hn)

/-- A subspace with Rayleigh energy at most `b` supplies that many eigenvalues at most `b`. -/
theorem finrank_le_card_eigenvalues_le {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (S : Submodule ℂ (ι → ℂ)) (b : ℝ)
    (hS : ∀ x ∈ S, rayleigh A x ≤ b * vecNormSq x) :
    haveI : DecidablePred (fun i => hA.eigenvalues i ≤ b) := Classical.decPred _
    Module.finrank ℂ S ≤ Fintype.card {i // hA.eigenvalues i ≤ b} := by
  classical
  let p (i : ι) := ¬ hA.eigenvalues i ≤ b
  let U := selectedEigenColumns hA p
  let T := LinearMap.range U.mulVecLin
  have hDisjoint : Disjoint S T := by
    apply Submodule.disjoint_def.mpr
    intro y hyS hyT
    by_contra hy
    obtain ⟨x, rfl⟩ := hyT
    have hx : x ≠ 0 := by intro h; exact hy (by simp [h])
    obtain ⟨j, hj⟩ := coord_nonzero_of_vec_ne_zero x hx
    have hUpper := hS (U *ᵥ x) hyS
    have hLower : (∑ i : {i // p i}, b * Complex.normSq (x i)) <
        ∑ i : {i // p i}, hA.eigenvalues i.val * Complex.normSq (x i) :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (lt_of_not_ge i.property).le (Complex.normSq_nonneg _))
        ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_right (lt_of_not_ge j.property) (Complex.normSq_pos.mpr hj)⟩
    rw [show U = selectedEigenColumns hA p from rfl, selectedEigenColumns_rayleigh, selectedEigenColumns_norm,
      vecNormSq_sum_normSq, Finset.mul_sum] at hUpper
    exact (not_lt_of_ge hUpper) hLower
  have hDim := Submodule.finrank_add_finrank_le_of_disjoint hDisjoint
  change Module.finrank ℂ S + Module.finrank ℂ (LinearMap.range (selectedEigenColumns hA p).mulVecLin) ≤
    Module.finrank ℂ (ι → ℂ) at hDim
  rw [selectedEigenColumns_finrank, Module.finrank_fintype_fun_eq_card] at hDim
  have hp := Fintype.card_subtype_compl (fun i : ι => hA.eigenvalues i ≤ b)
  change Fintype.card {i : ι // p i} = _ at hp
  have hCard := Fintype.card_subtype_le (p := fun i : ι => hA.eigenvalues i ≤ b)
  omega

/-- A subspace with Rayleigh energy at least `b` supplies that many eigenvalues at least `b`. -/
theorem finrank_le_card_eigenvalues_ge {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (S : Submodule ℂ (ι → ℂ)) (b : ℝ)
    (hS : ∀ x ∈ S, b * vecNormSq x ≤ rayleigh A x) :
    haveI : DecidablePred (fun i => b ≤ hA.eigenvalues i) := Classical.decPred _
    Module.finrank ℂ S ≤ Fintype.card {i // b ≤ hA.eigenvalues i} := by
  classical
  let p (i : ι) := ¬ b ≤ hA.eigenvalues i
  let U := selectedEigenColumns hA p
  let T := LinearMap.range U.mulVecLin
  have hDisjoint : Disjoint S T := by
    apply Submodule.disjoint_def.mpr
    intro y hyS hyT
    by_contra hy
    obtain ⟨x, rfl⟩ := hyT
    have hx : x ≠ 0 := by intro h; exact hy (by simp [h])
    obtain ⟨j, hj⟩ := coord_nonzero_of_vec_ne_zero x hx
    have hLower := hS (U *ᵥ x) hyS
    have hUpper : (∑ i : {i // p i}, hA.eigenvalues i.val * Complex.normSq (x i)) <
        ∑ i : {i // p i}, b * Complex.normSq (x i) :=
      Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_right (lt_of_not_ge i.property).le (Complex.normSq_nonneg _))
        ⟨j, Finset.mem_univ _, mul_lt_mul_of_pos_right (lt_of_not_ge j.property) (Complex.normSq_pos.mpr hj)⟩
    rw [show U = selectedEigenColumns hA p from rfl, selectedEigenColumns_rayleigh, selectedEigenColumns_norm,
      vecNormSq_sum_normSq, Finset.mul_sum] at hLower
    exact (not_lt_of_ge hLower) hUpper
  have hDim := Submodule.finrank_add_finrank_le_of_disjoint hDisjoint
  change Module.finrank ℂ S + Module.finrank ℂ (LinearMap.range (selectedEigenColumns hA p).mulVecLin) ≤
    Module.finrank ℂ (ι → ℂ) at hDim
  rw [selectedEigenColumns_finrank, Module.finrank_fintype_fun_eq_card] at hDim
  have hp := Fintype.card_subtype_compl (fun i : ι => b ≤ hA.eigenvalues i)
  change Fintype.card {i : ι // p i} = _ at hp
  have hCard := Fintype.card_subtype_le (p := fun i : ι => b ≤ hA.eigenvalues i)
  omega

end

end QMA1D
