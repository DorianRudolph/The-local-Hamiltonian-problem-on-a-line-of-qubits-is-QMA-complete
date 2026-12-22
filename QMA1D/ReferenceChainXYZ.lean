import QMA1D.ReferenceCoefficients

/-! Identification of the positive block reference Hamiltonian with the ordered XYZ coefficients. -/

namespace QMA1D

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

private abbrev RefSpinMatrix (m : ℕ) :=
  Matrix (SpinConfig 2 (referenceChainLength m)) (SpinConfig 2 (referenceChainLength m)) ℂ

private abbrev ReferenceBondTag (m : ℕ) :=
  (Fin (m + 1) × Fin 2) ⊕ ((Fin m × Fin 9) ⊕ (Fin m × Bool))

private def referenceBondOfTag {m : ℕ} : ReferenceBondTag m → Fin (referenceChainLength m - 1)
  | .inl (c, e) => referencePhysicalBond (.inl c) e
  | .inr (.inl (e, b)) => referencePhysicalBond (.inr e) b
  | .inr (.inr (e, right)) => referenceContactBond e right

private theorem referenceBondOfTag_bijective (m : ℕ) :
    Function.Bijective (referenceBondOfTag (m := m)) := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  constructor
  · intro j
    have hj : j.val < 13 * m + 3 - 1 := j.isLt
    have hr : j.val % 13 < 13 := Nat.mod_lt _ (by decide)
    by_cases h : j.val % 13 < 2
    · let c : Fin (m + 1) := ⟨j.val / 13, by omega⟩
      let e : Fin 2 := ⟨j.val % 13, h⟩
      refine ⟨.inl (c, e), Fin.ext ?_⟩
      change 13 * (j.val / 13) + j.val % 13 = j.val
      omega
    · let e : Fin m := ⟨j.val / 13, by omega⟩
      by_cases h₂ : j.val % 13 = 2
      · refine ⟨.inr (.inr (e, false)), Fin.ext ?_⟩
        change 13 * (j.val / 13) + 2 = j.val
        omega
      by_cases h₁₂ : j.val % 13 = 12
      · refine ⟨.inr (.inr (e, true)), Fin.ext ?_⟩
        change 13 * (j.val / 13) + 12 = j.val
        omega
      · let b : Fin 9 := ⟨j.val % 13 - 3, by omega⟩
        refine ⟨.inr (.inl (e, b)), Fin.ext ?_⟩
        change 13 * (j.val / 13) + 3 + (j.val % 13 - 3) = j.val
        omega
  · rw [Fintype.card_fin]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      referenceChainLength]
    omega

private def referenceBondEquiv (m : ℕ) : ReferenceBondTag m ≃ Fin (referenceChainLength m - 1) :=
  Equiv.ofBijective referenceBondOfTag (referenceBondOfTag_bijective m)

private def referenceBlockXYZ {m : ℕ} (b : ReferenceBlock m) : XYZChain (referenceBlockLength b) :=
  match b with
  | .inl _ => { physicalCoreXYZ with scalar := -coreGroundLevel }
  | .inr _ => referenceInteriorXYZ

private theorem referenceBlockHamiltonian_eq_spinMatrix {m : ℕ} (b : ReferenceBlock m) :
    referenceBlockHamiltonian b = referenceSpinMatrix (referenceBlockXYZ b) := by
  cases b with
  | inl c =>
      change referenceShiftedCore = referenceSpinMatrix {physicalCoreXYZ with scalar := -coreGroundLevel}
      have h := referenceSpinMatrix_eq_submatrix physicalCoreXYZ
      unfold referenceShiftedCore
      change physicalCoreXYZ.toMatrix.submatrix (spinBasis 2 3) (spinBasis 2 3) -
        (coreGroundLevel : ℂ) • ((1 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ).submatrix (spinBasis 2 3) (spinBasis 2 3)) = _
      rw [Matrix.submatrix_one_equiv, ← h]
      simp only [referenceSpinMatrix, physicalCoreXYZ, Complex.ofReal_zero, zero_smul, zero_add,
        Complex.ofReal_neg, neg_smul]
      abel
  | inr e => exact referenceMediatorE_eq_spinMatrix

private abbrev refExchange {m : ℕ} (e : Fin (referenceChainLength m - 1)) (a : PauliAxis) : RefSpinMatrix m :=
  embedBond e (pauliMat a ⊗ₖ pauliMat a)

private abbrev refField {m : ℕ} (q : Fin (referenceChainLength m)) (a : PauliAxis) : RefSpinMatrix m :=
  embedSite q (pauliMat a)

private def referenceBlockBondTerms (m : ℕ) : RefSpinMatrix m :=
  ∑ b : ReferenceBlock m, ∑ e, ∑ a,
    ((referenceBlockXYZ b).exchange e a : ℂ) • refExchange (referencePhysicalBond b e) a

private def referenceBlockFieldTerms (m : ℕ) : RefSpinMatrix m :=
  ∑ b : ReferenceBlock m, ∑ q, ∑ a,
    ((referenceBlockXYZ b).field q a : ℂ) • refField (referencePhysicalPosition b q) a

private def referenceContactBondTerms (m : ℕ) : RefSpinMatrix m :=
  ∑ e : Fin m, (-refExchange (referenceContactBond e false) .Z + refExchange (referenceContactBond e true) .X)

private def referenceContactFieldTerms (m : ℕ) : RefSpinMatrix m :=
  ∑ e : Fin m,
    (refField (referencePhysicalPosition (.inl e.castSucc) (2 : Fin 3)) .Z -
      refField (referencePhysicalPosition (.inr e) (0 : Fin 10)) .Z -
      refField (referencePhysicalPosition (.inr e) (9 : Fin 10)) .X -
      refField (referencePhysicalPosition (.inl e.succ) (0 : Fin 3)) .X)

private theorem referenceOrdered_exchange_sum (m : ℕ) :
    (∑ e, ∑ a, ((referenceUnitXYZ m).exchange e a : ℂ) • refExchange e a) =
      referenceBlockBondTerms m + referenceContactBondTerms m := by
  rw [← Equiv.sum_comp (referenceBondEquiv m)
    (fun e => ∑ a, ((referenceUnitXYZ m).exchange e a : ℂ) • refExchange e a)]
  simp only [referenceBlockBondTerms, referenceContactBondTerms, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hC (c : Fin (m + 1)) (e : Fin 2) (a : PauliAxis) :
      (referenceUnitXYZ m).exchange (referenceBondEquiv m (.inl (c, e))) a =
        (referenceBlockXYZ (.inl c)).exchange e a :=
    referenceUnitXYZ_core_exchange c e a
  have hM (e : Fin m) (b : Fin 9) (a : PauliAxis) :
      (referenceUnitXYZ m).exchange (referenceBondEquiv m (.inr (.inl (e, b)))) a =
        (referenceBlockXYZ (.inr e)).exchange b a :=
    referenceUnitXYZ_mediator_exchange e b a
  have hT (e : Fin m) :
      (∑ r : Bool, ∑ a, ((referenceUnitXYZ m).exchange (referenceBondEquiv m (.inr (.inr (e, r)))) a : ℂ) •
        refExchange (referenceBondEquiv m (.inr (.inr (e, r)))) a) =
        -refExchange (referenceContactBond e false) .Z + refExchange (referenceContactBond e true) .X := by
    change (∑ r : Bool, ∑ a, ((referenceUnitXYZ m).exchange (referenceContactBond e r) a : ℂ) •
      refExchange (referenceContactBond e r) a) = _
    rw [Fintype.sum_bool]
    norm_num [referenceUnitXYZ_contact_exchange, referenceContactAxis, coreSumPauliAxes] <;> abel
  simp only [hC, hM, hT]
  simp only [referenceBondEquiv, Equiv.ofBijective_apply, referenceBondOfTag]
  exact (add_assoc _ _ _).symm

private theorem referenceShiftedCoreContactFields (m : ℕ) :
    (∑ c : Fin (m + 1), ∑ q : Fin 3, ∑ a,
      (((if q = 2 ∧ c.val < m ∧ a = .Z then 1 else 0) : ℝ) : ℂ) •
        refField (referencePhysicalPosition (.inl c) q) a) =
      ∑ e : Fin m, refField (referencePhysicalPosition (.inl e.castSucc) (2 : Fin 3)) .Z := by
  simp only [Fin.sum_univ_three, coreSumPauliAxes]
  simp only [show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show PauliAxis.X ≠ .Z by decide, show PauliAxis.Y ≠ .Z by decide, and_false, false_and,
    ite_false, Complex.ofReal_zero, zero_smul, add_zero, zero_add, true_and, and_true]
  rw [Fin.sum_univ_castSucc]
  simp

private theorem referenceShiftedCoreOtherContactFields (m : ℕ) :
    (∑ c : Fin (m + 1), ∑ q : Fin 3, ∑ a,
      (((if q = 0 ∧ 0 < c.val ∧ a = .X then 1 else 0) : ℝ) : ℂ) •
        refField (referencePhysicalPosition (.inl c) q) a) =
      ∑ e : Fin m, refField (referencePhysicalPosition (.inl e.succ) (0 : Fin 3)) .X := by
  simp only [Fin.sum_univ_three, coreSumPauliAxes]
  simp only [show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show PauliAxis.Y ≠ .X by decide, show PauliAxis.Z ≠ .X by decide, and_false, false_and,
    ite_false, Complex.ofReal_zero, zero_smul, add_zero, true_and, and_true]
  rw [Fin.sum_univ_succ]
  simp

private theorem referenceMediatorPinField {m : ℕ} (e : Fin m) (q₀ : Fin 10) (a₀ : PauliAxis) :
    (∑ q : Fin 10, ∑ a,
      (((if q = q₀ ∧ a = a₀ then 1 else 0) : ℝ) : ℂ) • refField (referencePhysicalPosition (.inr e) q) a) =
      refField (referencePhysicalPosition (.inr e) q₀) a₀ := by
  rw [Finset.sum_eq_single q₀]
  · rw [Finset.sum_eq_single a₀]
    · simp
    · intro a _ ha
      simp [ha]
    · simp
  · intro q _ hq
    simp [hq]
  · simp

private theorem referenceOrdered_field_sum (m : ℕ) :
    (∑ q, ∑ a, ((referenceUnitXYZ m).field q a : ℂ) • refField q a) =
      referenceBlockFieldTerms m + referenceContactFieldTerms m := by
  rw [← Equiv.sum_comp (referencePhysicalSiteEquiv m)
    (fun q => ∑ a, ((referenceUnitXYZ m).field q a : ℂ) • refField q a), Fintype.sum_sigma]
  simp only [referencePhysicalSiteEquiv_apply, Fintype.sum_sum_type, referenceUnitXYZ_core_field,
    referenceUnitXYZ_mediator_field, Complex.ofReal_add, Complex.ofReal_sub, add_smul, sub_smul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [referenceShiftedCoreContactFields, referenceShiftedCoreOtherContactFields]
  unfold referenceBlockFieldTerms referenceContactFieldTerms
  simp only [Fintype.sum_sum_type, referenceBlockXYZ, Finset.sum_sub_distrib, referenceMediatorPinField]
  abel

private def referenceBlockInsertion {m : ℕ} (b : ReferenceBlock m) :
    Matrix (ReferenceBlockState b) (ReferenceBlockState b) ℂ →ₗ[ℂ] RefSpinMatrix m where
  toFun A := referenceOrderMatrix m (liftSite b A)
  map_add' A B := by
    have h : liftSite b (A + B) = liftSite b A + liftSite b B := by
      ext x y
      simp only [liftSite_apply_spectators, Matrix.add_apply]
      split_ifs <;> simp
    rw [h, map_add]
  map_smul' c A := by
    simp only [RingHom.id_apply, liftSite_smul, map_smul]

private theorem referenceBlockInsertion_one {m : ℕ} (b : ReferenceBlock m) :
    referenceBlockInsertion b 1 = 1 := by
  change referenceOrderMatrix m (liftSite b 1) = 1
  rw [liftSite_one, referenceOrderMatrix_apply, Matrix.submatrix_one_equiv]

private theorem referenceBlockInsertion_embedBond {m : ℕ} (b : ReferenceBlock m)
    (e : Fin (referenceBlockLength b - 1)) (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    referenceBlockInsertion b (embedBond e A) = embedBond (referencePhysicalBond b e) A :=
  referenceOrder_liftSite_embedBond b e A

private theorem referenceBlockInsertion_embedSite {m : ℕ} (b : ReferenceBlock m)
    (q : Fin (referenceBlockLength b)) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    referenceBlockInsertion b (embedSite q A) = embedSite (referencePhysicalPosition b q) A :=
  referenceOrder_liftSite_embedSite b q A

private theorem referenceOrderedBlockSum (m : ℕ) :
    (∑ b : ReferenceBlock m, referenceOrderMatrix m (liftSite b (referenceBlockHamiltonian b))) =
      ((13 * (m : ℝ) - (m + 1 : ℝ) * coreGroundLevel : ℝ) : ℂ) • 1 +
        referenceBlockBondTerms m + referenceBlockFieldTerms m := by
  have h (b : ReferenceBlock m) :
      referenceOrderMatrix m (liftSite b (referenceBlockHamiltonian b)) =
        ((referenceBlockXYZ b).scalar : ℂ) • 1 +
          (∑ e, ∑ a, ((referenceBlockXYZ b).exchange e a : ℂ) • refExchange (referencePhysicalBond b e) a) +
          (∑ q, ∑ a, ((referenceBlockXYZ b).field q a : ℂ) • refField (referencePhysicalPosition b q) a) := by
    change referenceBlockInsertion b (referenceBlockHamiltonian b) = _
    rw [referenceBlockHamiltonian_eq_spinMatrix]
    simp only [referenceSpinMatrix, map_add, map_sum, map_smul, referenceBlockInsertion_one,
      referenceBlockInsertion_embedBond, referenceBlockInsertion_embedSite]
  have hs : (∑ b : ReferenceBlock m, (referenceBlockXYZ b).scalar) =
      13 * (m : ℝ) - (m + 1 : ℝ) * coreGroundLevel := by
    rw [Fintype.sum_sum_type]
    simp [referenceBlockXYZ, referenceInteriorXYZ, nsmul_eq_mul]
    ring
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_smul, ← Complex.ofReal_sum, hs,
    referenceBlockBondTerms, referenceBlockFieldTerms]

private theorem referenceOrderedContactSum (m : ℕ) :
    (∑ e : Fin m, (referenceOrderMatrix m (referenceContact e false) +
      referenceOrderMatrix m (referenceContact e true))) =
      ((2 * (m : ℝ) : ℝ) : ℂ) • 1 + referenceContactBondTerms m + referenceContactFieldTerms m := by
  have h (e : Fin m) :
      referenceOrderMatrix m (referenceContact e false) + referenceOrderMatrix m (referenceContact e true) =
      (2 : ℂ) • 1 +
        (-refExchange (referenceContactBond e false) .Z + refExchange (referenceContactBond e true) .X) +
        (refField (referencePhysicalPosition (.inl e.castSucc) (2 : Fin 3)) .Z -
          refField (referencePhysicalPosition (.inr e) (0 : Fin 10)) .Z -
          refField (referencePhysicalPosition (.inr e) (9 : Fin 10)) .X -
          refField (referencePhysicalPosition (.inl e.succ) (0 : Fin 3)) .X) := by
    rw [referenceOrder_contact_left, referenceOrder_contact_right,
      referenceAxisProjectors_bond_expansion (referenceContactBond e false) .Z true false,
      referenceAxisProjectors_bond_expansion (referenceContactBond e true) .X false false,
      referenceContact_left_core, referenceContact_left_mediator, referenceContact_right_mediator,
      referenceContact_right_core]
    simp only [Bool.false_eq_true, eq_self, ite_false, ite_true, one_smul, neg_one_smul,
      one_mul, mul_neg, neg_mul, neg_neg]
    module
  simp only [h, Finset.sum_add_distrib, ← Finset.sum_smul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, referenceContactBondTerms, referenceContactFieldTerms, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_natCast, mul_comm (2 : ℂ)]

/-- The gap and kernel calculation applies to exactly the shifted physical XYZ chain. -/
theorem referenceOrderedH0_eq_spinMatrix (m : ℕ) :
    referenceOrderedH0 m = referenceSpinMatrix (referenceShiftedXYZ m) := by
  change referenceOrderMatrix m (referenceChainH0 m) = _
  rw [referenceChainH0, map_add, map_sum, map_sum]
  simp only [map_add]
  rw [referenceOrderedBlockSum, referenceOrderedContactSum]
  change _ = (referenceUnitShift m : ℂ) • 1 +
    (∑ e, ∑ a, ((referenceUnitXYZ m).exchange e a : ℂ) • refExchange e a) +
    (∑ q, ∑ a, ((referenceUnitXYZ m).field q a : ℂ) • refField q a)
  rw [referenceOrdered_exchange_sum, referenceOrdered_field_sum]
  have hShift : referenceUnitShift m =
      (13 * (m : ℝ) - (m + 1 : ℝ) * coreGroundLevel) + 2 * (m : ℝ) := by
    unfold referenceUnitShift
    ring
  rw [hShift, Complex.ofReal_add, add_smul]
  abel

theorem referenceShiftedXYZ_eq_ordered (m : ℕ) :
    (referenceShiftedXYZ m).toMatrix.submatrix (spinBasis 2 (referenceChainLength m))
      (spinBasis 2 (referenceChainLength m)) = referenceOrderedH0 m := by
  rw [referenceOrderedH0_eq_spinMatrix, referenceSpinMatrix_eq_submatrix]

/-- In physical coordinates the reference Hamiltonian differs from the unit-coefficient chain
by the paper's scalar shift. -/
theorem referenceOrderedH0_eq_referenceUnit (m : ℕ) :
    referenceOrderedH0 m =
      referenceSpinMatrix (referenceUnitXYZ m) + (referenceUnitShift m : ℂ) • 1 := by
  rw [referenceOrderedH0_eq_spinMatrix]
  simp only [referenceSpinMatrix, referenceShiftedXYZ, show (referenceUnitXYZ m).scalar = 0 from rfl,
    Complex.ofReal_zero, zero_smul, zero_add]
  abel

end
end QMA1D
