import QMA1D.HNNHamiltonian
import QMA1D.FintypeSiteEnergy

/-! The sum of local penalty projectors has gap at least one outside the allowed configurations. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder

abbrev HNNPhysicalBasis (length : ℕ) := Fin length → HNNBasis

def hnnPhysicalLabel {length : ℕ} (x : HNNPhysicalBasis length) (i : ℕ) : HNNLabel :=
  if h : i<length then (x ⟨i,h⟩).label else .unborn

@[simp] theorem hnnPhysicalLabel_in_range {length : ℕ} (x : HNNPhysicalBasis length) (i : Fin length) :
    hnnPhysicalLabel x i.val = (x i).label := by simp [hnnPhysicalLabel,i.isLt]

abbrev HNNAllowedPhysicalBasis (width length : ℕ) :=
  {x : HNNPhysicalBasis length // HNNLocallyAllowed width length (hnnPhysicalLabel x)}

noncomputable section

def hnnPenaltyCount (width length : ℕ) (c : ℕ → HNNLabel) : ℕ :=
  (!hnnLeftAllowed (c 0)).toNat + (!hnnRightAllowed (c (length-1))).toNat +
    ∑ i ∈ Finset.range (length-1), (!hnnAllowedPair (hnnBondPosition width i) (c i,c (i+1))).toNat

theorem hnnPenaltyCount_zero {width length : ℕ} {c : ℕ → HNNLabel} :
    hnnPenaltyCount width length c = 0 ↔ HNNLocallyAllowed width length c := by
  constructor
  · intro h
    unfold hnnPenaltyCount at h
    have hL : (!hnnLeftAllowed (c 0)).toNat=0 := by omega
    have hR : (!hnnRightAllowed (c (length-1))).toNat=0 := by omega
    have hB (i : ℕ) (hi : i+1<length) :
        (!hnnAllowedPair (hnnBondPosition width i) (c i,c (i+1))).toNat=0 := by
      have hI : i ∈ Finset.range (length-1) := Finset.mem_range.mpr (by omega)
      have hSum := Finset.single_le_sum (f := fun j =>
        (!hnnAllowedPair (hnnBondPosition width j) (c j,c (j+1))).toNat)
        (fun _ _ => Nat.zero_le _) hI
      omega
    refine ⟨?_,?_,?_⟩
    · cases h' : hnnLeftAllowed (c 0) <;> simp_all
    · cases h' : hnnRightAllowed (c (length-1)) <;> simp_all
    · intro i hi
      have hb := hB i hi
      cases h' : hnnAllowedPair (hnnBondPosition width i) (c i,c (i+1)) <;> simp_all
  · intro h
    simp only [hnnPenaltyCount,h.1,h.2.1,Bool.not_true,Bool.toNat_false,Nat.zero_add]
    exact Finset.sum_eq_zero fun i hi => by rw [h.2.2 i (by have := Finset.mem_range.mp hi; omega)]; rfl

instance hnnAllowedPhysical_decidable (width length : ℕ) (x : HNNPhysicalBasis length) :
    Decidable (HNNLocallyAllowed width length (hnnPhysicalLabel x)) :=
  decidable_of_iff (hnnPenaltyCount width length (hnnPhysicalLabel x)=0) hnnPenaltyCount_zero

def hnnPenaltyMatrix (width length : ℕ) : Matrix (HNNPhysicalBasis length) (HNNPhysicalBasis length) ℂ :=
  Matrix.diagonal fun x => (hnnPenaltyCount width length (hnnPhysicalLabel x) : ℂ)

def hnnAllowedBasisColumns (width length : ℕ) :
    Matrix (HNNPhysicalBasis length) (HNNAllowedPhysicalBasis width length) ℂ :=
  Matrix.of fun x y => if x=y.val then 1 else 0

theorem hnnAllowedBasisColumns_isometry (width length : ℕ) :
    (hnnAllowedBasisColumns width length)ᴴ * hnnAllowedBasisColumns width length=1 := by
  apply Matrix.ext
  intro i j
  by_cases h : i=j
  · subst j
    simp [hnnAllowedBasisColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,
      apply_ite,ite_mul]
  · have h' : i.val≠j.val := fun hV => h (Subtype.ext hV)
    simp [hnnAllowedBasisColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.one_apply,h,h',Ne.symm h',
      apply_ite,ite_mul]

theorem hnnAllowedBasisColumns_projector (width length : ℕ) :
    hnnAllowedBasisColumns width length * (hnnAllowedBasisColumns width length)ᴴ =
      Matrix.diagonal fun x => if HNNLocallyAllowed width length (hnnPhysicalLabel x) then 1 else 0 := by
  classical
  apply Matrix.ext
  intro i j
  by_cases h : i=j
  · subst j
    by_cases hI : HNNLocallyAllowed width length (hnnPhysicalLabel i)
    · have hEq (x : HNNAllowedPhysicalBasis width length) : i=x.val ↔ x=⟨i,hI⟩ := by
        constructor
        · intro h'
          exact Subtype.ext h'.symm
        · rintro rfl
          rfl
      simp [hnnAllowedBasisColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply_eq,
        apply_ite,ite_mul,hEq,hI]
    · have hN (x : HNNAllowedPhysicalBasis width length) : i≠x.val := by
        intro he
        exact hI (he ▸ x.property)
      simp [hnnAllowedBasisColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply_eq,hI,hN]
  · rw [Matrix.diagonal_apply_ne _ h,Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : i=x.val
    · have hy : j≠x.val := fun he => h (hx.trans he.symm)
      simp [hnnAllowedBasisColumns,Matrix.conjTranspose_apply,hx,hy]
    · simp [hnnAllowedBasisColumns,hx]

theorem hnnPenaltyMatrix_hermitian (width length : ℕ) : (hnnPenaltyMatrix width length).IsHermitian := by
  rw [hnnPenaltyMatrix,Matrix.isHermitian_diagonal_iff]
  exact fun _ => by simp

theorem hnnPenaltyMatrix_compression (width length : ℕ) :
    matrixPullback (hnnAllowedBasisColumns width length) (hnnPenaltyMatrix width length)=0 := by
  have hZero : hnnPenaltyMatrix width length * hnnAllowedBasisColumns width length=0 := by
    apply Matrix.ext
    intro i j
    rw [hnnPenaltyMatrix,Matrix.diagonal_mul]
    by_cases h : i=j.val
    · subst i
      simp [hnnPenaltyCount_zero.mpr j.property]
    · simp [hnnAllowedBasisColumns,h]
  rw [matrixPullback_eq_mul,Matrix.mul_assoc,hZero,Matrix.mul_zero]

theorem hnnPenaltyMatrix_gap (width length : ℕ) :
    matLe (1-hnnAllowedBasisColumns width length * (hnnAllowedBasisColumns width length)ᴴ)
      (hnnPenaltyMatrix width length) := by
  classical
  rw [hnnAllowedBasisColumns_projector,← Matrix.diagonal_one,hnnPenaltyMatrix,Matrix.diagonal_sub]
  apply matLe_of_posSemidef_sub
  rw [Matrix.diagonal_sub,Matrix.posSemidef_diagonal_iff]
  intro x
  by_cases hx : HNNLocallyAllowed width length (hnnPhysicalLabel x)
  · simp [hx,hnnPenaltyCount_zero.mpr hx]
  · have hCount : 1 ≤ hnnPenaltyCount width length (hnnPhysicalLabel x) := by
      by_contra! h
      have h0 : hnnPenaltyCount width length (hnnPhysicalLabel x)=0 := by omega
      exact hx (hnnPenaltyCount_zero.mp h0)
    simp only [Pi.sub_apply,hx,ite_false,sub_zero]
    exact sub_nonneg.mpr (by exact_mod_cast hCount)

end
end QMA1D
