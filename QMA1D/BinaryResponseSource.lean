import QMA1D.BinaryGaussianPacking
import QMA1D.ResponseSparseSource

/-! Charged construction of the packed response source columns. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

private def binaryResponseSourceEntry (W : Matrix (Fin 8) (Fin 2) BinaryGaussianInteger) (i : Fin 65472) (j : Fin 24) :
    BinaryGaussianInteger × ℕ :=
  let v := responseExcitedTripletEquiv (responseCertificateRowEquiv.symm i)
  let c := responseSourceColumnEquiv j
  if v.2.1=responseSingleFlip c.2.1 then
    (W (responseSpinNumbering 3 v.1) c.1).multiply (W (responseSpinNumbering 3 v.2.2) c.2.2)
  else (⟨⟨false,[]⟩,⟨false,[]⟩⟩,1)

def binaryResponseIntegerSource (W : Matrix (Fin 8) (Fin 2) BinaryGaussianInteger) :
    Matrix (Fin 65472) (Fin 24) BinaryGaussianInteger × ℕ :=
  let E := eagerFiniteMatrix (Matrix.of (binaryResponseSourceEntry W))
  (Matrix.of fun i j => (E i j).1,(∑ i, ∑ j, (E i j).2)+1)

private theorem binaryResponseSourceEntry_exact (W : Matrix (Fin 8) (Fin 2) BinaryGaussianInteger) (i j) :
    (binaryResponseSourceEntry W i j).1.value=responseIntegerSourceFromBasis (W.map BinaryGaussianInteger.value) i j := by
  simp only [binaryResponseSourceEntry,responseIntegerSourceFromBasis,eagerFiniteMatrix_apply,Matrix.of_apply]
  split_ifs
  · exact BinaryGaussianInteger.multiply_exact ..
  · rfl

def binaryResponseSourceEntryBudget (w : ℕ) : ℕ := 4*(2+w*(24*w+8))+144*w+20

private theorem binaryResponseSourceEntry_resources (W : Matrix (Fin 8) (Fin 2) BinaryGaussianInteger) (w : ℕ)
    (hW : ∀ i j, (W i j).fits w) (i : Fin 65472) (j : Fin 24) :
    (binaryResponseSourceEntry W i j).1.fits (3*w+1) ∧ (binaryResponseSourceEntry W i j).2≤binaryResponseSourceEntryBudget w := by
  dsimp only [binaryResponseSourceEntry]
  split_ifs
  · exact BinaryGaussianInteger.multiply_size_cost _ _ w (hW _ _) (hW _ _)
  · exact ⟨⟨Nat.zero_le _,Nat.zero_le _⟩,by unfold binaryResponseSourceEntryBudget; omega⟩

theorem binaryResponseIntegerSource_spec (W : Matrix (Fin 8) (Fin 2) BinaryGaussianInteger) (w : ℕ)
    (hW : ∀ i j, (W i j).fits w) :
    let R := binaryResponseIntegerSource W
    R.1.map BinaryGaussianInteger.value=responseIntegerSourceFromBasis (W.map BinaryGaussianInteger.value) ∧
      (∀ i j, (R.1 i j).fits (3*w+1)) ∧ R.2≤65472*24*binaryResponseSourceEntryBudget w+1 := by
  intro R
  refine ⟨?_,fun i j => ?_,?_⟩
  · ext i j : 1
    simpa only [R,binaryResponseIntegerSource,Matrix.map_apply,Matrix.of_apply,eagerFiniteMatrix_apply] using
      binaryResponseSourceEntry_exact W i j
  · simpa only [R,binaryResponseIntegerSource,Matrix.of_apply,eagerFiniteMatrix_apply] using
      (binaryResponseSourceEntry_resources W w hW i j).1
  · simp only [R,binaryResponseIntegerSource,Matrix.of_apply,eagerFiniteMatrix_apply]
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _ : Fin 65472, ∑ _ : Fin 24, binaryResponseSourceEntryBudget w :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => (binaryResponseSourceEntry_resources W w hW i j).2))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Nat.mul_assoc]
        rfl

theorem gaussianRectDenominator_response (W : Matrix (Fin 8) (Fin 2) GaussianRat) :
    gaussianRectDenominator W=responseSourceBasisDenominator W := by
  rw [gaussianRectDenominator,responseSourceBasisDenominator,Fintype.prod_prod_type]

theorem gaussianRectNumerator_response (W : Matrix (Fin 8) (Fin 2) GaussianRat) :
    gaussianRectNumerator W=responseSourceBasisNumerator W := by
  rw [gaussianRectNumerator,gaussianRectDenominator_response,responseSourceBasisNumerator,eagerFiniteMatrix_eq]
  rfl

theorem responseRationalSourceFromBasis_packed (W : Matrix (Fin 8) (Fin 2) GaussianRat) :
    (responseIntegerSourceFromBasis (responseSourceBasisNumerator W)).map
      (gaussianRatScale (1/(responseSourceBasisDenominator W : ℚ)^2) ∘ gaussianIntRat)=responseRationalSourceFromBasis W := by
  let d := responseSourceBasisDenominator W
  have hd : (d : ℂ)≠0 := by exact_mod_cast (responseSourceBasisDenominator_pos W).ne'
  apply Matrix.map_injective gaussianRatComplex.injective
  ext i j : 1
  have h := congrArg (fun Q : Matrix (Fin 65472) (Fin 24) ℂ => Q i j) (responseIntegerSourceFromBasis_exact W)
  simp only [Matrix.map_apply,Matrix.smul_apply,smul_eq_mul] at h
  simp only [Matrix.map_apply,Function.comp_apply,gaussianRatComplex_scale,gaussianRatComplex_of_gaussianInt,
    Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_natCast]
  rw [h]
  change (1/(d : ℂ)^2)*((d : ℂ)^2*gaussianRatComplex (responseRationalSourceFromBasis W i j))=_
  field_simp [hd]

end QMA1D
