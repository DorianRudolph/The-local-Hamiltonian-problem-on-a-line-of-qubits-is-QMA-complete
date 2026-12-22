import QMA1D.ResponseMixedSource
import QMA1D.ResponseMediatorFields
import QMA1D.ReferenceGroundEncoding

/-! Identification of the physical pair perturbation with the six certified source channels. -/

namespace QMA1D

open Matrix

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

private abbrev responsePairLogicalLocal := ReferenceLogicalBlock (m := 1)

private abbrev responsePairVacuumColumn := referenceVacuumCoordinate

private theorem responsePairVacuumColumn_mul (A : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ)
    (y : SpinConfig 2 10) : (A * responsePairVacuumColumn) y () = A y 0 := by
  simp [referenceVacuumCoordinate, Matrix.mul_apply]

def responsePairLocalGroundBasis (W : Matrix (SpinConfig 2 3) (Fin 2) ℂ)
    (b : ReferenceBlock 1) : Matrix (ReferenceBlockState b) (responsePairLogicalLocal b) ℂ :=
  match b with
  | .inl _ => W
  | .inr _ => responsePairVacuumColumn

def responsePairLogicalLabel (u : Fin 4) (b : ReferenceBlock 1) : responsePairLogicalLocal b :=
  let ab := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm u
  match b with
  | .inl c => if c = 0 then ab.1 else ab.2
  | .inr _ => ()

/-- The two logical core columns with the mediator in its rotated vacuum. -/
def responsePairVacuumCode (W : Matrix (SpinConfig 2 3) (Fin 2) ℂ) :
    Matrix ResponsePairState (Fin 4) ℂ :=
  Matrix.of fun y u => siteTensor (responsePairLocalGroundBasis W) y (responsePairLogicalLabel u)

private theorem responsePair_fields_rotate (x : Fin 6 → ℂ) :
    matrixPullback responsePairFrame
      (liftSite (ι := ReferenceBlockState (m := 1)) (Sum.inr 0) (responseMediatorFields x)) =
      liftSite (ι := ReferenceBlockState (m := 1)) (Sum.inr 0)
        (matrixPullback responseMediatorFrame (responseMediatorFields x)) := by
  have hFrame (j : ReferenceBlock 1) : (responseBlockFrame j)ᴴ * responseBlockFrame j = 1 := by
    cases j
    · simp [responseBlockFrame]
    · exact responseMediatorFrame_isometry
  exact matrixPullback_liftSite responseBlockFrame hFrame (Sum.inr 0) (responseMediatorFields x)

private theorem responseMediatorFields_rotated_column (x : Fin 6 → ℂ) (v : ResponseMediatorExcited) :
    matrixPullback responseMediatorFrame (responseMediatorFields x) v.val 0 =
      ∑ j : Fin 6, x j * responseFlipMatrix v j := by
  simp only [responseMediatorFields, map_sum, map_add, map_smul, Matrix.sum_apply,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, responseRealControl_mediatorSource,
    responseImagControl_mediatorSource, responseFlipMatrix, Subtype.ext_iff]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs
  · rw [mul_one, mul_one, Complex.re_add_im]
  · simp

private theorem responsePair_vacuum_column_action
    (W : Matrix (SpinConfig 2 3) (Fin 2) ℂ)
    (A : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ)
    (y : ResponsePairState) (a b : Fin 2) :
    (liftSite (ι := ReferenceBlockState (m := 1)) (Sum.inr 0) A * responsePairVacuumCode W)
        y (finProdFinEquiv (a, b)) =
      W (y (Sum.inl 0)) a * (A (y (Sum.inr 0)) 0 * W (y (Sum.inl 1)) b) := by
  let j : ReferenceBlock 1 := Sum.inr 0
  let T : (i : ReferenceBlock 1) → Matrix (ReferenceBlockState i) (ReferenceBlockState i) ℂ :=
    Function.update (fun _ => 1) j A
  change (siteTensor T * siteTensor (responsePairLocalGroundBasis W)) y
    (responsePairLogicalLabel (finProdFinEquiv (a, b))) = _
  rw [siteTensor_mul, siteTensor_apply, Fintype.prod_sum_type, Fin.prod_univ_two, Fin.prod_univ_one]
  have hL : (Sum.inl (0 : Fin 2) : ReferenceBlock 1) ≠ j := Sum.inl_ne_inr
  have hR : (Sum.inl (1 : Fin 2) : ReferenceBlock 1) ≠ j := Sum.inl_ne_inr
  have hOne : (1 : Fin 2) ≠ 0 := by decide
  simp only [T, Function.update_of_ne hL, Function.update_of_ne hR, j, Function.update_self,
    responsePairLocalGroundBasis, responsePairLogicalLabel, Equiv.symm_apply_apply,
    hOne, ite_true, ite_false, Matrix.one_mul, responsePairVacuumColumn_mul]
  ring

/-- Applying the physical fields to the logical pair gives the mixed source in the
excited mediator coordinates. -/
theorem responsePair_rotatedFields_source (W : Matrix (SpinConfig 2 3) (Fin 2) ℂ) (x : Fin 6 → ℂ) :
    ((matrixPullback responsePairFrame
      (liftSite (ι := ReferenceBlockState (m := 1)) (Sum.inr 0) (responseMediatorFields x))) *
        responsePairVacuumCode W).submatrix responseExcitedEmbedding id =
      responseMixedSource (responseSource W) x := by
  ext y u : 1
  obtain ⟨⟨a, b⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).surjective u
  rw [responsePair_fields_rotate, Matrix.submatrix_apply]
  change (liftSite (ι := ReferenceBlockState (m := 1)) (Sum.inr 0)
    (matrixPullback responseMediatorFrame (responseMediatorFields x)) * responsePairVacuumCode W)
    y.val (finProdFinEquiv (a, b)) = _
  rw [responsePair_vacuum_column_action,
    responseMediatorFields_rotated_column x ⟨y.val (Sum.inr 0), y.property⟩]
  simp only [responseMixedSource_apply, responseSource_apply, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

end

end QMA1D
