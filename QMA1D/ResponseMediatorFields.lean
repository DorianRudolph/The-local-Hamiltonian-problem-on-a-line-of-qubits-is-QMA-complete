import QMA1D.ResponseSources

/-! The six transverse controls in physical mediator coordinates. -/

namespace QMA1D

open Matrix

noncomputable section

set_option maxRecDepth 8192

/-- The physical magnetic fields associated with the six complex response variables. -/
def responseMediatorFields (x : Fin 6 → ℂ) : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ :=
  ∑ j : Fin 6, (((x j).re : ℂ) • liftSite (responseActiveSite j) (pauliMat (responseRealAxis j)) +
    ((x j).im : ℂ) • liftSite (responseActiveSite j) (responseImagSign j • pauliMat (responseImagAxis j)))

private theorem responseMediatorFrame_pullback_mul
    (A B : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ) :
    matrixPullback responseMediatorFrame (A * B) =
      matrixPullback responseMediatorFrame A * matrixPullback responseMediatorFrame B := by
  let U := responseMediatorFrame
  have hU : U * Uᴴ = 1 := mul_eq_one_comm.mp responseMediatorFrame_isometry
  change Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U)
  symm
  calc
    _ = Uᴴ * A * (U * Uᴴ) * B * U := by noncomm_ring
    _ = _ := by rw [hU, mul_one, mul_assoc Uᴴ A B]

private theorem responseMediatorFrame_pullback_eq_zero
    {A : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ}
    (h : matrixPullback responseMediatorFrame A = 0) : A = 0 := by
  let U := responseMediatorFrame
  have hU : U * Uᴴ = 1 := mul_eq_one_comm.mp responseMediatorFrame_isometry
  change Uᴴ * A * U = 0 at h
  calc
    A = (U * Uᴴ) * A * (U * Uᴴ) := by rw [hU, one_mul, mul_one]
    _ = U * (Uᴴ * A * U) * Uᴴ := by noncomm_ring
    _ = 0 := by rw [h, mul_zero, zero_mul]

/-- The exact fields in the certificate have no matrix element within the vacuum. -/
theorem responseMediatorFields_vacuum_sandwich (x : Fin 6 → ℂ) :
    referenceMediatorVacuum * responseMediatorFields x * referenceMediatorVacuum = 0 := by
  have hne (j : Fin 6) : (0 : SpinConfig 2 10) ≠ (responseSingleFlip j).val :=
    (responseSingleFlip j).property.symm
  have h0 : matrixPullback responseMediatorFrame (responseMediatorFields x) 0 0 = 0 := by
    simp only [responseMediatorFields, map_sum, map_add, map_smul, Matrix.sum_apply, Matrix.add_apply,
      Matrix.smul_apply, responseRealControl_mediatorSource, responseImagControl_mediatorSource,
      hne, if_false, smul_zero, add_zero, Finset.sum_const_zero]
  apply responseMediatorFrame_pullback_eq_zero
  rw [responseMediatorFrame_pullback_mul, responseMediatorFrame_pullback_mul,
    responseMediatorFrame_vacuum, Matrix.single_mul_mul_single, h0]
  simp

end

end QMA1D
