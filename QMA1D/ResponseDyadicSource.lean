import QMA1D.ResponseCalibratedSource
import QMA1D.ResponseRounding

/-! Identification and error bounds for the rounded physical source columns. -/

namespace QMA1D

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- The 512-bit source numerator before the certificate's per-component rounding. -/
def responseSourceProductNumerator (x : ResponseExcitedState) (j : Fin 24) : GaussianInt :=
  let v := responseExcitedTripletEquiv x
  let c := responseSourceColumnEquiv j
  if v.2.1 = responseSingleFlip c.2.1 then
    responseCalibrationBasisNum (responseCoreBasis.symm v.1) c.1 *
      responseCalibrationBasisNum (responseCoreBasis.symm v.2.2) c.2.2
  else 0

/-- The source matrix with each entry rounded to a denominator of (2^256). -/
def responseDyadicSource : Matrix ResponseExcitedState (Fin 24) ℂ :=
  fun x j => (responseRoundSourceNumerator (responseSourceProductNumerator x j) : ℂ) / 2 ^ 256

theorem responseDyadicSourceProduct_apply (x : ResponseExcitedState) (j : Fin 24) :
    responseDyadicSourceProduct x j = (responseSourceProductNumerator x j : ℂ) / 2 ^ 512 := by
  simp only [responseDyadicSourceProduct, responseSource, Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply, responseFlipMatrix, responseSourceBasisReindex, Equiv.refl_apply,
    responseCalibrationBasis, responseSourceProductNumerator]
  split_ifs with h
  · simp only [one_mul, map_mul, div_mul_div_comm, ← pow_add]
  · simp

theorem responseDyadicSource_rounding_error :
    ‖responseDyadicSource - responseDyadicSourceProduct‖ ≤ 1 / (2 : ℝ)^235 := by
  refine (response_norm_le_entry_sum _).trans ?_
  calc
    _ ≤ ∑ _ : ResponseExcitedState, ∑ _ : Fin 24, (1 / (2 : ℝ)^256) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun j _ => by
        rw [Matrix.sub_apply, responseDyadicSourceProduct_apply]
        exact responseRoundSourceNumerator_error _
    _ = (65472 * 24 : ℝ) / 2 ^ 256 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, responseExcitedState_card,
        nsmul_eq_mul, Nat.cast_ofNat]
      ring
    _ ≤ _ := by norm_num

/-- The paper's operator-norm enclosure of the physical source by the dyadic source. -/
theorem responseDyadicSource_difference :
    ‖responseCalibratedSource - responseDyadicSource‖ < 1 / (2 : ℝ)^220 := by
  have he : responseCalibratedSource - responseDyadicSource =
      (responseCalibratedSource - responseDyadicSourceProduct) -
        (responseDyadicSource - responseDyadicSourceProduct) := by abel
  rw [he]
  refine (norm_sub_le _ _).trans_lt ((add_lt_add_of_lt_of_le
    responseDyadicSourceProduct_difference responseDyadicSource_rounding_error).trans ?_)
  norm_num

end
end QMA1D
