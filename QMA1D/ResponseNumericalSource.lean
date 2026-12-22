import QMA1D.ResponseRowOrder

/-! The dyadic source numerator is a computable function of the numerical row and column. -/

namespace QMA1D

open Matrix

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

/-- The selected source columns, decoded from their flattened integer row number. -/
def responseNumericalSourceNumerator : Matrix (Fin 65472) (Fin 24) GaussianInt :=
  fun i j =>
    let c := responseSourceColumnEquiv j
    let l : Fin 8 := ⟨i.val / 8184, by omega⟩
    let r : Fin 8 := ⟨i.val % 8, by omega⟩
    if i.val / 8 % 1023 = 2 ^ (9 - (responseActiveSite c.2.1).val) - 1 then
      responseRoundSourceNumerator (responseCalibrationBasisNum l c.1 * responseCalibrationBasisNum r c.2.2)
    else 0

private theorem response_core_basis_symm (v : SpinConfig 2 3) :
    responseCoreBasis.symm v = responseSpinNumbering 3 v := by
  rw [← responseSpinNumbering_core (responseCoreBasis.symm v), Equiv.apply_symm_apply]

private theorem response_numerical_source_entry (x : ResponseExcitedState) (j : Fin 24) :
    responseNumericalSourceNumerator (responseCertificateRowEquiv x) j =
      responseRoundSourceNumerator (responseSourceProductNumerator x j) := by
  let v := responseExcitedTripletEquiv x
  let c := responseSourceColumnEquiv j
  let i := responseCertificateRowEquiv x
  have hRow := responseCertificateRowEquiv_value x
  change i.val = ((responseSpinNumbering 3 v.1).val * 1023 +
      (responseMediatorNumbering v.2.1).val) * 8 + (responseSpinNumbering 3 v.2.2).val at hRow
  have hm := (responseMediatorNumbering v.2.1).isLt
  have hr := (responseSpinNumbering 3 v.2.2).isLt
  have hl : (⟨i.val / 8184, by omega⟩ : Fin 8) = responseCoreBasis.symm v.1 := by
    rw [response_core_basis_symm]
    apply Fin.ext
    change i.val / 8184 = (responseSpinNumbering 3 v.1).val
    omega
  have hRight : (⟨i.val % 8, by omega⟩ : Fin 8) = responseCoreBasis.symm v.2.2 := by
    rw [response_core_basis_symm]
    apply Fin.ext
    change i.val % 8 = (responseSpinNumbering 3 v.2.2).val
    omega
  have hMid : i.val / 8 % 1023 = (responseMediatorNumbering v.2.1).val := by omega
  have hSelect : (i.val / 8 % 1023 = 2 ^ (9 - (responseActiveSite c.2.1).val) - 1) ↔
      v.2.1 = responseSingleFlip c.2.1 := by
    rw [hMid, ← responseMediatorNumbering_flip, Fin.val_inj,
      (responseMediatorNumbering.injective.eq_iff)]
  change (if i.val / 8 % 1023 = 2 ^ (9 - (responseActiveSite c.2.1).val) - 1 then
      responseRoundSourceNumerator (responseCalibrationBasisNum ⟨i.val / 8184, by omega⟩ c.1 *
        responseCalibrationBasisNum ⟨i.val % 8, by omega⟩ c.2.2) else 0) =
    responseRoundSourceNumerator
      (if v.2.1 = responseSingleFlip c.2.1 then
        responseCalibrationBasisNum (responseCoreBasis.symm v.1) c.1 *
          responseCalibrationBasisNum (responseCoreBasis.symm v.2.2) c.2.2 else 0)
  rw [hl, hRight]
  have hRoundZero : responseRoundSourceNumerator 0 = 0 := by decide +kernel
  by_cases h : v.2.1 = responseSingleFlip c.2.1
  · rw [if_pos (hSelect.mpr h), if_pos h]
  · rw [if_neg (hSelect.not.mpr h), if_neg h, hRoundZero]

/-- Numerical source entries reproduce the physical source matrix at denominator
(2^{256}) in the witness's coordinate order. -/
theorem responseDyadicSource_reindex_numerical :
    responseDyadicSource.submatrix responseCertificateRowEquiv.symm (fun j => j) =
      ((2 : ℂ)^256)⁻¹ • responseNumericalSourceNumerator.map GaussianInt.toComplex := by
  apply Matrix.ext
  intro i j
  have h := response_numerical_source_entry (responseCertificateRowEquiv.symm i) j
  rw [Equiv.apply_symm_apply] at h
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, Matrix.map_apply,
    responseDyadicSource, h, smul_eq_mul, div_eq_mul_inv, mul_comm]

end QMA1D
