import QMA1D.ResponseWholeWitness
import QMA1D.ResponsePackedActionBound

/-! No packed row carries into its neighbor under the physical stencil. -/

namespace QMA1D

open Matrix

set_option exponentiation.threshold 4096

private theorem responseWholeWideRow_bound (w : ℕ) : |responseWideWitnessSigned w| ≤ (2 : ℤ)^1908 := by
  rw [responseWideWitnessSigned_eq, responseSignedPack,
    show 2 * (responseWitnessRadius : ℤ) = (2 : ℤ)^80 by decide]
  calc
    _ ≤ ∑ j : Fin 24, |responseWideWitnessWord w j * ((2 : ℤ)^80)^j.val| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 24, (2 : ℤ)^63 * (2 : ℤ)^1840 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hExp : 80 * j.val ≤ 1840 := by have := j.isLt; omega
      have hNonneg : 0 ≤ (2 : ℤ)^(80 * j.val) := by positivity
      rw [abs_mul, ← pow_mul, abs_of_nonneg hNonneg]
      exact mul_le_mul (responseWideWitnessWord_bound w j)
        (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hExp) hNonneg (by positivity)
    _ ≤ (2 : ℤ)^1908 := by norm_num [Finset.sum_const, nsmul_eq_mul]

theorem responseWholeWitnessWords_row_bound (raw : ℕ × ℕ) (r : ℕ) :
    responseComponentBound ((responseWholeWitnessWordsFromData raw).row 1920 r) (2^1908) := by
  rw [responseWholeWitnessWordsFromData_row]
  split
  · exact ⟨responseWholeWideRow_bound _, responseWholeWideRow_bound _⟩
  · simp [responseComponentBound]

theorem responseFullWindowStencil_component_bound (f : ℕ → GaussianInt) (r : ℤ)
    (hr : 0 ≤ r) (hf : ∀ i, responseComponentBound (f i) r) (i : ℕ) :
    responseComponentBound (responseFullWindowStencil f i) (368 * r) := by
  have hWin {p : ℕ} [NeZero p] (run : ℕ) (a : Matrix (Fin p) (Fin p) GaussianInt)
      (ha : ∀ s t, |(a s t).re| + |(a s t).im| ≤ (4 : ℤ)) :
      responseComponentBound (responseWindowAction run a f i) ((p : ℤ) * (4 * r)) := by
    unfold responseWindowAction
    simpa only [Fintype.card_fin] using
      responseComponentBound.sum _ (4 * r) (fun s : Fin p =>
        responseComponentBound.weightedMul hr (ha _ s) (hf _))
  have hb (b : Fin 15) : responseComponentBound
      (responseWindowAction (responseBondRun b) (responseCertificateBond b) f i) (4 * (4 * r)) :=
    hWin _ _ (responseBondCoeffBound b)
  have hq (q : Fin 16) : responseComponentBound
      (responseWindowAction (responseFieldRun q) (responseCertificateField q) f i) (2 * (4 * r)) :=
    hWin _ _ (responseFieldCoeffBound q)
  have h := (responseComponentBound.sum _ _ hb).add (responseComponentBound.sum _ _ hq)
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at h
  unfold responseFullWindowStencil
  convert h using 1 <;> ring

theorem responseWholeWindowStencil_row_range (raw : ℕ × ℕ) (r : ℕ) :
    (-(2 : ℤ)^1919 ≤ (responseFullWindowStencil ((
      responseWholeWitnessWordsFromData raw).row 1920) r).re ∧
        (responseFullWindowStencil ((responseWholeWitnessWordsFromData raw).row 1920) r).re < (2 : ℤ)^1919) ∧
    (-(2 : ℤ)^1919 ≤ (responseFullWindowStencil ((
      responseWholeWitnessWordsFromData raw).row 1920) r).im ∧
        (responseFullWindowStencil ((responseWholeWitnessWordsFromData raw).row 1920) r).im < (2 : ℤ)^1919) := by
  have h := responseFullWindowStencil_component_bound _ (2^1908) (by positivity)
    (responseWholeWitnessWords_row_bound raw) r
  have hRe := abs_le.mp h.1
  have hIm := abs_le.mp h.2
  omega

end QMA1D
