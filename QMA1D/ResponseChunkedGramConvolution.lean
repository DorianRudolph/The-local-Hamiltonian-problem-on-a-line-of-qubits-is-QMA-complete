import QMA1D.ResponseChunkedCertificate
import QMA1D.ResponseMatrixConvolution
import QMA1D.ResponseMatrixCenterCheck
import QMA1D.ResponsePackedWindow
import QMA1D.ResponseMatrixShiftPacking

/-! The two exact block products that give the 576 Gram coefficients. -/

namespace QMA1D

open Matrix

noncomputable section

set_option maxHeartbeats 1500000
set_option exponentiation.threshold 4096

private def responseGramChunkWitness (b : Fin 1023) : Matrix (Fin 64) (Fin 24) GaussianInt :=
  Matrix.of fun k j => responseChunkedWitnessEntry (finProdFinEquiv (b, k)) j

private def responseGramChunkSource (b : Fin 1023) : Matrix (Fin 64) (Fin 24) GaussianInt :=
  Matrix.of fun k j => responseNumericalSourceNumerator (finProdFinEquiv (b, k)) j

private def responseGramChunkResidual (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023) :
    Matrix (Fin 64) (Fin 24) GaussianInt :=
  Matrix.of fun k j => responseResidualOfChunkData data (finProdFinEquiv (b, k)) j

private def responseGramChunkDense (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023) :
    Matrix (Fin 24) (Fin 24) GaussianInt :=
  (2 : GaussianInt)^62 • ((responseGramChunkSource b)ᴴ * responseGramChunkWitness b) +
    (responseGramChunkWitness b)ᴴ * responseGramChunkResidual data b

private theorem responseGramChunkDense_pack (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023) :
    responsePackMatrix responseGramPackingRadius (responseGramChunkDense data b) =
      responsePackedGramBlockOfChunks data b := by
  let X := responseGramChunkWitness b
  let B := responseGramChunkSource b
  let E := responseGramChunkResidual data b
  let contrib (k : Fin 64) : Matrix (Fin 24) (Fin 24) GaussianInt :=
    (2 : GaussianInt)^62 • Matrix.of (fun i j => star (B k i) * X k j) +
      Matrix.of (fun i j => star (X k i) * E k j)
  have he : responseGramChunkDense data b = ∑ k, contrib k := by
    ext i j : 1
    change ((2 : GaussianInt)^62 • (Bᴴ * X) + Xᴴ * E) i j = _
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, contrib, Matrix.of_apply, Finset.sum_add_distrib, Finset.mul_sum]
  rw [he, responsePackMatrix_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [contrib, responsePackMatrix_add, responsePackMatrix_smul]
  change (2 : GaussianInt)^62 * responsePackMatrix responseGramPackingRadius
      (fun i j => star (B k i) * X k j) +
    responsePackMatrix responseGramPackingRadius (fun i j => star (X k i) * E k j) = _
  rw [responsePackMatrix_outer _ (fun i => star (B k i)) (X k),
    responsePackMatrix_outer _ (fun i => star (X k i)) (E k)]
  rfl

private theorem responseSignedUnpack_abs_le {n : ℕ} (r : ℕ) (hr : 0 < r)
    (z : ℤ) (j : Fin n) : |responseSignedUnpack r z j| ≤ (r : ℤ) := by
  unfold responseSignedUnpack
  have hr' : (0 : ℤ) < 2 * r := by positivity
  have hlo := Int.emod_nonneg ((z + responsePackingBias r n) / (2 * (r : ℤ)) ^ j.val) hr'.ne'
  have hhi := Int.emod_lt_of_pos ((z + responsePackingBias r n) / (2 * (r : ℤ)) ^ j.val) hr'
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem responseChunkedWitnessEntry_component_bound (r : Fin 65472) (j : Fin 24) :
    responseComponentBound (responseChunkedWitnessEntry r j) (2^63) := by
  rw [responseChunkedWitnessEntry_eq]
  exact responseWholeWitnessNumerator_component_bound r j

private theorem responseResidualOfChunkData_component_bound (data : Fin 1024 → ℕ × ℕ)
    (r : Fin 65472) (j : Fin 24) :
    responseComponentBound (responseResidualOfChunkData data r j) (2^336) := by
  let a := (responseActionChunkCandidate (data (responseActionChunkIndex r))).row 1920
    (responseActionChunkLane r).val
  have hDigit : responseComponentBound (responsePackedActionDigit a j) (2^79) := by
    exact ⟨responseSignedUnpack_abs_le _ (by decide) _ _, responseSignedUnpack_abs_le _ (by decide) _ _⟩
  have h62 : |((2 : GaussianInt)^62).re| + |((2 : GaussianInt)^62).im| ≤ (2 : ℤ)^62 := by decide +kernel
  have h256 : |((2 : GaussianInt)^256).re| + |((2 : GaussianInt)^256).im| ≤ (2 : ℤ)^256 := by decide +kernel
  have hShift : |(responseCertificateShiftNum : GaussianInt).re| +
      |(responseCertificateShiftNum : GaussianInt).im| ≤ (2 : ℤ)^261 := by decide +kernel
  have h₁ := responseComponentBound.weightedMul (by positivity) h62 (responseNumericalSource_component_bound r j)
  have h₂ := responseComponentBound.weightedMul (by positivity) h256 hDigit
  have h₃ := responseComponentBound.weightedMul (by positivity) hShift (responseChunkedWitnessEntry_component_bound r j)
  exact (h₁.sub (h₂.add h₃)).mono (by norm_num)

private theorem responseMatrixConvolution_component_bound {m n p : ℕ}
    (X : Matrix (Fin m) (Fin n) GaussianInt) (Y : Matrix (Fin n) (Fin p) GaussianInt)
    {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : ∀ i j, responseComponentBound (X i j) a) (hy : ∀ i j, responseComponentBound (Y i j) b)
    (t : Fin ((m * p) * (n + n))) :
    responseComponentBound (responseMatrixConvolution X Y t) ((n : ℤ) * ((n : ℤ) * ((a + a) * b))) := by
  unfold responseMatrixConvolution responseConvolutionCoeff
  dsimp only
  let ij := (finProdFinEquiv : Fin m × Fin p ≃ _).symm (finProdFinEquiv.symm t).1
  let c (r s : Fin n) : GaussianInt :=
    if r.val + s.val = (finProdFinEquiv.symm t).2.val then X ij.1 r * Y s.rev ij.2 else 0
  have h (r s : Fin n) : responseComponentBound (c r s) ((a + a) * b) := by
    unfold c
    split
    · exact (hx _ _).mul (hy _ _)
    · simp [responseComponentBound, mul_nonneg (add_nonneg ha ha) hb]
  have hRow (r : Fin n) : responseComponentBound (∑ s, c r s) ((n : ℤ) * ((a + a) * b)) := by
    simpa only [Fintype.card_fin] using responseComponentBound.sum (c r) _ (h r)
  simpa only [Fintype.card_fin] using responseComponentBound.sum (fun r : Fin n => ∑ s, c r s) _ hRow

private def responseGramConvolutionSep : ℕ := 1 <<< 57343

private theorem responseGramConvolutionSep_eq : 2 * responseGramConvolutionSep =
    (2 * responseGramPackingRadius)^(64 + 64) := by
  simp only [responseGramConvolutionSep, responseGramPackingRadius, Nat.shiftLeft_eq, Nat.one_mul]
  rw [← pow_succ' 2 57343, ← pow_succ' 2 447, ← pow_mul]

/-- A Gaussian-integer word containing the desired entries at stride 128. -/
def responseGramChunkConvolutionWord (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023) : GaussianInt :=
  (2 : GaussianInt)^62 *
    responseMatrixConvolutionProduct responseGramPackingRadius responseGramConvolutionSep
      (responseGramChunkSource b)ᴴ (responseGramChunkWitness b) +
    responseMatrixConvolutionProduct responseGramPackingRadius responseGramConvolutionSep
      (responseGramChunkWitness b)ᴴ (responseGramChunkResidual data b)

private def responseGramChunkConvolutionCoeff (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023)
    (t : Fin (576 * 128)) : GaussianInt :=
  (2 : GaussianInt)^62 * responseMatrixConvolution (responseGramChunkSource b)ᴴ
    (responseGramChunkWitness b) t +
    responseMatrixConvolution (responseGramChunkWitness b)ᴴ (responseGramChunkResidual data b) t

private theorem responseGramChunkConvolutionWord_eq (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023) :
    responseGramChunkConvolutionWord data b = responsePackRows 447 (responseGramChunkConvolutionCoeff data b) := by
  rw [responseGramChunkConvolutionWord, responseMatrixConvolutionProduct_eq _ _ responseGramConvolutionSep_eq,
    responseMatrixConvolutionProduct_eq _ _ responseGramConvolutionSep_eq]
  simp only [responsePackRows_eq_sum, responsePackPowers, responseGramPackingRadius,
    responseGramChunkConvolutionCoeff, Finset.sum_add_distrib, add_mul, Finset.mul_sum, mul_assoc]

private theorem responseGramChunkConvolutionCoeff_bound (data : Fin 1024 → ℕ × ℕ)
    (b : Fin 1023) (t : Fin (576 * 128)) :
    responseComponentBound (responseGramChunkConvolutionCoeff data b t) (2^414) := by
  have hx (k : Fin 64) (j : Fin 24) : responseComponentBound (responseGramChunkWitness b k j) (2^63) :=
    responseChunkedWitnessEntry_component_bound _ _
  have hb (j : Fin 24) (k : Fin 64) :
      responseComponentBound ((responseGramChunkSource b)ᴴ j k) (2^257) :=
    (responseNumericalSource_component_bound _ _).star
  have he (k : Fin 64) (j : Fin 24) :
      responseComponentBound (responseGramChunkResidual data b k j) (2^336) :=
    responseResidualOfChunkData_component_bound data _ _
  have hbX := responseMatrixConvolution_component_bound _ _ (by positivity) (by positivity) hb hx t
  have hXe := responseMatrixConvolution_component_bound (responseGramChunkWitness b)ᴴ _
    (by positivity) (by positivity) (fun j k => (hx k j).star) he t
  have h62 : |((2 : GaussianInt)^62).re| + |((2 : GaussianInt)^62).im| ≤ (2 : ℤ)^62 := by decide +kernel
  have h₁ := responseComponentBound.weightedMul (by positivity) h62 hbX
  exact (h₁.add hXe).mono (by norm_num)

private theorem responseGramChunkConvolutionCoeff_center (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023)
    (k : Fin 576) :
    responseGramChunkConvolutionCoeff data b (finProdFinEquiv (k, (63 : Fin 128))) =
      let ij := (finProdFinEquiv : Fin 24 × Fin 24 ≃ Fin 576).symm k
      responseGramChunkDense data b ij.1 ij.2 := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv : Fin 24 × Fin 24 ≃ Fin 576).surjective k
  simp only [responseGramChunkConvolutionCoeff, responseGramChunkDense, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Equiv.symm_apply_apply]
  have h₁ := responseMatrixConvolution_center (by decide : 0 < 64)
    (responseGramChunkSource b)ᴴ (responseGramChunkWitness b) i j
  have h₂ := responseMatrixConvolution_center (by decide : 0 < 64)
    (responseGramChunkWitness b)ᴴ (responseGramChunkResidual data b) i j
  exact congrArg₂ (fun u v : GaussianInt => (2 : GaussianInt)^62 * u + v) h₁ h₂

private theorem responsePackMatrix_eq_rows {m n : ℕ} (w : ℕ)
    (A : Matrix (Fin m) (Fin n) GaussianInt) :
    responsePackMatrix (2^w) A = responsePackRows w (fun k : Fin (m * n) =>
      let ij := (finProdFinEquiv : Fin m × Fin n ≃ Fin (m * n)).symm k
      A ij.1 ij.2) := by
  rw [responsePackRows_eq_sum]
  rfl

/-- Check the two Gaussian-integer components by comparing their masked center digits. -/
def responseGramChunkConvolutionCheck (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023) (expected : GaussianInt) : Prop :=
  let word := responseGramChunkConvolutionWord data b
  responsePackedCenterCheck 447 128 576 63 10 word.re expected.re ∧
    responsePackedCenterCheck 447 128 576 63 10 word.im expected.im

noncomputable instance (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023) (expected : GaussianInt) :
    Decidable (responseGramChunkConvolutionCheck data b expected) := by
  unfold responseGramChunkConvolutionCheck
  infer_instance

/-- The mask comparison proves the original packed Gram equality. -/
theorem responseGramChunkConvolutionCheck_correct (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023)
    (expected : GaussianInt) (h : responseGramChunkConvolutionCheck data b expected) :
    responsePackedGramBlockOfChunks data b = expected := by
  let f := responseGramChunkConvolutionCoeff data b
  let A := responseGramChunkDense data b
  have hre (j : Fin (576 * 128)) :
      -((2 : ℕ)^447 : ℤ) ≤ (f j).re ∧ (f j).re < ((2 : ℕ)^447 : ℤ) := by
    have hh : -(2 : ℤ)^414 ≤ (f j).re ∧ (f j).re ≤ (2 : ℤ)^414 :=
      abs_le.mp (responseGramChunkConvolutionCoeff_bound data b j).1
    norm_num at hh ⊢
    omega
  have him (j : Fin (576 * 128)) :
      -((2 : ℕ)^447 : ℤ) ≤ (f j).im ∧ (f j).im < ((2 : ℕ)^447 : ℤ) := by
    have hh : -(2 : ℤ)^414 ≤ (f j).im ∧ (f j).im ≤ (2 : ℤ)^414 :=
      abs_le.mp (responseGramChunkConvolutionCoeff_bound data b j).2
    norm_num at hh ⊢
    omega
  have hWord := responseGramChunkConvolutionWord_eq data b
  have hRe : responsePackedCenterCheck 447 128 576 63 10
      (responseSignedPack (2^447) (fun t => (f t).re)) expected.re := by
    simpa only [hWord, responsePackRows, responsePackColumns_re, Matrix.of_apply] using h.1
  have hIm : responsePackedCenterCheck 447 128 576 63 10
      (responseSignedPack (2^447) (fun t => (f t).im)) expected.im := by
    simpa only [hWord, responsePackRows, responsePackColumns_im, Matrix.of_apply] using h.2
  let e : Fin 24 × Fin 24 ≃ Fin 576 := finProdFinEquiv
  have hPacked : responsePackMatrix responseGramPackingRadius A =
      responsePackRows 447 (fun k : Fin 576 => A (e.symm k).1 (e.symm k).2) :=
    responsePackMatrix_eq_rows 447 A
  refine (responseGramChunkDense_pack data b).symm.trans (hPacked.trans ?_)
  apply Zsqrtd.ext
  · simp only [responsePackRows, responsePackColumns_re, Matrix.of_apply]
    have he := responsePackedCenterCheck_correct 447 63 10 (by decide : 63 < 128)
      (by decide : 576 ≤ 2^10) (fun t => (f t).re) hre expected.re hRe
    have hCenter : (fun k : Fin 576 => (f (finProdFinEquiv (k, (63 : Fin 128)))).re) =
        (fun k : Fin 576 => (A (e.symm k).1 (e.symm k).2).re) :=
      funext fun k => congrArg (fun z : GaussianInt => z.re) (responseGramChunkConvolutionCoeff_center data b k)
    exact (congrArg (responseSignedPack (2^447)) hCenter).symm.trans he
  · simp only [responsePackRows, responsePackColumns_im, Matrix.of_apply]
    have he := responsePackedCenterCheck_correct 447 63 10 (by decide : 63 < 128)
      (by decide : 576 ≤ 2^10) (fun t => (f t).im) him expected.im hIm
    have hCenter : (fun k : Fin 576 => (f (finProdFinEquiv (k, (63 : Fin 128)))).im) =
        (fun k : Fin 576 => (A (e.symm k).1 (e.symm k).2).im) :=
      funext fun k => congrArg (fun z : GaussianInt => z.im) (responseGramChunkConvolutionCoeff_center data b k)
    exact (congrArg (responseSignedPack (2^447)) hCenter).symm.trans he

private def responseGramChunkShiftWord (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023) : GaussianInt :=
  let X : Matrix (Fin 64) (Fin 24) GaussianInt :=
    Matrix.of fun k j => responseChunkedWitnessEntryShift (finProdFinEquiv (b, k)) j
  let E : Matrix (Fin 64) (Fin 24) GaussianInt :=
    Matrix.of fun k j => responseResidualOfChunkDataShift data (finProdFinEquiv (b, k)) j
  (2 : GaussianInt)^62 * responseMatrixConvolutionShiftProduct 448 (responseGramChunkSource b)ᴴ X +
    responseMatrixConvolutionShiftProduct 448 Xᴴ E

private theorem responseGramChunkShiftWord_eq (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023) :
    responseGramChunkShiftWord data b = responseGramChunkConvolutionWord data b := by
  have hr : 2 * responseGramPackingRadius = 2^448 := by rw [responseGramPackingRadius, pow_succ' 2 447]
  have hs : 2 * responseGramConvolutionSep = 2^(448 * (64 + 64)) := by
    rw [responseGramConvolutionSep_eq, hr, pow_mul]
  have hX : (Matrix.of fun (k : Fin 64) (j : Fin 24) =>
      responseChunkedWitnessEntryShift (finProdFinEquiv (b, k)) j) = responseGramChunkWitness b := by
    ext k j : 1
    exact responseChunkedWitnessEntryShift_eq _ _
  have hE : (Matrix.of fun (k : Fin 64) (j : Fin 24) =>
      responseResidualOfChunkDataShift data (finProdFinEquiv (b, k)) j) = responseGramChunkResidual data b := by
    simp only [responseResidualOfChunkDataShift_eq, responseGramChunkResidual]
  have hBX := responseMatrixConvolutionShiftProduct_eq 448 _ _ hr hs
    (responseGramChunkSource b)ᴴ (responseGramChunkWitness b)
  have hXE := responseMatrixConvolutionShiftProduct_eq 448 _ _ hr hs
    (responseGramChunkWitness b)ᴴ (responseGramChunkResidual data b)
  simp only [responseGramChunkShiftWord, responseGramChunkConvolutionWord, hX, hE, hBX, hXE]

/-- Compute the matrix word with shifts and check its actual signed center digits. -/
def responseGramChunkShiftCheck (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023) (expected : GaussianInt) : Prop :=
  let word := responseGramChunkShiftWord data b
  responsePackedCenterCheck 447 128 576 63 10 word.re expected.re ∧
    responsePackedCenterCheck 447 128 576 63 10 word.im expected.im

noncomputable instance (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023) (expected : GaussianInt) :
    Decidable (responseGramChunkShiftCheck data b expected) := by
  unfold responseGramChunkShiftCheck
  infer_instance

theorem responseGramChunkShiftCheck_correct (data : Fin 1024 → ℕ × ℕ) (b : Fin 1023)
    (expected : GaussianInt) (h : responseGramChunkShiftCheck data b expected) :
    responsePackedGramBlockOfChunks data b = expected := by
  apply responseGramChunkConvolutionCheck_correct
  simpa only [responseGramChunkShiftCheck, responseGramChunkConvolutionCheck,
    responseGramChunkShiftWord_eq] using h

end

end QMA1D
