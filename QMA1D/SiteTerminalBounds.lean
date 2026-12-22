import QMA1D.SitePhysical
import QMA1D.SiteSquares

/-! The retained terminal energy of the normalized AI-12 site codes. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

variable {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

private theorem siteRayleigh_add {ι : Type*} [Fintype ι]
    (B C : Matrix ι ι ℂ) (v : ι → ℂ) : rayleigh (B + C) v = rayleigh B v + rayleigh C v := by
  simp only [rayleigh, Matrix.add_mulVec, innerVec_add_right, Complex.add_re]

omit [DecidableEq κ] in
private theorem siteRayleigh_pullback {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) (W : Matrix ι κ ℂ) (v : κ → ℂ) :
    rayleigh (Wᴴ * H * W) v = rayleigh H (W.mulVec v) := by
  simp only [rayleigh, ← Matrix.mulVec_mulVec, innerVec_conjTranspose_mulVec, conjTranspose_conjTranspose]

private theorem siteRayleigh_id_kronecker {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
    (B : Matrix ρ ρ ℂ) (v : ι × ρ → ℂ) :
    rayleigh ((1 : Matrix ι ι ℂ) ⊗ₖ B) v = ∑ r, rayleigh B (fun i => v (r, i)) := by
  have h (r : ι) (i : ρ) : (((1 : Matrix ι ι ℂ) ⊗ₖ B).mulVec v) (r, i) =
      B.mulVec (fun j => v (r, j)) i := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply, ite_mul]
  simp only [rayleigh, innerVec, Fintype.sum_prod_type, Complex.re_sum, h]

omit [DecidableEq κ] in
private theorem siteTwoPortSum_rayleigh
    (B : Matrix (Fin (m + 1) × κ) (Fin (m + 1) × κ) ℂ)
    (v : Fin (m + 1) × (Fin (m + 1) × κ) → ℂ) :
    rayleigh (siteTwoPortSum B) v =
      (∑ s : Fin (m + 1), rayleigh B (fun p => v (p.1, s, p.2))) +
      ∑ r : Fin (m + 1), rayleigh B (fun p => v (r, p)) := by
  let e : Equiv.Perm (Fin (m + 1) × (Fin (m + 1) × κ)) := siteSwap
  let R := (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ⊗ₖ B
  have he : R.submatrix siteSwap siteSwap = Matrix.reindex e.symm e.symm R := rfl
  change rayleigh (R.submatrix siteSwap siteSwap + R) v = _
  rw [siteRayleigh_add, he, rayleigh_reindex]
  unfold R
  rw [siteRayleigh_id_kronecker, siteRayleigh_id_kronecker]
  rfl

private theorem siteTerminalOne_rayleigh (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (v : Fin (m + 1) × κ → ℂ) :
    rayleigh (siteTerminalOne f t A) v =
      vecNormSq (t • A.mulVec (fun i => v (Fin.last m, i))) := by
  rw [siteTerminalOne, siteGram_rayleigh, siteTerminalRows_mulVec]

theorem siteSquareOne_dominates (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    matLe (siteComparisonOne (m := m) f t A) (siteSquareOne f t A) := by
  intro v
  rw [siteSquareOne_split, siteRayleigh_add, le_add_iff_nonneg_right, siteTerminalOne_rayleigh]
  exact vecNormSq_nonneg _

theorem siteSquareTwo_dominates (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    matLe (siteComparisonTwo (m := m) f t A) (siteSquareTwo f t A) := by
  intro v
  rw [siteSquareTwo_split, siteRayleigh_add, le_add_iff_nonneg_right, siteTwoPortSum_rayleigh]
  simp only [siteTerminalOne_rayleigh]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _)
    (Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _)

/-- Coefficient of the terminal energy from the occupation block indexed by `r, s`. -/
def siteTerminalBlockFactor (f : ℕ → ℂ) (A : Matrix κ κ ℂ) (r s : ℕ) : ℝ :=
  opNorm (A ^ (r + s + 1)) ^ 2 / (centralProduct f r * centralProduct f s)

private theorem siteTerminalBlockFactor_nonneg (f : ℕ → ℂ) (A : Matrix κ κ ℂ) (r s : ℕ) :
    0 ≤ siteTerminalBlockFactor f A r s :=
  div_nonneg (sq_nonneg _) (mul_nonneg
    (Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _)
    (Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _))

private theorem siteTerminalBlock_bound (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (r s : ℕ) (ht : Complex.normSq t ≤ 1) (v : κ → ℂ) :
    vecNormSq (t • A.mulVec ((centralAmplitude f t r * centralAmplitude f t s) •
      (A ^ (r + s)).mulVec v)) ≤
        (siteTerminalBlockFactor f A r s * Complex.normSq t ^ (r + 1)) * vecNormSq v := by
  let c := t * (centralAmplitude f t r * centralAmplitude f t s)
  have hc : Complex.normSq c = Complex.normSq t ^ (r + s + 1) /
      (centralProduct f r * centralProduct f s) := by
    simp only [c, Complex.normSq_mul, centralAmplitude_normSq, div_mul_div_comm, ← pow_add, pow_succ]
    ring
  rw [Matrix.mulVec_smul, smul_smul, Matrix.mulVec_mulVec, ← pow_succ',
    vecNormSq_smul, Complex.sq_norm]
  change Complex.normSq c * vecNormSq ((A ^ (r + s + 1)).mulVec v) ≤ _
  calc
    _ ≤ Complex.normSq c * (opNorm (A ^ (r + s + 1)) ^ 2 * vecNormSq v) :=
      mul_le_mul_of_nonneg_left (siteMulVec_normSq_le _ v) (Complex.normSq_nonneg _)
    _ = siteTerminalBlockFactor f A r s * Complex.normSq t ^ (r + s + 1) * vecNormSq v := by
      rw [hc, siteTerminalBlockFactor]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (Complex.normSq_nonneg t) ht (by omega))
      (siteTerminalBlockFactor_nonneg f A r s)) (vecNormSq_nonneg v)

/-- A fixed coefficient for the one-port terminal energy. -/
def siteTerminalFactorOne (m : ℕ) (f : ℕ → ℂ) (A : Matrix κ κ ℂ) : ℝ :=
  siteTerminalBlockFactor f A m 0

/-- A fixed coefficient for the terminal energy of both ports. -/
def siteTerminalFactorTwo (m : ℕ) (f : ℕ → ℂ) (A : Matrix κ κ ℂ) : ℝ :=
  2 * ∑ s : Fin (m + 1), siteTerminalBlockFactor f A m s

private theorem siteSquareOne_transfer_bound (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (hf : ∀ r < m, f r ≠ 0) (ht : Complex.normSq t ≤ 1) (v : κ → ℂ) :
    let e := rayleigh (siteSquareOne (m := m) f t A) ((siteTransferOne f t A).mulVec v)
    0 ≤ e ∧ e ≤ (siteTerminalFactorOne m f A * Complex.normSq t ^ (m + 1)) * vecNormSq v := by
  dsimp only
  let T := siteTransferOne (m := m) f t A
  have hmem : T.mulVec v ∈ LinearMap.range T.mulVecLin := ⟨v, rfl⟩
  rw [← siteComparisonOne_kernel_eq_range f t A hf] at hmem
  have hzero : (siteComparisonOne (m := m) f t A).mulVec (T.mulVec v) = 0 := hmem
  have henergy : rayleigh (siteComparisonOne (m := m) f t A) (T.mulVec v) = 0 := by
    simp [rayleigh, hzero, innerVec]
  rw [siteSquareOne_split, siteRayleigh_add, henergy, zero_add, siteTerminalOne_rayleigh]
  refine ⟨vecNormSq_nonneg _, ?_⟩
  change vecNormSq (t • A.mulVec ((centralAmplitude f t m • A ^ m).mulVec v)) ≤ _
  simpa only [siteTerminalFactorOne, centralAmplitude_zero, mul_one, add_zero, Matrix.smul_mulVec] using
    siteTerminalBlock_bound f t A m 0 ht v

private theorem siteSquareTwo_transfer_bound (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (hf : ∀ r < m, f r ≠ 0) (ht : Complex.normSq t ≤ 1) (v : κ → ℂ) :
    let e := rayleigh (siteSquareTwo (m := m) f t A) ((siteTransferTwo f t A).mulVec v)
    0 ≤ e ∧ e ≤ (siteTerminalFactorTwo m f A * Complex.normSq t ^ (m + 1)) * vecNormSq v := by
  dsimp only
  let T := siteTransferTwo (m := m) f t A
  have hmem : T.mulVec v ∈ LinearMap.range T.mulVecLin := ⟨v, rfl⟩
  rw [← siteComparisonTwo_kernel_eq_range f t A hf] at hmem
  have hzero : (siteComparisonTwo (m := m) f t A).mulVec (T.mulVec v) = 0 := hmem
  have henergy : rayleigh (siteComparisonTwo (m := m) f t A) (T.mulVec v) = 0 := by
    simp [rayleigh, hzero, innerVec]
  rw [siteSquareTwo_split, siteRayleigh_add, henergy, zero_add, siteTwoPortSum_rayleigh]
  simp only [siteTerminalOne_rayleigh]
  have hswap (s : Fin (m + 1)) (i : κ) : T.mulVec v (s, Fin.last m, i) =
      T.mulVec v (Fin.last m, s, i) := by
    change ((((centralAmplitude f t s * centralAmplitude f t m) • A ^ (s.val + m))).mulVec v) i =
      ((((centralAmplitude f t m * centralAmplitude f t s) • A ^ (m + s.val))).mulVec v) i
    rw [mul_comm (centralAmplitude f t s), Nat.add_comm s.val m]
  change let e := (∑ s : Fin (m + 1), vecNormSq (t • A.mulVec (fun i => T.mulVec v (Fin.last m, s, i)))) +
    ∑ s : Fin (m + 1), vecNormSq (t • A.mulVec (fun i => T.mulVec v (s, Fin.last m, i)))
    0 ≤ e ∧ e ≤ _
  simp only [hswap]
  refine ⟨add_nonneg (Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _)
    (Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _), ?_⟩
  have hsum : (∑ s : Fin (m + 1), vecNormSq (t • A.mulVec (fun i => T.mulVec v (Fin.last m, s, i)))) ≤
      ∑ s : Fin (m + 1), (siteTerminalBlockFactor f A m s * Complex.normSq t ^ (m + 1)) * vecNormSq v := by
    refine Finset.sum_le_sum fun s _ => ?_
    change vecNormSq (t • A.mulVec (((centralAmplitude f t m * centralAmplitude f t s) •
      A ^ (m + s.val)).mulVec v)) ≤ _
    rw [Matrix.smul_mulVec]
    exact siteTerminalBlock_bound f t A m s ht v
  refine (add_le_add hsum hsum).trans_eq ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, siteTerminalFactorTwo]
  ring

private theorem siteNormalizedTransfer_energy_bound {ι : Type*} [Fintype ι]
    (H : Matrix ι ι ℂ) (T : Matrix ι κ ℂ) (hT : Function.Injective T.mulVec)
    (hfree : ∀ v, vecNormSq v ≤ vecNormSq (T.mulVec v)) (C : ℝ) (hC : 0 ≤ C)
    (henergy : ∀ v, 0 ≤ rayleigh H (T.mulVec v) ∧ rayleigh H (T.mulVec v) ≤ C * vecNormSq v) :
    let W := siteNormalizedTransfer T
    matLe 0 (Wᴴ * H * W) ∧ matLe (Wᴴ * H * W) ((C : ℂ) • 1) := by
  dsimp only
  let W := siteNormalizedTransfer T
  have hw (v : κ → ℂ) : W.mulVec v = T.mulVec ((siteGramRoot T)⁻¹.mulVec v) := by
    rw [show W = T * (siteGramRoot T)⁻¹ from rfl, ← Matrix.mulVec_mulVec]
  have hnorm (v : κ → ℂ) : vecNormSq (W.mulVec v) = vecNormSq v := by
    rw [← siteGram_rayleigh W, siteNormalizedTransfer_isometry T hT]
    simp only [rayleigh, Matrix.one_mulVec, vecNormSq]
  have hraw (v : κ → ℂ) := henergy ((siteGramRoot T)⁻¹.mulVec v)
  constructor
  · intro v
    rw [siteRayleigh_pullback H W, hw]
    simpa only [rayleigh, Matrix.zero_mulVec, innerVec, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      Complex.zero_re] using (hraw v).1
  · intro v
    rw [siteRayleigh_pullback H W, rayleigh_real_smul]
    have hle := hfree ((siteGramRoot T)⁻¹.mulVec v)
    rw [← hw, hnorm] at hle
    rw [hw]
    rw [show rayleigh (1 : Matrix κ κ ℂ) v = vecNormSq v from by
      rw [rayleigh, Matrix.one_mulVec, vecNormSq]]
    exact (hraw v).2.trans (mul_le_mul_of_nonneg_left hle hC)

/-- The compressed bare one-port square is positive and has terminal energy of order `|t|^(2m+2)`. -/
theorem siteSquareOne_compression_bound (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (hf : ∀ r < m, f r ≠ 0) (ht : Complex.normSq t ≤ 1) :
    let W := siteNormalizedTransfer (siteTransferOne (m := m) f t A)
    let H := Wᴴ * siteSquareOne f t A * W
    matLe 0 H ∧ matLe H (((siteTerminalFactorOne m f A * Complex.normSq t ^ (m + 1) : ℝ) : ℂ) • 1) := by
  apply siteNormalizedTransfer_energy_bound _ _ (siteTransferOne_injective f t A)
  · intro v
    simpa only [siteTransferOne_mulVec, Fin.val_zero, siteBlock_zero] using
      siteNormSq_slice_le ((siteTransferOne (m := m) f t A).mulVec v) 0
  · exact mul_nonneg (siteTerminalBlockFactor_nonneg f A m 0) (pow_nonneg (Complex.normSq_nonneg _) _)
  · exact siteSquareOne_transfer_bound f t A hf ht

/-- The compressed bare two-port square obeys the same drive exponent. -/
theorem siteSquareTwo_compression_bound (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (hf : ∀ r < m, f r ≠ 0) (ht : Complex.normSq t ≤ 1) :
    let W := siteNormalizedTransfer (siteTransferTwo (m := m) f t A)
    let H := Wᴴ * siteSquareTwo f t A * W
    matLe 0 H ∧ matLe H (((siteTerminalFactorTwo m f A * Complex.normSq t ^ (m + 1) : ℝ) : ℂ) • 1) := by
  apply siteNormalizedTransfer_energy_bound _ _ (siteTransferTwo_injective f t A)
  · intro v
    let w := (siteTransferTwo (m := m) f t A).mulVec v
    have h0 := siteNormSq_slice_le (fun p : Fin (m + 1) × κ => w (0, p)) 0
    have h1 := siteNormSq_slice_le w 0
    simpa only [w, siteTransferTwo_mulVec, Fin.val_zero, siteBlock_zero] using h0.trans h1
  · exact mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ =>
      siteTerminalBlockFactor_nonneg f A m s)) (pow_nonneg (Complex.normSq_nonneg _) _)
  · exact siteSquareTwo_transfer_bound f t A hf ht

private theorem siteScalar_mono {a b : ℝ} (hab : a ≤ b) :
    matLe ((a : ℂ) • (1 : Matrix κ κ ℂ)) ((b : ℂ) • (1 : Matrix κ κ ℂ)) := by
  intro v
  rw [rayleigh_real_smul, rayleigh_real_smul,
    show rayleigh (1 : Matrix κ κ ℂ) v = vecNormSq v from by
      rw [rayleigh, Matrix.one_mulVec, vecNormSq]]
  exact mul_le_mul_of_nonneg_right hab (vecNormSq_nonneg v)

private theorem site_uniform_terminal_bound (m : ℕ) (f : ℕ → ℂ) (A : Matrix κ κ ℂ)
    (hf : ∀ r < m, f r ≠ 0) :
    ∃ C > (0 : ℝ), ∀ t : ℂ, Complex.normSq t ≤ 1 →
      let W₁ := siteNormalizedTransfer (siteTransferOne (m := m) f t A)
      let W₂ := siteNormalizedTransfer (siteTransferTwo (m := m) f t A)
      let H₁ := W₁ᴴ * siteSquareOne f t A * W₁
      let H₂ := W₂ᴴ * siteSquareTwo f t A * W₂
      (matLe 0 H₁ ∧ matLe H₁ (((C * Complex.normSq t ^ (m + 1) : ℝ) : ℂ) • 1)) ∧
      (matLe 0 H₂ ∧ matLe H₂ (((C * Complex.normSq t ^ (m + 1) : ℝ) : ℂ) • 1)) := by
  let C₁ := siteTerminalFactorOne m f A
  let C₂ := siteTerminalFactorTwo m f A
  have hC₁ : 0 ≤ C₁ := siteTerminalBlockFactor_nonneg f A m 0
  have hC₂ : 0 ≤ C₂ := mul_nonneg (by norm_num) (Finset.sum_nonneg fun s _ =>
    siteTerminalBlockFactor_nonneg f A m s)
  let C := 1 + C₁ + C₂
  have hC : 0 < C := by dsimp only [C]; linarith
  have hle₁ : C₁ ≤ C := by dsimp only [C]; linarith
  have hle₂ : C₂ ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC, fun t ht => ?_⟩
  obtain ⟨h₁lo, h₁hi⟩ := siteSquareOne_compression_bound f t A hf ht
  obtain ⟨h₂lo, h₂hi⟩ := siteSquareTwo_compression_bound f t A hf ht
  exact ⟨⟨h₁lo, fun v => (h₁hi v).trans (siteScalar_mono
    (mul_le_mul_of_nonneg_right hle₁ (pow_nonneg (Complex.normSq_nonneg t) _)) v)⟩,
    ⟨h₂lo, fun v => (h₂hi v).trans (siteScalar_mono
      (mul_le_mul_of_nonneg_right hle₂ (pow_nonneg (Complex.normSq_nonneg t) _)) v)⟩⟩

attribute [local irreducible] auxSiteLadder contactA siteNormalizedTransfer

/-- A single positive constant bounds the bare-square energy on both normalized
site codes of the paper. The depth 63 yields the exponent 128. -/
theorem auxSite_compressed_terminal_bound :
    ∃ C > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      let W₁ := siteNormalizedTransfer (siteTransferOne (m := 63) auxSiteLadder (t : ℂ) contactA)
      let W₂ := siteNormalizedTransfer (siteTransferTwo (m := 63) auxSiteLadder (t : ℂ) contactA)
      let H₁ := W₁ᴴ * siteSquareOne auxSiteLadder (t : ℂ) contactA * W₁
      let H₂ := W₂ᴴ * siteSquareTwo auxSiteLadder (t : ℂ) contactA * W₂
      (matLe 0 H₁ ∧ matLe H₁ (((C * t ^ 128 : ℝ) : ℂ) • 1)) ∧
      (matLe 0 H₂ ∧ matLe H₂ (((C * t ^ 128 : ℝ) : ℂ) • 1)) := by
  obtain ⟨C, hC, bound⟩ := site_uniform_terminal_bound 63 auxSiteLadder contactA
    (fun _ => auxSiteLadder_ne_zero)
  refine ⟨C, hC, fun t h₀ h₁ => ?_⟩
  have ht_sq : Complex.normSq (t : ℂ) = t ^ 2 := by rw [Complex.normSq_ofReal, pow_two]
  have ht : Complex.normSq (t : ℂ) ≤ 1 := by
    rw [ht_sq]
    simpa only [one_pow] using (sq_le_sq₀ h₀ zero_le_one).mpr h₁
  have ht_pow : Complex.normSq (t : ℂ) ^ (63 + 1) = t ^ 128 := by
    rw [ht_sq, ← pow_mul]
  simpa only [ht_pow] using bound (t : ℂ) ht

end
end QMA1D
