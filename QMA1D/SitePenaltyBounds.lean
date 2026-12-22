import QMA1D.SiteChainGap
import QMA1D.SiteTerminalBounds
import QMA1D.SiteProductSupport
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-! Uniform bounds for the local site penalties inside the parent ground spaces. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder MatrixOrder Kronecker Matrix.Norms.L2Operator

noncomputable section

theorem posSemidef_sub_of_matLe {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : matLe A B) : (B - A).PosSemidef := by
  have hH := hB.sub hA
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH
  intro v
  refine Complex.nonneg_iff.mpr ⟨?_, (Complex.conj_eq_iff_im.mp (hH.star_dotProduct_mulVec_comm v v)).symm⟩
  change 0 ≤ rayleigh (B - A) v
  rw [rayleigh_sub]
  exact sub_nonneg.mpr (h v)

theorem matrixPullback_isHermitian {ι κ : Type*} [Fintype ι]
    (W : Matrix ι κ ℂ) {A : Matrix ι ι ℂ} (h : A.IsHermitian) :
    (matrixPullback W A).IsHermitian := by
  change (Wᴴ * A * W)ᴴ = Wᴴ * A * W
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, h.eq, Matrix.mul_assoc]

theorem opNorm_le_of_matLe_scalar {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} {b : ℝ} (hb : 0 ≤ b) (hA : A.IsHermitian)
    (h₀ : matLe 0 A) (h₁ : matLe A ((b : ℂ) • 1)) : opNorm A ≤ b := by
  have hpos : A.PosSemidef := by
    simpa only [sub_zero] using posSemidef_sub_of_matLe Matrix.isHermitian_zero hA h₀
  have hI : ((b : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian :=
    Matrix.isHermitian_one.smul (Complex.conj_ofReal b)
  rw [operatorNorm_eq_l2]
  apply (CStarAlgebra.norm_le_iff_le_algebraMap A hb hpos.nonneg).mpr
  rw [Algebra.algebraMap_eq_smul_one]
  exact Matrix.le_iff.mpr (posSemidef_sub_of_matLe hA hI h₁)

theorem liftSite_norm_le {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : σ → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)] [∀ j, Nonempty (ι j)]
    (j : σ) (A : Matrix (ι j) (ι j) ℂ) : opNorm (liftSite j A) ≤ opNorm A := by
  rw [liftSite_eq_reindex, operatorNorm_reindex]
  exact operatorNorm_kronecker_one_le A

theorem liftSite_matLe {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : σ → Type*}
    [∀ j, Fintype (ι j)] [∀ j, DecidableEq (ι j)]
    (j : σ) {A B : Matrix (ι j) (ι j) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : matLe A B) : matLe (liftSite j A) (liftSite j B) := by
  apply matLe_of_posSemidef_sub
  rw [← liftSite_sub]
  exact liftSite_posSemidef j (posSemidef_sub_of_matLe hA hB h)

theorem liftSite_isHermitian {σ : Type*} [Fintype σ] [DecidableEq σ] {ι : σ → Type*}
    [∀ j, DecidableEq (ι j)] (j : σ) {A : Matrix (ι j) (ι j) ℂ}
    (hA : A.IsHermitian) : (liftSite j A).IsHermitian := by
  rw [liftSite_eq_reindex]
  apply Matrix.IsHermitian.reindex
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA.eq, Matrix.conjTranspose_one]

namespace SitePort

/-- The site square after compressing the site parent blocks. -/
def square : (p : SitePort) → ℂ → Matrix p.Index p.Index ℂ
  | .single, t => siteSquareOne (m := 63) auxSiteLadder t contactA
  | .first, t => siteSquareTwo (m := 63) auxSiteLadder t contactA
  | .second, t => siteSquareTwo (m := 63) auxSiteLadder t contactA

attribute [local irreducible] auxSiteLadder contactA siteRowsOne siteRowsTwo siteNormalizedTransfer

set_option maxRecDepth 4096 in
theorem square_dominates (p : SitePort) (t : ℂ) : matLe (p.comparison t) (p.square t) := by
  cases p <;> simp only [comparison, square]
  · exact siteSquareOne_dominates _ _ _
  · exact siteSquareTwo_dominates _ _ _
  · exact siteSquareTwo_dominates _ _ _

private theorem siteSquareOne_hermitian (t : ℂ) :
    (siteSquareOne (m := 63) auxSiteLadder t contactA).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_self _

set_option maxRecDepth 4096 in
theorem square_isHermitian (p : SitePort) (t : ℂ) : (p.square t).IsHermitian := by
  have hOne := siteSquareOne_hermitian t
  have hTwo : (siteSquareTwo (m := 63) auxSiteLadder t contactA).IsHermitian := by
    unfold siteSquareTwo siteTwoPortSum
    have h : ((1 : Matrix (Fin 64) (Fin 64) ℂ) ⊗ₖ siteSquareOne (m := 63) auxSiteLadder t contactA).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hOne.eq]
    exact (h.submatrix _).add h
  cases p <;> simp only [square]
  · exact hOne
  · exact hTwo
  · exact hTwo

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem square_terminal_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : SitePort) (t : ℝ), 0 ≤ t → t ≤ 1 →
      opNorm (matrixPullback (p.encoding t) (p.square t)) ≤ C * t ^ 128 := by
  obtain ⟨C, hC, hbound⟩ := auxSite_compressed_terminal_bound
  refine ⟨C, hC, fun p t h₀ h₁ => ?_⟩
  apply opNorm_le_of_matLe_scalar (mul_nonneg hC.le (pow_nonneg h₀ _))
    (matrixPullback_isHermitian _ (p.square_isHermitian t))
  · cases p <;> simp only [encoding, square]
    · exact (hbound t h₀ h₁).1.1
    · exact (hbound t h₀ h₁).2.1
    · exact (hbound t h₀ h₁).2.1
  · cases p <;> simp only [encoding, square]
    · exact (hbound t h₀ h₁).1.2
    · exact (hbound t h₀ h₁).2.2
    · exact (hbound t h₀ h₁).2.2

end SitePort

private theorem siteComparisonOne_continuous {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℕ → ℂ) (A : Matrix ι ι ℂ) : Continuous (fun t : ℝ => siteComparisonOne (m := m) f t A) := by
  have hB : Continuous (fun t : ℝ => siteBoundary (m := m) f t A) := by
    unfold siteBoundary
    exact continuous_const.add (Complex.continuous_ofReal.smul continuous_const)
  have hr : Continuous (fun t : ℝ => siteRowsOne (m := m) f t A) := by
    unfold siteRowsOne
    exact hB.matrix_submatrix _ _
  exact hr.matrix_conjTranspose.matrix_mul hr

private theorem siteComparisonTwo_continuous {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ℕ → ℂ) (A : Matrix ι ι ℂ) : Continuous (fun t : ℝ => siteComparisonTwo (m := m) f t A) := by
  simp_rw [siteComparisonTwo_eq_port_sum, siteTwoPortSum]
  have h : Continuous (fun t : ℝ => (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ⊗ₖ
      siteComparisonOne (m := m) f t A) := by
    apply continuous_matrix
    intro i j
    rw [show (fun t : ℝ => ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ⊗ₖ
      siteComparisonOne (m := m) f t A) i j) =
        (fun t : ℝ => (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) i.1 j.1 *
          siteComparisonOne (m := m) f t A i.2 j.2) from rfl]
    exact continuous_const.mul ((siteComparisonOne_continuous (m := m) f A).matrix_elem _ _)
  exact (h.matrix_submatrix siteSwap siteSwap).add h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem SitePort.comparison_uniform_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : SitePort) (t : ℝ), 0 ≤ t → t ≤ 1 → opNorm (p.comparison t) ≤ C := by
  have hcont (p : SitePort) : Continuous (fun t : ℝ => opNorm (p.comparison t)) := by
    simp_rw [operatorNorm_eq_l2]
    apply Continuous.norm
    cases p <;> simp only [SitePort.comparison]
    · exact siteComparisonOne_continuous _ _
    · exact siteComparisonTwo_continuous _ _
    · exact siteComparisonTwo_continuous _ _
  have hbound (p : SitePort) : ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      opNorm (p.comparison t) ≤ C := by
    have hCompact := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image (hcont p)
    obtain ⟨B, hB⟩ := hCompact.bddAbove
    exact ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _),
      fun t h₀ h₁ => (hB ⟨t, ⟨h₀, h₁⟩, rfl⟩).trans (le_max_right _ _)⟩
  choose C hC hCbound using hbound
  let B := max (C .single) (max (C .first) (C .second))
  refine ⟨B, (hC .single).trans_le (le_max_left _ _), fun p t h₀ h₁ => (hCbound p t h₀ h₁).trans ?_⟩
  cases p
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem SitePort.square_uniform_norm_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : SitePort) (t : ℝ), 0 ≤ t → t ≤ 1 → opNorm (p.square t) ≤ C := by
  let L := centralOccupationLadder 63 auxSiteLadder
  let B := 1 + opNorm L + opNorm contactA
  have hB : 0 < B := by dsimp only [B]; linarith [operatorNorm_nonneg L, operatorNorm_nonneg contactA]
  have hOne (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
      opNorm (siteSquareOne (m := 63) auxSiteLadder t contactA) ≤ B ^ 2 := by
    let D := siteBoundary (m := 63) auxSiteLadder t contactA
    have hD : opNorm D ≤ B := by
      change opNorm (L ⊗ₖ 1 + (t : ℂ) • ((1 : Matrix (Fin 64) (Fin 64) ℂ) ⊗ₖ contactA)) ≤ B
      refine (operatorNorm_add_le _ _).trans ?_
      calc
        _ ≤ opNorm L + opNorm contactA := by
          apply add_le_add (operatorNorm_kronecker_one_le L)
          refine (operatorNorm_smul_le _ _).trans ?_
          rw [Complex.norm_real, Real.norm_of_nonneg ht]
          exact (mul_le_of_le_one_left (operatorNorm_nonneg _) ht₁).trans (operatorNorm_one_kronecker_le contactA)
        _ ≤ _ := by dsimp only [B]; linarith
    have hAdj : opNorm Dᴴ = opNorm D := by
      rw [operatorNorm_eq_l2, Matrix.l2_opNorm_conjTranspose, ← operatorNorm_eq_l2]
    change opNorm (Dᴴ * D) ≤ B ^ 2
    exact (operatorNorm_mul_le _ _).trans (by rw [hAdj, ← sq]; exact (sq_le_sq₀ (operatorNorm_nonneg _) hB.le).mpr hD)
  have hTwo (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
      opNorm (siteSquareTwo (m := 63) auxSiteLadder t contactA) ≤ 2 * B ^ 2 := by
    let A := siteSquareOne (m := 63) auxSiteLadder t contactA
    let R := (1 : Matrix (Fin 64) (Fin 64) ℂ) ⊗ₖ A
    change opNorm (Matrix.reindex siteSwap.symm siteSwap.symm R + R) ≤ _
    refine (operatorNorm_add_le _ _).trans ?_
    rw [operatorNorm_reindex]
    have hR : opNorm R ≤ B ^ 2 := (operatorNorm_one_kronecker_le A).trans (hOne t ht ht₁)
    linarith
  refine ⟨2 * B ^ 2, by positivity, fun p t ht ht₁ => ?_⟩
  cases p
  · exact (hOne t ht ht₁).trans (by nlinarith [sq_nonneg B])
  · exact hTwo t ht ht₁
  · exact hTwo t ht ht₁

end
end QMA1D
