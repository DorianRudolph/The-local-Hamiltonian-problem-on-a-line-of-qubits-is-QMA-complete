import QMA1D.PathXYZRounded
import QMA1D.EncodedBlockCoordinates
import QMA1D.XYZCoefficientNorm
import QMA1D.PathScaleGrowth

/-! A physical norm budget bounds every rounded coefficient of the first reduction. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 1500000
set_option exponentiation.threshold 8192
set_option maxRecDepth 8192

/-- Sum of the three fixed isolated parent-block norm bounds. -/
def pathParentNormConstant : ℝ :=
  1 + opNorm dataParentChain.toMatrix + opNorm (weightedChainXYZ medD medWeights).toMatrix +
    opNorm (weightedChainXYZ 63 auxWeights).toMatrix

theorem pathParentNormConstant_pos : 0 < pathParentNormConstant := by
  have hD := operatorNorm_nonneg dataParentChain.toMatrix
  have hM := operatorNorm_nonneg (weightedChainXYZ medD medWeights).toMatrix
  have hA := operatorNorm_nonneg (weightedChainXYZ 63 auxWeights).toMatrix
  unfold pathParentNormConstant
  linarith

theorem pathParentHamiltonian_norm_le (n : ℕ) :
    opNorm (pathParentHamiltonian n) ≤ 4 * (n : ℝ) * pathParentNormConstant := by
  let C := pathParentNormConstant
  have hD := operatorNorm_nonneg dataParentChain.toMatrix
  have hM := operatorNorm_nonneg (weightedChainXYZ medD medWeights).toMatrix
  have hA := operatorNorm_nonneg (weightedChainXYZ 63 auxWeights).toMatrix
  have h (b : PathParentBlock n) : opNorm ((pathParentBlockChain b).toMatrix) ≤ C := by
    rcases b with _ | (_ | _)
    · dsimp only [pathParentBlockChain, C, pathParentNormConstant]
      linarith
    · dsimp only [pathParentBlockChain, C, pathParentNormConstant]
      linarith
    · dsimp only [pathParentBlockChain, C, pathParentNormConstant]
      linarith
  have hCard : Fintype.card (PathParentBlock n) ≤ 4 * n := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]
    omega
  have hCardR : (Fintype.card (PathParentBlock n) : ℝ) ≤ 4 * (n : ℝ) := by exact_mod_cast hCard
  letI : ∀ b : PathParentBlock n, Nonempty (Fin (2 ^ pathParentBlockLength b)) := fun b =>
    ⟨⟨0, Nat.pow_pos (by decide : 0 < 2)⟩⟩
  unfold pathParentHamiltonian
  refine (operatorNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : PathParentBlock n, C := by
      refine Finset.sum_le_sum fun b _ => ?_
      exact (liftSite_norm_le (ι := fun j : PathParentBlock n => Fin (2 ^ pathParentBlockLength j))
        b (pathParentBlockChain b).toMatrix).trans (h b)
    _ = (Fintype.card (PathParentBlock n) : ℝ) * C := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hCardR pathParentNormConstant_pos.le

theorem pathRotatedPhysicalMatrix_norm_le {n : ℕ} (hn : 1 ≤ n)
    (A : Matrix (PathPhysicalConfig n) (PathPhysicalConfig n) ℂ) :
    opNorm (pathRotatedPhysicalMatrix hn A) ≤ opNorm A := by
  let e := pathPhysicalSpinEquiv hn
  let f := spinBasis 2 (nPath n)
  let U := siteTensor (fun j => (pathCliffordUnitary (pathQubitKind hn j))ᴴ)
  have hU : Uᴴ * U = 1 := siteTensor_isometry _ (fun j => by
    rw [Matrix.conjTranspose_conjTranspose, pathCliffordUnitary_mul_adjoint])
  rw [pathRotatedPhysicalMatrix_apply, operatorNorm_reindex f f]
  change opNorm (matrixPullback U (Matrix.reindex e e A)) ≤ opNorm A
  rw [operatorNorm_eq_l2, ← operatorNorm_reindex e e A, operatorNorm_eq_l2]
  exact matrixPullback_norm_le_of_unitary U _ hU (mul_eq_one_comm.mp hU)

theorem pathPhysicalXYZ_norm_le {n : ℕ} (hn : 1 ≤ n) (Δp : ℕ) (t s τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ))
    (u : Fin (n - 1) → Fin medD → ℝ) {M : ℝ}
    (hM : opNorm (pathPhysicalPerturbation t s τ left right center u) ≤ M) :
    opNorm (pathPhysicalXYZ hn Δp t s τ left right center u).toMatrix ≤
      (Δp : ℝ) * (4 * (n : ℝ) * pathParentNormConstant) + M := by
  rw [pathPhysicalXYZ_toMatrix]
  refine (pathRotatedPhysicalMatrix_norm_le hn _).trans ?_
  unfold pathPhysicalBlockHamiltonian
  refine (operatorNorm_add_le _ _).trans (add_le_add ?_ hM)
  refine (operatorNorm_smul_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg Δp)]
  exact mul_le_mul_of_nonneg_left (pathParentHamiltonian_norm_le n) (Nat.cast_nonneg Δp)

/-- A bound for the unrounded physical operator yields a common bound for its dyadic coefficients. -/
theorem xyzChainRound_coefficient_bound {n : ℕ} (H : XYZChain n) (bits : ℕ) {M : ℝ}
    (hM : opNorm H.toMatrix ≤ M) :
    |(xyzChainRound bits H).scalar| ≤ M + 1 ∧
      (∀ e a, |(xyzChainRound bits H).exchange e a| ≤ M + 1) ∧
      (∀ i a, |(xyzChainRound bits H).field i a| ≤ M + 1) := by
  have hb : 1 / (2 : ℝ)^bits ≤ 1 := by
    exact (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans_eq (by norm_num)
  have hRound {x : ℝ} (h : |x| ≤ M) : |(roundDyadic bits x : ℝ)| ≤ M + 1 := by
    calc
      _ = |(roundDyadic bits x : ℝ) - x + x| := by rw [sub_add_cancel]
      _ ≤ |(roundDyadic bits x : ℝ) - x| + |x| := abs_add_le _ _
      _ ≤ _ := by linarith [(roundDyadic_error bits x).trans hb]
  obtain ⟨hS, hE, hF⟩ := xyzChain_coefficients_le_opNorm H
  exact ⟨hRound (hS.trans hM), fun e a => hRound ((hE e a).trans hM),
    fun i a => hRound ((hF i a).trans hM)⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
theorem pathRoundedCoefficientBudget_growth {n η M B : ℝ} (hn : 1 ≤ n) (hη : 0 < η) (hη₁ : η ≤ 1)
    (hM : 0 ≤ M) (hB : 0 < B) {d : ℕ} (hGrowth : M ≤ B * (n / η)^d) :
    let C := ((2*B + B^2 + 1) / pathParentGap + 1) * (4 * pathParentNormConstant) + B + 1
    (parentPenaltyScale pathParentGap M η : ℝ) * (4 * n * pathParentNormConstant) + M + 1 ≤
      C * (n / η)^(2*d + 2) := by
  intro C
  let X := n / η
  have hn₀ := zero_lt_one.trans_le hn
  have hX : 1 ≤ X := (le_div_iff₀ hη).2 (by linarith)
  have hX₀ : 0 ≤ X := zero_le_one.trans hX
  have hnX : n ≤ X := (le_div_iff₀ hη).2 (mul_le_of_le_one_right hn₀.le hη₁)
  have hInv : 1 / η ≤ X := div_le_div_of_nonneg_right hn hη.le
  have hScale := parentPenaltyScale_growth (γ := pathParentGap) (d := d) pathParentGap_pos hη hM hB.le hX hGrowth hInv
  have hC := pathParentNormConstant_pos
  have hPow : X^d ≤ X^(2*d + 2) := pow_le_pow_right₀ hX (by omega)
  have hOne : 1 ≤ X^(2*d + 2) := one_le_pow₀ hX
  let A := (2*B + B^2 + 1) / pathParentGap + 1
  have hA : 0 ≤ A := by dsimp only [A]; have := pathParentGap_pos; positivity
  calc
    _ ≤ (A * X^(2*d + 1)) * (4 * X * pathParentNormConstant) + B * X^(2*d + 2) + X^(2*d + 2) := by
      refine add_le_add (add_le_add ?_ (hGrowth.trans (mul_le_mul_of_nonneg_left hPow hB.le))) hOne
      exact mul_le_mul hScale (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnX (by norm_num)) hC.le)
        (by positivity) (mul_nonneg hA (pow_nonneg hX₀ _))
    _ = _ := by dsimp only [A, C]; rw [show 2*d + 2 = 2*d + 1 + 1 by omega, pow_succ]; ring

end

end QMA1D
