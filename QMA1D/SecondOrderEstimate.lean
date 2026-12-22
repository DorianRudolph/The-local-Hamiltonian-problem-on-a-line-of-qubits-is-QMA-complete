import QMA1D.SecondOrderGroundEnergy

/-! The second-order estimate in the paper's full perturbation norms. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 1500000

/-- An off-diagonal block has norm at most that of its enclosing operator. -/
theorem secondOrder_cross_norm_le {d k : ℕ} [NeZero k]
    (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin k) ℂ)
    (C : Matrix (Fin k) (Fin k) ℂ) :
    ‖B‖ ≤ ‖blockHerm A B C‖ := by
  let V := blockHerm A B C
  haveI : Nonempty (Fin d ⊕ Fin k) := ⟨Sum.inr 0⟩
  rw [← operatorNorm_eq_l2 B, ← operatorNorm_eq_l2 (blockHerm A B C)]
  apply opNorm_le_of_unit_bound
  intro u hu
  let x : Fin d ⊕ Fin k → ℂ := Sum.elim 0 u
  have hx : vecNormSq x = 1 := by
    rw [vecNormSq_sum_normSq, Fintype.sum_sum_type]
    simp only [x, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, map_zero, Finset.sum_const_zero, zero_add]
    rwa [← vecNormSq_sum_normSq]
  have hleft (i : Fin d) : (V.mulVec x) (Sum.inl i) = (B.mulVec u) i := by
    simp [V, x, blockHerm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hsq : vecNormSq (B.mulVec u) ≤ vecNormSq (V.mulVec x) := by
    rw [vecNormSq_sum_normSq, vecNormSq_sum_normSq, Fintype.sum_sum_type]
    simp_rw [hleft]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  calc
    _ ≤ Real.sqrt (vecNormSq (V.mulVec x)) := Real.sqrt_le_sqrt hsq
    _ ≤ _ := by
      have h := opNorm_mulVec_le V x
      rw [hx, Real.sqrt_one, mul_one] at h
      exact h

theorem secondOrderPerturbation_eq {d k : ℕ} (e : ℝ)
    (A₂ : Matrix (Fin d) (Fin d) ℂ) (B₁ B₂ : Matrix (Fin d) (Fin k) ℂ)
    (C₁ C₂ : Matrix (Fin k) (Fin k) ℂ) :
    secondOrderPerturbation e A₂ B₁ B₂ C₁ C₂ =
      (e : ℂ) • blockHerm 0 B₁ C₁ + ((e^2 : ℝ) : ℂ) • blockHerm A₂ B₂ C₂ := by
  unfold secondOrderPerturbation secondOrderCross blockHerm
  simp only [Matrix.fromBlocks_smul, Matrix.fromBlocks_add, smul_zero, zero_add,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]

/-- Tool 2 of AI-12, expressed in the block basis of the ground space and its orthogonal
complement. The linear perturbation has zero ground-space block. -/
theorem secondOrder_ground_energy_estimate {d k : ℕ} [NeZero d] [NeZero k]
    (A₂ : Matrix (Fin d) (Fin d) ℂ) (B₁ B₂ : Matrix (Fin d) (Fin k) ℂ)
    (C₀ C₁ C₂ : Matrix (Fin k) (Fin k) ℂ) (hA₂ : A₂.IsHermitian)
    (hC₁ : C₁.IsHermitian) (hC₂ : C₂.IsHermitian)
    {e g : ℝ} (he : 0 ≤ e) (hg : 0 < g) (hGap : (C₀ - (g : ℂ) • 1).PosSemidef)
    (hV : ‖(e : ℂ) • blockHerm 0 B₁ C₁ + ((e^2 : ℝ) : ℂ) • blockHerm A₂ B₂ C₂‖ ≤ g / 4) :
    let V₁ := blockHerm 0 B₁ C₁
    let V₂ := blockHerm A₂ B₂ C₂
    let V := (e : ℂ) • V₁ + ((e^2 : ℝ) : ℂ) • V₂
    let H := blockHerm (0 : Matrix (Fin d) (Fin d) ℂ) 0 C₀ + V
    let T := ((e^2 : ℝ) : ℂ) • (A₂ - B₁ * C₀⁻¹ * B₁ᴴ)
    |Emin H - Emin T| ≤
      4 * e^2 * ‖V₁‖^2 * ‖V‖ / g^2 +
        (2 / g) * (2 * e^3 * ‖V₁‖ * ‖V₂‖ + e^4 * ‖V₂‖^2) := by
  intro V₁ V₂ V H T
  have hEq : secondOrderPerturbation e A₂ B₁ B₂ C₁ C₂ = V :=
    secondOrderPerturbation_eq e A₂ B₁ B₂ C₁ C₂
  have hPert : ‖secondOrderPerturbation e A₂ B₁ B₂ C₁ C₂‖ ≤ ‖V‖ := by rw [hEq]
  have hSmall : ‖V‖ ≤ g / 4 := hV
  have h := secondOrder_block_ground_energy A₂ B₁ B₂ C₀ C₁ C₂ hA₂ hC₁ hC₂ he hg hSmall hGap hPert
  have hb₁ : ‖B₁‖ ≤ ‖V₁‖ := secondOrder_cross_norm_le 0 B₁ C₁
  have hb₂ : ‖B₂‖ ≤ ‖V₂‖ := secondOrder_cross_norm_le A₂ B₂ C₂
  calc
    _ ≤ 4 * e^2 * ‖B₁‖^2 * ‖V‖ / g^2 +
          (2 / g) * (2 * e^3 * ‖B₁‖ * ‖B₂‖ + e^4 * ‖B₂‖^2) := by
      simpa only [hEq] using h
    _ ≤ _ := by gcongr

end

end QMA1D
