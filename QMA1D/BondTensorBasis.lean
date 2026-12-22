import QMA1D.MatrixOperatorNorm
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Quantitative tensor-product expansion in two local Hermitian bases. -/

namespace QMA1D

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

theorem operatorNorm_le_card_mul_entry_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Nonempty κ] (M : Matrix ι κ ℂ) {B : ℝ}
    (hentry : ∀ i j, ‖M i j‖ ≤ B) :
    opNorm M ≤ (Fintype.card ι : ℝ) * (Fintype.card κ : ℝ) * B := by
  apply opNorm_le_of_unit_bound
  intro v hv
  have hr (i : ι) : ‖M.mulVec v i‖ ≤ (Fintype.card κ : ℝ) * B := by
    calc
      _ ≤ ∑ j : κ, ‖M i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : κ, B := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (norm_le_one_of_vecNormSq_eq_one hv j)).trans (hentry i j)
      _ = _ := by simp
  have hsum : ∑ i : ι, ‖M.mulVec v i‖ ≤ (Fintype.card ι : ℝ) * ((Fintype.card κ : ℝ) * B) := by
    calc
      _ ≤ ∑ _ : ι, (Fintype.card κ : ℝ) * B := Finset.sum_le_sum fun i _ => hr i
      _ = _ := by simp
  calc
    _ ≤ ∑ i : ι, ‖M.mulVec v i‖ := by
      rw [Real.sqrt_le_iff, vecNormSq_sum_normSq]
      refine ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, ?_⟩
      simp only [← Complex.sq_norm]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ => norm_nonneg _
    _ ≤ _ := hsum.trans_eq (by ring)

variable {ι κ α β : Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]

/-- Matrix block at a fixed pair of indices on the second tensor factor. -/
def bondBlock (K : Matrix (ι × κ) (ι × κ) ℂ) (i j : κ) : Matrix ι ι ℂ :=
  Matrix.of fun r s => K (r, i) (s, j)

omit [Fintype ι] [Fintype κ] in
theorem bondBlock_tensor_sum (P : α → Matrix ι ι ℂ) (Q : β → Matrix κ κ ℂ)
    (u : α × β → ℂ) (i j : κ) :
    bondBlock (∑ p : α × β, u p • (P p.1 ⊗ₖ Q p.2)) i j =
      ∑ a : α, (∑ b : β, u (a, b) * Q b i j) • P a := by
  ext r s
  simp only [bondBlock, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.kronecker_apply,
    smul_eq_mul, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem bond_tensor_independent (P : α → Matrix ι ι ℂ) (Q : β → Matrix κ κ ℂ)
    (hP : LinearIndependent ℂ P) (hQ : LinearIndependent ℂ Q) :
    LinearIndependent ℂ (fun p : α × β => P p.1 ⊗ₖ Q p.2) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro u hu p
  have hslice (i j : κ) : (∑ a : α, (∑ b : β, u (a, b) * Q b i j) • P a) = 0 := by
    rw [← bondBlock_tensor_sum, hu]
    rfl
  have hsecond (a : α) : (∑ b : β, u (a, b) • Q b) = 0 := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    exact (Fintype.linearIndependent_iff.mp hP) _ (hslice i j) a
  exact (Fintype.linearIndependent_iff.mp hQ) _ (hsecond p.1) p.2

private theorem complex_matrix_expansion {ι α : Type*} [Fintype ι] [Fintype α]
    (B : α → Matrix ι ι ℂ) (hB : LinearIndependent ℂ B) (hcard : Fintype.card α = Fintype.card ι * Fintype.card ι)
    (M : Matrix ι ι ℂ) : ∃ c : α → ℂ, (∑ k, c k • B k) = M := by
  have hspan := hB.span_eq_top_of_card_eq_finrank' (by simpa only [Module.finrank_matrix, Module.finrank_self, mul_one] using hcard)
  have hmem : M ∈ Submodule.span ℂ (Set.range B) := by rw [hspan]; exact Submodule.mem_top
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem

private theorem bondBlock_norm_le [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (K : Matrix (ι × κ) (ι × κ) ℂ) (i j : κ) :
    opNorm (bondBlock K i j) ≤ (Fintype.card ι : ℝ) ^ 2 * opNorm K := by
  rw [pow_two]
  exact operatorNorm_le_card_mul_entry_bound _ (fun r s =>
    matrix_entry_norm_le_operatorNorm K (r, i) (s, j))

theorem linearIndependent_of_bounded_coefficients {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (P : α → Matrix ι ι ℂ) (C : ℝ)
    (h : ∀ u : α → ℂ, ‖u‖ ≤ C * opNorm (∑ a, u a • P a))
    [DecidableEq ι] [Nonempty ι] : LinearIndependent ℂ P := by
  apply Fintype.linearIndependent_iff.mpr
  intro u hu a
  have hn := h u
  rw [hu, operatorNorm_eq_l2, norm_zero, mul_zero] at hn
  have hz : u = 0 := norm_eq_zero.mp (le_antisymm hn (norm_nonneg _))
  exact congrFun hz a

/-- Two independent and bounded local bases give a bounded real bond expansion.
The dimension factors here come from bounding a matrix norm by its entry sum. -/
theorem hermitian_tensor_basis_bounded [DecidableEq ι] [DecidableEq κ] [Nonempty ι] [Nonempty κ]
    (P : α → Matrix ι ι ℂ) (Q : β → Matrix κ κ ℂ)
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hα : Fintype.card α = Fintype.card ι * Fintype.card ι)
    (hβ : Fintype.card β = Fintype.card κ * Fintype.card κ)
    (hP : LinearIndependent ℂ P) (hQ : LinearIndependent ℂ Q)
    (hPH : ∀ a, (P a).IsHermitian) (hQH : ∀ b, (Q b).IsHermitian)
    (hPb : ∀ u : α → ℂ, ‖u‖ ≤ C₁ * opNorm (∑ a, u a • P a))
    (hQb : ∀ u : β → ℂ, ‖u‖ ≤ C₂ * opNorm (∑ b, u b • Q b))
    (K : Matrix (ι × κ) (ι × κ) ℂ) (hK : K.IsHermitian) :
    ∃ g : α × β → ℝ,
      (∑ p : α × β, (g p : ℂ) • (P p.1 ⊗ₖ Q p.2)) = K ∧
      ∀ p, |g p| ≤ (C₁ * C₂ * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) ^ 2) * opNorm K := by
  classical
  choose u hu using fun i j : κ => complex_matrix_expansion P hP hα (bondBlock K i j)
  let V (a : α) : Matrix κ κ ℂ := Matrix.of fun i j => u i j a
  let B := C₁ * (Fintype.card ι : ℝ) ^ 2 * opNorm K
  have huB (a : α) (i j : κ) : ‖V a i j‖ ≤ B := by
    change ‖u i j a‖ ≤ B
    calc
      _ ≤ ‖u i j‖ := norm_le_pi_norm _ _
      _ ≤ C₁ * opNorm (bondBlock K i j) := by simpa only [hu] using hPb (u i j)
      _ ≤ B := by
        unfold B
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (bondBlock_norm_le K i j) hC₁
  have hV (a : α) : opNorm (V a) ≤ (Fintype.card κ : ℝ) ^ 2 * B := by
    rw [pow_two]
    exact operatorNorm_le_card_mul_entry_bound _ (huB a)
  choose v hv using fun a : α => complex_matrix_expansion Q hQ hβ (V a)
  let c (p : α × β) := v p.1 p.2
  have hexp : (∑ p : α × β, c p • (P p.1 ⊗ₖ Q p.2)) = K := by
    ext ⟨r, i⟩ ⟨s, j⟩
    change bondBlock (∑ p : α × β, c p • (P p.1 ⊗ₖ Q p.2)) i j r s = bondBlock K i j r s
    rw [bondBlock_tensor_sum, ← hu i j]
    simp only [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hac : (∑ b : β, c (a, b) * Q b i j) = u i j a := by
      have he := congrArg (fun M : Matrix κ κ ℂ => M i j) (hv a)
      simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, V, Matrix.of_apply, c, Prod.fst,
        Prod.snd] using he
    rw [hac]
  have hcoef (p : α × β) : ‖c p‖ ≤
      (C₁ * C₂ * (Fintype.card ι : ℝ) ^ 2 * (Fintype.card κ : ℝ) ^ 2) * opNorm K := by
    calc
      _ ≤ ‖v p.1‖ := norm_le_pi_norm _ _
      _ ≤ C₂ * opNorm (V p.1) := by simpa only [hv] using hQb (v p.1)
      _ ≤ C₂ * ((Fintype.card κ : ℝ) ^ 2 * B) := mul_le_mul_of_nonneg_left (hV _) hC₂
      _ = _ := by dsimp only [B]; ring
  have hstar : (∑ p : α × β, star (c p) • (P p.1 ⊗ₖ Q p.2)) = K := by
    simpa only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_kronecker,
      (hPH _).eq, (hQH _).eq, hK.eq] using congrArg Matrix.conjTranspose hexp
  have hreal (p : α × β) : ((c p).re : ℂ) = c p := by
    apply Complex.conj_eq_iff_re.mp
    apply sub_eq_zero.mp
    apply Fintype.linearIndependent_iff.mp (bond_tensor_independent P Q hP hQ) (fun a => star (c a) - c a) _ p
    simp only [sub_smul, Finset.sum_sub_distrib, hstar, hexp, sub_self]
  refine ⟨fun p => (c p).re, by simpa only [hreal] using hexp, fun p => ?_⟩
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hreal]
  exact hcoef p

end
end QMA1D
