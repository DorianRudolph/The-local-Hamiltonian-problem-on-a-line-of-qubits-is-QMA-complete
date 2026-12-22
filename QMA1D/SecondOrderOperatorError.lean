import QMA1D.MatrixOperatorNorm

/-! Exact resolvent and off-diagonal norm estimates for the second-order reduction. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 700000

/-- Operator-norm form of the inverse difference identity. -/
theorem inverse_sub_inverse_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D C : Matrix ι ι ℂ) (hD : IsUnit D) (hC : IsUnit C) :
    ‖D⁻¹ - C⁻¹‖ ≤ ‖D⁻¹‖ * ‖C - D‖ * ‖C⁻¹‖ := by
  have he : D⁻¹ - C⁻¹ = D⁻¹ * (C - D) * C⁻¹ := by
    symm
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc D⁻¹ C C⁻¹,
      Matrix.mul_nonsing_inv C ((Matrix.isUnit_iff_isUnit_det C).1 hC), Matrix.mul_one,
      Matrix.nonsing_inv_mul D ((Matrix.isUnit_iff_isUnit_det D).1 hD), Matrix.one_mul]
  rw [he]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))

private theorem secondOrder_sandwich_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (X Y : Matrix ι κ ℂ) (F : Matrix κ κ ℂ) {u : ℝ} (hF : ‖F‖ ≤ u) :
    ‖X * F * Yᴴ‖ ≤ ‖X‖ * u * ‖Y‖ := by
  calc
    ‖X * F * Yᴴ‖ ≤ ‖X * F‖ * ‖Yᴴ‖ := Matrix.l2_opNorm_mul (X * F) Yᴴ
    _ = ‖X * F‖ * ‖Y‖ := by rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ ‖X‖ * u * ‖Y‖ := mul_le_mul_of_nonneg_right
      ((Matrix.l2_opNorm_mul X F).trans (mul_le_mul_of_nonneg_left hF (norm_nonneg X))) (norm_nonneg Y)

/-- The cross block of the perturbation, linear plus quadratic in its scale. -/
def secondOrderCross {ι κ : Type*} (e : ℝ) (B₁ B₂ : Matrix ι κ ℂ) : Matrix ι κ ℂ :=
  (e : ℂ) • B₁ + ((e^2 : ℝ) : ℂ) • B₂

/-- Replacing the shifted inverse by the reference inverse and retaining just the quadratic
term has the operator error appearing in AI-12, Tool 2. -/
theorem secondOrder_schur_error {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℂ) (B₁ B₂ : Matrix ι κ ℂ) (U R : Matrix κ κ ℂ)
    {e g v : ℝ} (he : 0 ≤ e)
    (hU : ‖U‖ ≤ 2 / g) (hDiff : ‖U - R‖ ≤ 4 * v / g^2) :
    let B := secondOrderCross e B₁ B₂
    ‖(A - B * U * Bᴴ) - (A - ((e^2 : ℝ) : ℂ) • (B₁ * R * B₁ᴴ))‖ ≤
      4 * e^2 * ‖B₁‖^2 * v / g^2 +
        (2 / g) * (2 * e^3 * ‖B₁‖ * ‖B₂‖ + e^4 * ‖B₂‖^2) := by
  let X := (e : ℂ) • B₁
  let Y := ((e^2 : ℝ) : ℂ) • B₂
  let F₁ := X * (U - R) * Xᴴ
  let F₂ := X * U * Yᴴ
  let F₃ := Y * U * Xᴴ
  let F₄ := Y * U * Yᴴ
  have hScale : X * R * Xᴴ = ((e^2 : ℝ) : ℂ) • (B₁ * R * B₁ᴴ) := by
    simp only [X, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, pow_two, Complex.ofReal_mul]
  have hExact : (A - (X + Y) * U * (X + Y)ᴴ) - (A - X * R * Xᴴ) =
      -(F₁ + F₂ + F₃ + F₄) := by
    simp only [F₁, F₂, F₃, F₄, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_sub, Matrix.sub_mul]
    abel
  change ‖(A - (X + Y) * U * (X + Y)ᴴ) - (A - ((e^2 : ℝ) : ℂ) • (B₁ * R * B₁ᴴ))‖ ≤ _
  rw [← hScale, hExact, norm_neg]
  have hx : ‖X‖ = e * ‖B₁‖ := by
    change ‖(e : ℂ) • B₁‖ = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg he]
  have hy : ‖Y‖ = e^2 * ‖B₂‖ := by
    change ‖((e^2 : ℝ) : ℂ) • B₂‖ = _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ‖F₁ + F₂ + F₃ + F₄‖ ≤ ‖F₁ + F₂ + F₃‖ + ‖F₄‖ := norm_add_le _ _
    _ ≤ ‖F₁ + F₂‖ + ‖F₃‖ + ‖F₄‖ :=
      add_le_add (norm_add_le (F₁ + F₂) F₃) (le_refl ‖F₄‖)
    _ ≤ ‖F₁‖ + ‖F₂‖ + ‖F₃‖ + ‖F₄‖ :=
      add_le_add (add_le_add (norm_add_le F₁ F₂) (le_refl ‖F₃‖)) (le_refl ‖F₄‖)
    _ ≤ ‖X‖ * (4 * v / g^2) * ‖X‖ + ‖X‖ * (2 / g) * ‖Y‖ +
          ‖Y‖ * (2 / g) * ‖X‖ + ‖Y‖ * (2 / g) * ‖Y‖ :=
      add_le_add (add_le_add (add_le_add (secondOrder_sandwich_norm_le X X (U - R) hDiff)
        (secondOrder_sandwich_norm_le X Y U hU))
        (secondOrder_sandwich_norm_le Y X U hU)) (secondOrder_sandwich_norm_le Y Y U hU)
    _ = _ := by rw [hx, hy]; ring

end

end QMA1D
