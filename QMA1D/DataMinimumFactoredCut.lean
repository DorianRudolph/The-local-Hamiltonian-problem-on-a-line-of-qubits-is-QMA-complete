import QMA1D.SitePairPullback

/-! A positive operator whose range shares one fixed local factor is a product penalty. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

def rightFactorEncoding {α β : Type*} [DecidableEq α] (v : β → ℂ) :
    Matrix (α × β) α ℂ :=
  Matrix.of fun x i => if x.1 = i then v x.2 else 0

private theorem rightFactorEncoding_isometry {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    {v : β → ℂ} (hv : vecNormSq v = 1) :
    (rightFactorEncoding (α := α) v)ᴴ * rightFactorEncoding (α := α) v = (1 : Matrix α α ℂ) := by
  have hNorm : (∑ j, star (v j) * v j) = 1 := by
    rw [← Complex.ofReal_one, ← hv, vecNormSq_sum_normSq]
    simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_sum]
  ext i j : 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rightFactorEncoding, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, apply_ite star, star_zero]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, ite_mul, mul_ite, mul_zero, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, hNorm]
    have h (x : α) : (if x = i then if x = i then (1 : ℂ) else 0 else 0) =
        (if x = i then 1 else 0) := by by_cases hx : x = i <;> simp [hx]
    simp only [h]
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  · have hZero (x : α) : (∑ y : β, (if x = i then star (v y) else 0) * (if x = j then v y else 0)) = 0 := by
      by_cases hx : x = i
      · subst x
        simp [hij]
      · simp [hx]
    simp only [hZero, Finset.sum_const_zero, if_neg hij]

private theorem rightFactorEncoding_kronecker {α β : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix α α ℂ) (v : β → ℂ) :
    rightFactorEncoding v * A * (rightFactorEncoding v)ᴴ =
      A ⊗ₖ Matrix.vecMulVec v (star v) := by
  ext ⟨i, j⟩ ⟨k, l⟩ : 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rightFactorEncoding, Matrix.of_apply,
    apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  ring

/-- In a normalized fixed right factor, a Hermitian penalty is exactly its compression
on the left tensored with the right rank-one projection. -/
theorem fixedRightFactor_penalty {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : Matrix (α × β) (α × β) ℂ) (hP : P.IsHermitian) (v : β → ℂ) (hv : vecNormSq v = 1)
    (hRange : ∀ ψ : α × β → ℂ, ∃ f : α → ℂ,
      P.mulVec ψ = (rightFactorEncoding v).mulVec f) :
    P = matrixPullback (rightFactorEncoding v) P ⊗ₖ Matrix.vecMulVec v (star v) := by
  let W := rightFactorEncoding (α := α) v
  let E := W * Wᴴ
  have hW : Wᴴ * W = 1 := rightFactorEncoding_isometry hv
  have hP' : E * P = P := by
    apply Matrix.mulVec_injective
    funext ψ
    obtain ⟨f, hf⟩ := hRange ψ
    rw [← Matrix.mulVec_mulVec, hf]
    change (W * Wᴴ).mulVec (W.mulVec f) = W.mulVec f
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hW, Matrix.mul_one]
  have hP'' : P * E = P := by
    have h := congrArg Matrix.conjTranspose hP'
    have hE : Eᴴ = E := by simp only [E, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rwa [Matrix.conjTranspose_mul, hP.eq, hE] at h
  calc
    _ = E * P * E := by rw [hP', hP'']
    _ = W * matrixPullback W P * Wᴴ := by
      change (W * Wᴴ) * P * (W * Wᴴ) = W * (Wᴴ * P * W) * Wᴴ
      simp only [Matrix.mul_assoc]
    _ = _ := rightFactorEncoding_kronecker _ v

/-- The first coordinate is fixed after swapping the two tensor factors. -/
theorem fixedLeftFactor_penalty {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (P : Matrix (α × β) (α × β) ℂ) (hP : P.IsHermitian) (v : α → ℂ) (hv : vecNormSq v = 1)
    (hRange : ∀ ψ : α × β → ℂ, ∃ f : β → ℂ,
      ∀ x, (P.mulVec ψ) x = f x.2 * v x.1) :
    ∃ B : Matrix β β ℂ, B.IsHermitian ∧ P = Matrix.vecMulVec v (star v) ⊗ₖ B := by
  let e := Equiv.prodComm α β
  let Q := Matrix.reindex e e P
  have hQ : Q.IsHermitian := by
    change (Matrix.reindex e e P)ᴴ = Matrix.reindex e e P
    rw [Matrix.conjTranspose_reindex, hP.eq]
  have hQRange (ψ : β × α → ℂ) : ∃ f : β → ℂ, Q.mulVec ψ = (rightFactorEncoding v).mulVec f := by
    obtain ⟨f, hf⟩ := hRange (ψ ∘ e)
    refine ⟨f, ?_⟩
    funext x
    have h := hf (e.symm x)
    have hEntry : (Q.mulVec ψ) x = (P.mulVec (ψ ∘ e)) (e.symm x) := by
      simp only [Q, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply]
      exact Fintype.sum_equiv e.symm _ _ (fun y => by simp)
    rw [hEntry, h]
    simp only [e, Equiv.prodComm_symm, Equiv.prodComm_apply, Matrix.mulVec, dotProduct,
      rightFactorEncoding, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact mul_comm _ _
  let B := matrixPullback (rightFactorEncoding (α := β) v) Q
  have hB : B.IsHermitian := by
    change ((rightFactorEncoding (α := β) v)ᴴ * Q * rightFactorEncoding (α := β) v).IsHermitian
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hQ.eq, Matrix.mul_assoc]
  refine ⟨B, hB, ?_⟩
  have h := fixedRightFactor_penalty Q hQ v hv hQRange
  ext ⟨i, j⟩ ⟨k, l⟩ : 1
  have hEntry := congrArg (fun A : Matrix (β × α) (β × α) ℂ => A (j, i) (l, k)) h
  change P (i, j) (k, l) = B j l * (Matrix.vecMulVec v (star v)) i k at hEntry
  rw [hEntry, Matrix.kroneckerMap_apply, mul_comm]

end

end QMA1D
