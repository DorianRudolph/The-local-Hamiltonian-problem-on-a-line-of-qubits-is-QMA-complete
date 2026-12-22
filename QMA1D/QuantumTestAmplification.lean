import QMA1D.BernoulliAmplification
import QMA1D.SitePairPullback
import Mathlib.Analysis.Matrix.Spectrum

/-! Repeated binary quantum tests reduce to Bernoulli products in an eigenbasis. -/

namespace QMA1D

open Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Effect of an ordered string of measurement outcomes on separate witness registers. -/
def repeatedTestOutcome (E : Matrix ι ι ℂ) {m : ℕ} (x : Fin m → Bool) :
    Matrix (Fin m → ι) (Fin m → ι) ℂ :=
  siteTensor (fun i => if x i then E else 1-E)

/-- The effect of accepting when the number of successes reaches the specified threshold. -/
def repeatedTestAcceptance (E : Matrix ι ι ℂ) (m : ℕ) (threshold : ℝ) :
    Matrix (Fin m → ι) (Fin m → ι) ℂ := by
  classical
  exact ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => threshold ≤ binarySuccessCount x), repeatedTestOutcome E x

private theorem siteTensor_diagonal_eq {m : ℕ} (d : Fin m → ι → ℂ) :
    siteTensor (fun i => Matrix.diagonal (d i)) = Matrix.diagonal (fun x : Fin m → ι => ∏ i, d i (x i)) := by
  classical
  ext x y : 1
  by_cases h : x = y
  · subst y
    simp only [siteTensor_apply, Matrix.diagonal_apply_eq]
  · rw [siteTensor_apply, Matrix.diagonal_apply_ne _ h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra hn
      apply h
      funext i
      exact of_not_not fun h' => hn ⟨i, h'⟩
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

theorem repeatedTest_diagonalLocal (E : Matrix ι ι ℂ) (hE : E.IsHermitian) :
    let U : Matrix ι ι ℂ := hE.eigenvectorUnitary
    ∀ b : Bool, matrixPullback U (if b then E else 1-E) =
      Matrix.diagonal (fun i => (bernoulliOutcomeWeight (hE.eigenvalues i) b : ℂ)) := by
  intro U b
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hE.eigenvectorUnitary
  let D := Matrix.diagonal (fun i : ι => (hE.eigenvalues i : ℂ))
  have hDiag : matrixPullback U E = D := by
    change Uᴴ * E * U = D
    conv_lhs => rw [hE.spectral_theorem]
    change Uᴴ * (U * D * Uᴴ) * U = D
    calc
      _ = (Uᴴ * U) * D * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
  have hOne : matrixPullback U 1 = 1 := by
    change Uᴴ * (1 : Matrix ι ι ℂ) * U = 1
    rw [Matrix.mul_one, hU]
  cases b
  · change matrixPullback U (1-E) = Matrix.diagonal (fun i => ((1-hE.eigenvalues i : ℝ) : ℂ))
    rw [map_sub, hOne, hDiag, ← Matrix.diagonal_one]
    dsimp only [D]
    rw [Matrix.diagonal_sub]
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
  · exact hDiag

/-- The acceptance probability of every product eigenvector is the success-count tail of
independent Bernoulli outcomes, with the corresponding eigenvalue on each register. -/
theorem repeatedTestAcceptance_product_spectrum (E : Matrix ι ι ℂ) (hE : E.IsHermitian)
    (m : ℕ) (threshold : ℝ) :
    let U : Matrix ι ι ℂ := hE.eigenvectorUnitary
    let W := siteTensor (fun _ : Fin m => U)
    Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
    matrixPullback W (repeatedTestAcceptance E m threshold) = Matrix.diagonal (fun j : Fin m → ι =>
      ((∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => threshold ≤ binarySuccessCount x),
        bernoulliProductWeight (fun i => hE.eigenvalues (j i)) x : ℝ) : ℂ)) := by
  classical
  intro U W
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hE.eigenvectorUnitary
  have hW : Wᴴ * W = 1 := siteTensor_isometry _ fun _ => hU
  refine ⟨hW, mul_eq_one_comm.mp hW, ?_⟩
  have hD (x : Fin m → Bool) : matrixPullback W (repeatedTestOutcome E x) =
      Matrix.diagonal (fun j : Fin m → ι => (bernoulliProductWeight (fun i => hE.eigenvalues (j i)) x : ℂ)) := by
    change (siteTensor (fun _ : Fin m => U))ᴴ * siteTensor (fun i => if x i then E else 1-E) *
      siteTensor (fun _ : Fin m => U) = _
    rw [siteTensor_conjTranspose, siteTensor_mul, siteTensor_mul]
    change siteTensor (fun i => matrixPullback U (if x i then E else 1-E)) = _
    have hLocal (i : Fin m) : matrixPullback U (if x i then E else 1-E) =
        Matrix.diagonal (fun j => (bernoulliOutcomeWeight (hE.eigenvalues j) (x i) : ℂ)) :=
      repeatedTest_diagonalLocal E hE (x i)
    simp only [hLocal, siteTensor_diagonal_eq, bernoulliProductWeight, Complex.ofReal_prod]
  unfold repeatedTestAcceptance
  rw [map_sum]
  simp only [hD, Complex.ofReal_sum]
  ext j j' : 1
  simp only [Matrix.sum_apply]
  by_cases h : j = j'
  · subst j'
    simp only [Matrix.diagonal_apply_eq]
  · simp only [Matrix.diagonal_apply_ne _ h, Finset.sum_const_zero]

theorem rayleigh_diagonal_real (d : ι → ℝ) (v : ι → ℂ) :
    rayleigh (Matrix.diagonal (fun j => (d j : ℂ))) v = ∑ j, d j * Complex.normSq (v j) := by
  simp only [rayleigh, Matrix.mulVec_diagonal, innerVec, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show star (v j) * ((d j : ℂ) * v j) = (d j : ℂ) * (star (v j) * v j) by ring]
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem rayleigh_in_basis {α β : Type*} [Fintype α] [Fintype β]
    (W : Matrix α β ℂ) (A : Matrix α α ℂ) (v : β → ℂ) :
    rayleigh (matrixPullback W A) v = rayleigh A (W.mulVec v) := by
  change (innerVec v ((Wᴴ * A * W).mulVec v)).re = _
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, innerVec_conjTranspose_mulVec,
    Matrix.conjTranspose_conjTranspose]
  rfl

theorem vecNormSq_in_basis {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (W : Matrix α β ℂ) (hW : Wᴴ * W = 1) (v : β → ℂ) : vecNormSq (W.mulVec v) = vecNormSq v := by
  unfold vecNormSq
  rw [innerVec_mulVec_conjTranspose, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]

/-- Independent repetitions amplify an inverse-polynomial acceptance gap. Soundness is a
bound for every witness vector, including states entangled across the registers. -/
theorem repeatedTestAcceptance_amplifies (E : Matrix ι ι ℂ) (hE : E.IsHermitian)
    (hProb : ∀ i, hE.eigenvalues i ∈ Set.Icc (0 : ℝ) 1) {s c : ℝ} (hsc : s < c)
    {m : ℕ} (hm : 0 < m) (hN : 3 ≤ (m : ℝ)*(c-s)^2) :
    let M := repeatedTestAcceptance E m (repeatedTestThreshold m s c)
    ((∃ i, c ≤ hE.eigenvalues i) → ∃ ψ : (Fin m → ι) → ℂ, vecNormSq ψ = 1 ∧ (2/3 : ℝ) ≤ rayleigh M ψ) ∧
    ((∀ i, hE.eigenvalues i ≤ s) → ∀ ψ : (Fin m → ι) → ℂ, vecNormSq ψ = 1 → rayleigh M ψ ≤ (1/3 : ℝ)) := by
  classical
  intro M
  let U : Matrix ι ι ℂ := hE.eigenvectorUnitary
  let W := siteTensor (fun _ : Fin m => U)
  let a (j : Fin m → ι) := ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool =>
    repeatedTestThreshold m s c ≤ binarySuccessCount x), bernoulliProductWeight (fun i => hE.eigenvalues (j i)) x
  have hSpec := repeatedTestAcceptance_product_spectrum E hE m (repeatedTestThreshold m s c)
  change Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧ matrixPullback W M = Matrix.diagonal (fun j => (a j : ℂ)) at hSpec
  obtain ⟨hW, hWW, hDiag⟩ := hSpec
  constructor
  · rintro ⟨i, hi⟩
    let j : Fin m → ι := fun _ => i
    let v : (Fin m → ι) → ℂ := Pi.single j 1
    have hv : vecNormSq v = 1 := by
      rw [vecNormSq_sum_normSq, Finset.sum_eq_single j]
      · simp [v]
      · intro k _ hne; simp [v, hne]
      · simp
    refine ⟨W.mulVec v, (vecNormSq_in_basis W hW v).trans hv, ?_⟩
    rw [← rayleigh_in_basis W M v, hDiag, rayleigh_diagonal_real]
    rw [Finset.sum_eq_single j]
    · have hC := bernoulli_majority_completeness hm (fun k => hE.eigenvalues (j k))
        (fun _ => hProb i) hsc hN (fun _ => hi)
      simpa [v, a] using hC
    · intro k _ hne; simp [v, hne]
    · simp
  · intro hs ψ hψ
    let v := Wᴴ.mulVec ψ
    have hUndo : W.mulVec v = ψ := by change W.mulVec (Wᴴ.mulVec ψ) = ψ; rw [Matrix.mulVec_mulVec, hWW, Matrix.one_mulVec]
    have hv : vecNormSq v = 1 := (vecNormSq_in_basis W hW v).symm.trans (hUndo ▸ hψ)
    have hv' : (∑ j, Complex.normSq (v j)) = 1 := (vecNormSq_sum_normSq v).symm.trans hv
    rw [← hUndo, ← rayleigh_in_basis W M v, hDiag, rayleigh_diagonal_real]
    calc
      _ ≤ ∑ j, (1/3 : ℝ) * Complex.normSq (v j) := by
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
        exact bernoulli_majority_soundness hm (fun k => hE.eigenvalues (j k))
          (fun k => hProb (j k)) hsc hN (fun k => hs (j k))
      _ = _ := by rw [← Finset.mul_sum, hv', mul_one]

end

end QMA1D
