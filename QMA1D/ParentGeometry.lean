import QMA1D.Step0_Toolkit

/-! Variational identities for the parent Hamiltonians of AI-12. -/

namespace QMA1D

open Matrix

theorem vecNormSq_sum_normSq {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    vecNormSq ψ = ∑ x, Complex.normSq (ψ x) := by
  simp only [vecNormSq, innerVec, Complex.re_sum, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]

theorem vecNormSq_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ : ι → ℂ}
    (h : vecNormSq ψ = 0) : ψ = 0 := by
  have hsum : (∑ x, Complex.normSq (ψ x)) = 0 := (vecNormSq_sum_normSq ψ).symm.trans h
  funext x
  apply Complex.normSq_eq_zero.mp
  have hx : Complex.normSq (ψ x) ≤ ∑ y, Complex.normSq (ψ y) :=
    Finset.single_le_sum (fun y _ => Complex.normSq_nonneg (ψ y)) (Finset.mem_univ x)
  exact le_antisymm (hsum ▸ hx) (Complex.normSq_nonneg (ψ x))

theorem rayleigh_sub {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    rayleigh (A - B) ψ = rayleigh A ψ - rayleigh B ψ := by
  simp only [rayleigh, Matrix.sub_mulVec, innerVec, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib, Complex.sub_re]

theorem rayleigh_real_smul {ι : Type*} [Fintype ι] (c : ℝ) (A : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    rayleigh ((c : ℂ) • A) ψ = c * rayleigh A ψ := by
  unfold rayleigh
  rw [Matrix.smul_mulVec, innerVec_smul_right]
  simp [Complex.mul_re]

theorem rayleigh_finset_sum {ι κ : Type*} [Fintype ι] (s : Finset κ)
    (A : κ → Matrix ι ι ℂ) (ψ : ι → ℂ) :
    rayleigh (∑ k ∈ s, A k) ψ = ∑ k ∈ s, rayleigh (A k) ψ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rayleigh, innerVec]
  | @insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, ← ih]
    simp [rayleigh, Matrix.add_mulVec, innerVec_add_right]

theorem rayleigh_reindex {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι ≃ κ) (A : Matrix ι ι ℂ) (ψ : κ → ℂ) :
    rayleigh (Matrix.reindex e e A) ψ = rayleigh A (ψ ∘ e) := by
  unfold rayleigh
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv A ψ e.symm e.symm]
  unfold innerVec
  congr 1
  exact (e.sum_comp (fun j => star (ψ j) * ((A.mulVec (ψ ∘ e)) ∘ e.symm) j)).symm.trans
    (Finset.sum_congr rfl fun j _ => by simp)

/-- The coordinate action sends the amplitude at g x to x. -/
noncomputable def permutationMatrix {ι : Type*} [DecidableEq ι] (g : Equiv.Perm ι) :
    Matrix ι ι ℂ :=
  Matrix.of fun x y => if y = g x then 1 else 0

theorem permutationMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Equiv.Perm ι) (ψ : ι → ℂ) :
    (permutationMatrix g).mulVec ψ = ψ ∘ g := by
  funext x
  simp [permutationMatrix, Matrix.mulVec, dotProduct, ite_mul, Function.comp_apply]

/-- The energy of half the identity minus a permutation is a sum of squared differences. -/
theorem rayleigh_swap_penalty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : Equiv.Perm ι) (ψ : ι → ℂ) :
    rayleigh (((1 / 2 : ℝ) : ℂ) • (1 - permutationMatrix g)) ψ =
      (1 / 4) * ∑ x, Complex.normSq (ψ x - ψ (g x)) := by
  rw [rayleigh_real_smul, rayleigh_sub]
  simp only [rayleigh, Matrix.one_mulVec, permutationMatrix_mulVec, Function.comp_apply,
    innerVec, Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  rw [Equiv.sum_comp g (fun x => Complex.normSq (ψ x))]
  have hcross : (∑ i, (star (ψ i) * ψ (g i)).re) =
      ∑ i, (ψ i * star (ψ (g i))).re := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re]
  rw [show (∑ i, ((starRingEnd ℂ) (ψ i) * ψ (g i)).re) =
    ∑ i, (ψ i * (starRingEnd ℂ) (ψ (g i))).re from hcross]
  ring

private theorem adjoint_mul_perpProj {D d : ℕ} (W : Isometry D d) :
    W.matᴴ * W.perpProj = 0 := by
  rw [Isometry.perpProj, Isometry.proj, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, W.is_iso, Matrix.one_mul, sub_self]

theorem rayleigh_perpProj_eq {D d : ℕ} (W : Isometry D d) (ψ : Fin D → ℂ) :
    rayleigh W.perpProj ψ = vecNormSq (W.perpProj.mulVec ψ) := by
  have hP : W.proj.IsHermitian := by simp [Isometry.proj, Matrix.IsHermitian, conjTranspose_mul]
  have hQ : W.perpProj.IsHermitian := by
    simp [Isometry.perpProj, Matrix.IsHermitian, conjTranspose_sub, hP.eq]
  have hPQ : W.proj * W.perpProj = 0 := by
    rw [Isometry.proj, Matrix.mul_assoc, adjoint_mul_perpProj, Matrix.mul_zero]
  have hQQ : W.perpProj * W.perpProj = W.perpProj := by
    conv_lhs => arg 1; unfold Isometry.perpProj
    rw [Matrix.sub_mul, Matrix.one_mul, hPQ, sub_zero]
  unfold vecNormSq rayleigh
  rw [innerVec_mulVec_conjTranspose, hQ.eq, Matrix.mulVec_mulVec, hQQ]

/-- Orthogonal projection gives the smallest squared distance to the code space. -/
theorem rayleigh_perpProj_le {D d : ℕ} (W : Isometry D d) (ψ : Fin D → ℂ) (v : Fin d → ℂ) :
    rayleigh W.perpProj ψ ≤ vecNormSq (ψ - W.mat.mulVec v) := by
  let q := W.perpProj.mulVec ψ
  let w := W.mat.mulVec (W.matᴴ.mulVec ψ - v)
  have hdist : ψ - W.mat.mulVec v = q + w := by
    simp only [q, w, Isometry.perpProj, Isometry.proj, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_sub]
    abel
  have horth : innerVec w q = 0 := by
    dsimp only [q, w]
    rw [innerVec_mulVec_conjTranspose, Matrix.mulVec_mulVec, adjoint_mul_perpProj, Matrix.zero_mulVec]
    simp [innerVec]
  have horth' : innerVec q w = 0 := by rw [← innerVec_conj_eq w q, horth, star_zero]
  rw [hdist, rayleigh_perpProj_eq]
  change (innerVec q q).re ≤ (innerVec (q + w) (q + w)).re
  rw [innerVec_add_left, innerVec_add_right, innerVec_add_right, horth, horth', add_zero, zero_add,
    Complex.add_re]
  exact le_add_of_nonneg_right (vecNormSq_nonneg w)

/-- A quadratic bound on the orthogonal complement gives the corresponding
matrix inequality wherever the Hermitian operator annihilates the code. -/
theorem matLe_perpProj_of_orthogonal {D d : ℕ} (W : Isometry D d)
    (H : Matrix (Fin D) (Fin D) ℂ) (hH : H.IsHermitian) (hW : H * W.mat = 0)
    (g : ℝ) (hgap : ∀ ψ, W.matᴴ.mulVec ψ = 0 → g * vecNormSq ψ ≤ rayleigh H ψ) :
    matLe ((g : ℂ) • W.perpProj) H := by
  have hright : H * W.perpProj = H := by
    rw [Isometry.perpProj, Isometry.proj, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
      hW, Matrix.zero_mul, sub_zero]
  have hleft : W.perpProjᴴ * H = H := by
    simpa only [Matrix.conjTranspose_mul, hH.eq] using congrArg Matrix.conjTranspose hright
  intro ψ
  have horth : W.matᴴ.mulVec (W.perpProj.mulVec ψ) = 0 := by
    rw [Matrix.mulVec_mulVec, adjoint_mul_perpProj, Matrix.zero_mulVec]
  have henergy : rayleigh H (W.perpProj.mulVec ψ) = rayleigh H ψ := by
    unfold rayleigh
    rw [innerVec_mulVec_conjTranspose, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hleft, hright]
  rw [rayleigh_real_smul, rayleigh_perpProj_eq, ← henergy]
  exact hgap _ horth

/-- A positive gap above the code and annihilation of the code determine the full kernel. -/
theorem kernel_eq_range_of_gap {D d : ℕ} (W : Isometry D d) (H : Matrix (Fin D) (Fin D) ℂ)
    {g : ℝ} (hg : 0 < g) (hW : H * W.mat = 0)
    (hgap : matLe ((g : ℂ) • W.perpProj) H) (ψ : Fin D → ℂ) :
    H.mulVec ψ = 0 ↔ ∃ v, W.mat.mulVec v = ψ := by
  constructor
  · intro h
    have hh := hgap ψ
    rw [rayleigh_real_smul, rayleigh_perpProj_eq] at hh
    have hE : rayleigh H ψ = 0 := by simp [rayleigh, h, innerVec]
    rw [hE] at hh
    have hnorm : vecNormSq (W.perpProj.mulVec ψ) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hh hg) (vecNormSq_nonneg _)
    have hQ : W.perpProj.mulVec ψ = 0 := vecNormSq_eq_zero hnorm
    simp only [Isometry.perpProj, Isometry.proj, Matrix.sub_mulVec, Matrix.one_mulVec] at hQ
    exact ⟨W.matᴴ.mulVec ψ, by rw [Matrix.mulVec_mulVec]; exact (sub_eq_zero.mp hQ).symm⟩
  · rintro ⟨v, rfl⟩
    rw [Matrix.mulVec_mulVec, hW, Matrix.zero_mulVec]

/-- Telescoping the change along a finite list of local moves. -/
theorem move_list_bound {ι κ : Type*} (step : κ → ι → ι) (ψ : ι → ℂ) (b : ℝ)
    (hstep : ∀ k x, ‖ψ x - ψ (step k x)‖ ≤ b) (moves : List κ) (x : ι) :
    ‖ψ x - ψ (moves.foldl (fun y k => step k y) x)‖ ≤ (moves.length : ℝ) * b := by
  induction moves generalizing x with
  | nil => simp
  | cons k ks ih =>
    simp only [List.foldl_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have htriangle : ‖ψ x - ψ (ks.foldl (fun y k => step k y) (step k x))‖ ≤
        ‖ψ x - ψ (step k x)‖ + ‖ψ (step k x) - ψ (ks.foldl (fun y k => step k y) (step k x))‖ := by
      simpa only [dist_eq_norm] using dist_triangle (ψ x) (ψ (step k x))
        (ψ (ks.foldl (fun y k => step k y) (step k x)))
    exact htriangle.trans (by linarith [hstep k x, ih (step k x)])

end QMA1D
