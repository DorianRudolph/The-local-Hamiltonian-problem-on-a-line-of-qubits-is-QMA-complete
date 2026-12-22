import QMA1D.SiteIsometry
import QMA1D.CentralGap

/-! A gap estimate for the one-port and two-port comparison Hamiltonians. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder

noncomputable section

variable {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
private theorem siteVecNormSq_add_lower (u v : κ → ℂ) :
    (3 / 4 : ℝ) * vecNormSq u - 3 * vecNormSq v ≤ vecNormSq (u + v) := by
  simpa only [vecNormSq_sum_normSq, Pi.add_apply, Finset.sum_sub_distrib, ← Finset.mul_sum] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => normSq_add_lower (u i) (v i))

theorem siteMulVec_normSq_le (A : Matrix κ κ ℂ) (v : κ → ℂ) :
    vecNormSq (A.mulVec v) ≤ opNorm A ^ 2 * vecNormSq v := by
  have h := opNorm_mulVec_le A v
  have hs := (sq_le_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans h)).mpr h
  rwa [Real.sq_sqrt (vecNormSq_nonneg _), mul_pow, Real.sq_sqrt (vecNormSq_nonneg _)] at hs

omit [DecidableEq κ] in
private theorem siteNormSq_prod {ι : Type*} [Fintype ι] (ψ : ι × κ → ℂ) :
    vecNormSq ψ = ∑ r, vecNormSq (fun i => ψ (r, i)) := by
  simp only [vecNormSq_sum_normSq, Fintype.sum_prod_type]

theorem siteNormSq_slice_le {ι ρ : Type*} [Fintype ι] [Fintype ρ]
    (ψ : ι × ρ → ℂ) (i : ι) : vecNormSq (fun p => ψ (i, p)) ≤ vecNormSq ψ := by
  rw [siteNormSq_prod ψ]
  exact Finset.single_le_sum (fun j _ => vecNormSq_nonneg (fun p => ψ (j, p))) (Finset.mem_univ i)

private theorem siteRowsOne_energy_lower (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    {g : ℝ} (hf : ∀ r < m, g ≤ Complex.normSq (f r)) (ψ : Fin (m + 1) × κ → ℂ) :
    (3 * g / 4) * (vecNormSq ψ - vecNormSq (fun i => ψ (0, i))) -
      (3 * Complex.normSq t * opNorm A ^ 2) * vecNormSq ψ ≤
      vecNormSq ((siteRowsOne f t A).mulVec ψ) := by
  let cost := 3 * Complex.normSq t * opNorm A ^ 2
  have hcost : 0 ≤ cost := mul_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) (sq_nonneg _)
  have hrow (r : Fin m) :
      (3 * g / 4) * vecNormSq (fun i => ψ (r.succ, i)) -
        cost * vecNormSq (fun i => ψ (r.castSucc, i)) ≤
          vecNormSq (fun i => (siteRowsOne f t A).mulVec ψ (r, i)) := by
    let u : κ → ℂ := fun i => ψ (r.succ, i)
    let v : κ → ℂ := fun i => ψ (r.castSucc, i)
    have heq : (fun i => (siteRowsOne f t A).mulVec ψ (r, i)) = f r • u + t • A.mulVec v := by
      funext i
      exact siteRowsOne_mulVec f t A ψ r i
    rw [heq]
    have h := siteVecNormSq_add_lower (f r • u) (t • A.mulVec v)
    simp only [vecNormSq_smul, Complex.sq_norm] at h
    have hu := mul_le_mul_of_nonneg_right (hf r r.isLt) (vecNormSq_nonneg u)
    have hv := mul_le_mul_of_nonneg_left (siteMulVec_normSq_le A v) (Complex.normSq_nonneg t)
    dsimp only [cost, u, v] at h hu hv ⊢
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun r _ => hrow r
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← siteNormSq_prod] at hsum
  have hsucc : vecNormSq ψ = vecNormSq (fun i => ψ (0, i)) +
      ∑ r : Fin m, vecNormSq (fun i => ψ (r.succ, i)) := by
    rw [siteNormSq_prod, Fin.sum_univ_succ]
  have hcast : ∑ r : Fin m, vecNormSq (fun i => ψ (r.castSucc, i)) ≤ vecNormSq ψ := by
    rw [siteNormSq_prod, Fin.sum_univ_castSucc (fun r : Fin (m + 1) => vecNormSq (fun i => ψ (r, i)))]
    exact le_add_of_nonneg_right (vecNormSq_nonneg _)
  have hle := mul_le_mul_of_nonneg_left hcast hcost
  have heq : (∑ r : Fin m, vecNormSq (fun i => ψ (r.succ, i))) =
      vecNormSq ψ - vecNormSq (fun i => ψ (0, i)) := by linarith
  rw [heq] at hsum
  exact (sub_le_sub_left hle _).trans hsum

theorem siteGram_rayleigh {α β : Type*} [Fintype α] [Fintype β]
    (R : Matrix α β ℂ) (ψ : β → ℂ) : rayleigh (Rᴴ * R) ψ = vecNormSq (R.mulVec ψ) := by
  unfold rayleigh vecNormSq
  rw [← Matrix.mulVec_mulVec, innerVec_conjTranspose_mulVec, conjTranspose_conjTranspose]

private theorem siteRowsOne_vacuum_bound (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    {g : ℝ} (hf : ∀ r < m, g ≤ Complex.normSq (f r))
    (ht : Complex.normSq t * opNorm A ^ 2 ≤ g / 24)
    (ψ : Fin (m + 1) × κ → ℂ) (hψ : ∀ i, ψ (0, i) = 0) :
    (g / 2) * vecNormSq ψ ≤ vecNormSq ((siteRowsOne f t A).mulVec ψ) := by
  have h := siteRowsOne_energy_lower f t A hf ψ
  simp only [vecNormSq_sum_normSq, hψ, map_zero, Finset.sum_const_zero, sub_zero] at h
  simp only [← vecNormSq_sum_normSq] at h
  have hcost := mul_le_mul_of_nonneg_right ht (vecNormSq_nonneg ψ)
  have hg : 0 ≤ g / 24 * vecNormSq ψ :=
    mul_nonneg ((mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)).trans ht) (vecNormSq_nonneg ψ)
  linarith

set_option maxHeartbeats 600000 in
private theorem siteRowsTwo_vacuum_bound (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    {g : ℝ} (hf : ∀ r < m, g ≤ Complex.normSq (f r))
    (ht : Complex.normSq t * opNorm A ^ 2 ≤ g / 24)
    (ψ : Fin (m + 1) × (Fin (m + 1) × κ) → ℂ) (hψ : ∀ i, ψ (0, 0, i) = 0) :
    (g / 2) * vecNormSq ψ ≤ vecNormSq ((siteRowsTwo f t A).mulVec ψ) := by
  let cost := 3 * Complex.normSq t * opNorm A ^ 2
  let col (s : Fin (m + 1)) : Fin (m + 1) × κ → ℂ := fun (r, i) => ψ (r, s, i)
  let row : Fin (m + 1) × κ → ℂ := fun (s, i) => ψ (0, s, i)
  have hcolsum : (∑ s, vecNormSq (col s)) = vecNormSq ψ := by
    simp only [vecNormSq_sum_normSq, Fintype.sum_prod_type, col]
    exact Finset.sum_comm
  have hcol0 : (∑ s, vecNormSq (fun i => col s (0, i))) = vecNormSq row := (siteNormSq_prod row).symm
  have hcol (s : Fin (m + 1)) :
      (3 * g / 4) * (vecNormSq (col s) - vecNormSq (fun i => col s (0, i))) -
        cost * vecNormSq (col s) ≤
      vecNormSq (fun p : Fin m × κ => (siteRowsTwoLeft f t A).mulVec ψ (s, p)) := by
    have heq : (siteRowsOne f t A).mulVec (col s) =
        (fun p : Fin m × κ => (siteRowsTwoLeft f t A).mulVec ψ (s, p)) := by
      funext ⟨r, i⟩
      rw [siteRowsOne_mulVec, siteRowsTwoLeft_mulVec]
    rw [← heq]
    exact siteRowsOne_energy_lower f t A hf (col s)
  have hleft := Finset.sum_le_sum (s := Finset.univ) fun s _ => hcol s
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hcolsum, hcol0,
    ← Finset.mul_sum, hcolsum, ← siteNormSq_prod] at hleft
  have hroweq : (siteRowsOne f t A).mulVec row =
      (fun p : Fin m × κ => (siteRowsTwoRight f t A).mulVec ψ (0, p)) := by
    funext ⟨s, i⟩
    rw [siteRowsOne_mulVec, siteRowsTwoRight_mulVec]
  have hright := siteRowsOne_energy_lower f t A hf row
  have hvac : vecNormSq (fun i => row (0, i)) = 0 := by
    simp [row, hψ, vecNormSq_sum_normSq]
  rw [hvac, sub_zero, hroweq] at hright
  have hrle : vecNormSq (fun p : Fin m × κ => (siteRowsTwoRight f t A).mulVec ψ (0, p)) ≤
      vecNormSq ((siteRowsTwoRight f t A).mulVec ψ) :=
    siteNormSq_slice_le ((siteRowsTwoRight f t A).mulVec ψ) 0
  have hrowle : vecNormSq row ≤ vecNormSq ψ := siteNormSq_slice_le ψ 0
  have hcost : 0 ≤ cost := mul_nonneg (mul_nonneg (by norm_num) (Complex.normSq_nonneg _)) (sq_nonneg _)
  have hcost₁ := mul_le_mul_of_nonneg_left hrowle hcost
  have hcost₂ := mul_le_mul_of_nonneg_right ht (vecNormSq_nonneg ψ)
  have hsum := add_le_add hleft (hright.trans hrle)
  simp only [siteRowsTwo, Matrix.fromRows_mulVec, vecNormSq_sum_normSq, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr]
  simp only [← vecNormSq_sum_normSq]
  dsimp only [cost] at hsum hcost₁
  linarith only [hsum, hcost₁, hcost₂]

omit [DecidableEq κ] in
private theorem siteGap_of_vacuum_bound {α ι : Type*} [Fintype α] [Fintype ι]
    (R : Matrix α ι ℂ) (T : Matrix ι κ ℂ) (vacuum : κ → ι) {c : ℝ} (hc : 0 ≤ c)
    (hvacuum : ∀ v i, T.mulVec v (vacuum i) = v i)
    (hzero : ∀ v, R.mulVec (T.mulVec v) = 0)
    (hcoercive : ∀ ψ, (∀ i, ψ (vacuum i) = 0) → c * vecNormSq ψ ≤ vecNormSq (R.mulVec ψ))
    (ψ : ι → ℂ) (horth : ∀ v, innerVec (T.mulVec v) ψ = 0) :
    c * vecNormSq ψ ≤ rayleigh (Rᴴ * R) ψ := by
  let v : κ → ℂ := fun i => -ψ (vacuum i)
  let w := ψ + T.mulVec v
  have hw (i : κ) : w (vacuum i) = 0 := by
    simp [w, hvacuum, v]
  have hrows : R.mulVec w = R.mulVec ψ := by
    rw [show w = ψ + T.mulVec v from rfl, Matrix.mulVec_add, hzero, add_zero]
  have hleft := horth v
  have hright : innerVec ψ (T.mulVec v) = 0 := by rw [← innerVec_conj_eq, hleft, star_zero]
  have hnorm : vecNormSq ψ ≤ vecNormSq w := by
    unfold w vecNormSq
    rw [innerVec_add_left, innerVec_add_right, innerVec_add_right, hleft, hright]
    simpa [vecNormSq] using vecNormSq_nonneg (T.mulVec v)
  rw [siteGram_rayleigh, ← hrows]
  exact (mul_le_mul_of_nonneg_left hnorm hc).trans (hcoercive w hw)

private theorem siteOrthogonal_to_transfer {ι : Type*} [Fintype ι] (T : Matrix ι κ ℂ)
    (hT : Function.Injective T.mulVec) (ψ : ι → ℂ)
    (hψ : (siteNormalizedTransfer T)ᴴ.mulVec ψ = 0) (v : κ → ℂ) :
    innerVec (T.mulVec v) ψ = 0 := by
  have hmem : T.mulVec v ∈ LinearMap.range T.mulVecLin := ⟨v, rfl⟩
  rw [← siteNormalizedTransfer_range T hT] at hmem
  obtain ⟨w, hw⟩ := hmem
  rw [Matrix.mulVecLin_apply] at hw
  rw [← hw, innerVec_mulVec_conjTranspose, hψ]
  simp [innerVec]

/-- Positive gap on the orthogonal complement of the normalized one-port code. -/
theorem siteComparisonOne_gap (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    {g : ℝ} (hg : 0 < g) (hf : ∀ r < m, g ≤ Complex.normSq (f r))
    (ht : Complex.normSq t * opNorm A ^ 2 ≤ g / 24) (ψ : Fin (m + 1) × κ → ℂ)
    (hψ : (siteNormalizedTransfer (siteTransferOne f t A))ᴴ.mulVec ψ = 0) :
    (g / 2) * vecNormSq ψ ≤ rayleigh (siteComparisonOne f t A) ψ := by
  have hf₀ (r : ℕ) (hr : r < m) : f r ≠ 0 := by
    intro hz
    exact hg.not_ge (by simpa [hz] using hf r hr)
  let T := siteTransferOne (m := m) f t A
  let R := siteRowsOne (m := m) f t A
  have hzero (v : κ → ℂ) : R.mulVec (T.mulVec v) = 0 := by
    apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero R _).mp
    have hmem : T.mulVec v ∈ LinearMap.range T.mulVecLin := ⟨v, rfl⟩
    rw [← siteComparisonOne_kernel_eq_range f t A hf₀] at hmem
    exact hmem
  exact siteGap_of_vacuum_bound R T (fun i => (0, i)) (by positivity)
    (fun v i => by simp [T]) hzero (siteRowsOne_vacuum_bound f t A hf ht) ψ
    (siteOrthogonal_to_transfer T (siteTransferOne_injective f t A) ψ hψ)

/-- The same gap and drive threshold work on the orthogonal complement of the two-port code. -/
theorem siteComparisonTwo_gap (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    {g : ℝ} (hg : 0 < g) (hf : ∀ r < m, g ≤ Complex.normSq (f r))
    (ht : Complex.normSq t * opNorm A ^ 2 ≤ g / 24) (ψ : Fin (m + 1) × (Fin (m + 1) × κ) → ℂ)
    (hψ : (siteNormalizedTransfer (siteTransferTwo f t A))ᴴ.mulVec ψ = 0) :
    (g / 2) * vecNormSq ψ ≤ rayleigh (siteComparisonTwo f t A) ψ := by
  have hf₀ (r : ℕ) (hr : r < m) : f r ≠ 0 := by
    intro hz
    exact hg.not_ge (by simpa [hz] using hf r hr)
  let T := siteTransferTwo (m := m) f t A
  let R := siteRowsTwo (m := m) f t A
  have hzero (v : κ → ℂ) : R.mulVec (T.mulVec v) = 0 := by
    apply (Matrix.conjTranspose_mul_self_mulVec_eq_zero R _).mp
    have hmem : T.mulVec v ∈ LinearMap.range T.mulVecLin := ⟨v, rfl⟩
    rw [← siteComparisonTwo_kernel_eq_range f t A hf₀] at hmem
    exact hmem
  exact siteGap_of_vacuum_bound R T (fun i => (0, 0, i)) (by positivity)
    (fun v i => by simp [T]) hzero (siteRowsTwo_vacuum_bound f t A hf ht) ψ
    (siteOrthogonal_to_transfer T (siteTransferTwo_injective f t A) ψ hψ)

end
end QMA1D
