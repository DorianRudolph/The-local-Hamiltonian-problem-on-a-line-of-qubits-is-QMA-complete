import QMA1D.ClockPathEnergyComponents

/-! A clock path with a broken endpoint has an inverse-square propagation energy bound. -/

namespace QMA1D.ClockPathGraph

open Matrix
open scoped Classical

set_option maxHeartbeats 1500000

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] (g : ClockPathGraph C)
variable {F : C → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

private theorem euclidean_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖^2=vecNormSq v := by
  simp only [EuclideanSpace.norm_sq_eq,WithLp.ofLp_toLp,vecNormSq_sum_normSq,Complex.sq_norm]

theorem pathMass_le_energy_of_pin
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ) (hU : ∀ e, (U e)ᴴ*U e=1)
    (initialFree finalFree : C → Prop)
    (v : (Σ i,F i) → ℂ) (s : g.PathStart)
    (hPinned : ¬initialFree s.val ∨ ¬finalFree (g.pathVertex s.val (g.pathEndIndex s.val))) :
    g.pathMass v s ≤ (2*(g.rankLimit+1 : ℝ)^2) *
      (g.pathDifferenceEnergy U v s + g.pathStubEnergy initialFree finalFree v s) := by
  let n := g.pathEndIndex s.val
  let c (t : ℕ) := g.pathVertex s.val t
  let f (t : ℕ) : ℝ := ‖(WithLp.toLp 2 (fun j : F (c t) => v ⟨c t,j⟩) : EuclideanSpace ℂ (F (c t)))‖
  let E := ∑ t ∈ Finset.range n, ‖f (t+1)-f t‖^2
  have hPoint (t : ℕ) : ‖f t‖^2=vecNormSq (fun j : F (c t) => v ⟨c t,j⟩) := by
    rw [Real.norm_of_nonneg (norm_nonneg _),euclidean_sq]
  have hMass : (∑ t ∈ Finset.range (n+1), ‖f t‖^2)=g.pathMass v s := by
    rw [← Fin.sum_univ_eq_sum_range,pathMass]
    exact Finset.sum_congr rfl fun t _ => hPoint t.val
  have hEnergy : E≤g.pathDifferenceEnergy U v s := by
    unfold E
    rw [← Fin.sum_univ_eq_sum_range,pathDifferenceEnergy]
    apply Finset.sum_le_sum
    intro t _
    let e := g.componentEdge s t
    let x : EuclideanSpace ℂ (F e.target) := WithLp.toLp 2 (fun j => v ⟨e.target,j⟩)
    let y : EuclideanSpace ℂ (F e.target) := WithLp.toLp 2 ((U e).mulVec (fun i => v ⟨e.source,i⟩))
    have hX : ‖x‖=f (t.val+1) := rfl
    have hY : ‖y‖=f t.val := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      change ‖WithLp.toLp 2 ((U e).mulVec (fun i => v ⟨e.source,i⟩))‖^2=
        ‖WithLp.toLp 2 (fun i : F e.source => v ⟨e.source,i⟩)‖^2
      rw [euclidean_sq,euclidean_sq,vecNormSq_in_basis _ (hU e)]
    have h := abs_norm_sub_norm_le x y
    rw [hX,hY,← Real.norm_eq_abs] at h
    refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq ?_
    change ‖WithLp.toLp 2 ((fun j => v ⟨e.target,j⟩) -
      (U e).mulVec (fun i => v ⟨e.source,i⟩))‖^2=_
    exact euclidean_sq _
  have hStub : ‖f 0‖^2 ≤ g.pathStubEnergy initialFree finalFree v s ∨
      ‖f n‖^2 ≤ g.pathStubEnergy initialFree finalFree v s := by
    rcases hPinned with h|h
    · left
      simp only [hPoint,c,g.pathVertex_zero,pathStubEnergy,if_neg h]
      exact le_add_of_nonneg_right (by split <;> simp [vecNormSq_nonneg])
    · right
      simp only [hPoint,c,n,pathStubEnergy,if_neg h]
      exact le_add_of_nonneg_left (by split <;> simp [vecNormSq_nonneg])
  let D := g.pathDifferenceEnergy U v s
  let S := g.pathStubEnergy initialFree finalFree v s
  have hE : 0≤E := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS : 0≤S := by
    dsimp only [S,pathStubEnergy]
    exact add_nonneg (by split <;> simp [vecNormSq_nonneg]) (by split <;> simp [vecNormSq_nonneg])
  have hn : (n : ℝ) ≤ g.rankLimit := by exact_mod_cast g.pathEndIndex_le s.val
  have hScale : (n+1 : ℝ)^2 ≤ (g.rankLimit+1 : ℝ)^2 :=
    pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg n) zero_le_one) (show (n:ℝ)+1≤(g.rankLimit:ℝ)+1 by linarith) 2
  have hCmp : (n+1 : ℝ)^2 ≤ 2*(g.rankLimit+1 : ℝ)^2 :=
    hScale.trans (by nlinarith [sq_nonneg (g.rankLimit+1 : ℝ)])
  have hSD : 0≤S+D := add_nonneg hS (hE.trans hEnergy)
  rcases hStub with hFirst|hLast
  · have h := pinnedClockPath_squaredNorm_le f n
    rw [hMass] at h
    calc
      _ ≤ (n+1 : ℝ)^2*(‖f 0‖^2+E) := h
      _ ≤ (n+1 : ℝ)^2*(S+D) :=
        mul_le_mul_of_nonneg_left (add_le_add hFirst hEnergy) (sq_nonneg _)
      _ ≤ (2*(g.rankLimit+1 : ℝ)^2)*(S+D) := mul_le_mul_of_nonneg_right hCmp hSD
      _ = _ := by rw [add_comm S D]
  · have h := pinnedClockPath_atLast_squaredNorm_le f n
    rw [hMass] at h
    calc
      _ ≤ 2*(n+1 : ℝ)^2*(‖f n‖^2+E) := h
      _ ≤ 2*(n+1 : ℝ)^2*(S+D) :=
        mul_le_mul_of_nonneg_left (add_le_add hLast hEnergy) (mul_nonneg (by norm_num) (sq_nonneg _))
      _ ≤ (2*(g.rankLimit+1 : ℝ)^2)*(S+D) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScale (by norm_num)) hSD
      _ = _ := by rw [add_comm S D]

end
end QMA1D.ClockPathGraph
