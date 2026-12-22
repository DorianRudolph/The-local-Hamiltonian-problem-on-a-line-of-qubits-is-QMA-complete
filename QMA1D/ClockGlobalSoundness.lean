import QMA1D.ClockDataMask
import QMA1D.ClockPathPinnedEnergy
import QMA1D.HNNHomogeneousSoundness

/-! Sum the lower bounds for the computation path and every truncated clock path. -/

namespace QMA1D.ClockPathGraph

open Matrix
open scoped Classical

set_option maxHeartbeats 1500000

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] (g : ClockPathGraph C)
variable {F : C → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

theorem pathStubEnergy_nonneg (initialFree finalFree : C → Prop)
    (v : (Σ i,F i) → ℂ) (s : g.PathStart) : 0≤g.pathStubEnergy initialFree finalFree v s := by
  dsimp only [pathStubEnergy]
  exact add_nonneg (by split <;> simp [vecNormSq_nonneg]) (by split <;> simp [vecNormSq_nonneg])

theorem globalPathEnergy_soundness
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1 ∧ U e*(U e)ᴴ=1)
    (initialFree finalFree : C → Prop)
    (hInitial : ∀ a, initialFree a → g.prev a=none) (hFinal : ∀ a, finalFree a → g.next a=none)
    (s : g.PathStart)
    (hIllegal : ∀ t : g.PathStart, t≠s → ¬initialFree t.val ∨ ¬finalFree (g.pathVertex t.val (g.pathEndIndex t.val)))
    (P Q : EuclideanSpace ℂ (F s.val) →L[ℂ] EuclideanSpace ℂ (F s.val))
    (hP : ∀ v, P (P v)=P v) (hQ : ‖Q‖≤1)
    (hReject : ∀ v, P v=v → (4/5 : ℝ)*‖v‖≤‖Q v‖)
    (v : (Σ i,F i) → ℂ) {J : ℝ} (hJ : 10000*(g.rankLimit+1 : ℝ)^2≤J) :
    let n := g.pathEndIndex s.val
    let f := g.pathTransportedVector s U hU v
    vecNormSq v/(2*(n+1 : ℝ)) ≤
      J*(rayleigh (g.pathPropagation U initialFree finalFree) v+‖f 0-P (f 0)‖^2) + ‖Q (f n)‖^2 := by
  let n := g.pathEndIndex s.val
  let f := g.pathTransportedVector s U hU v
  let E (t : g.PathStart) := g.pathDifferenceEnergy U v t+g.pathStubEnergy initialFree finalFree v t
  let E₀ : ℝ := J*‖f 0-P (f 0)‖^2+‖Q (f n)‖^2
  let N := (n+1 : ℝ)
  let M := (g.rankLimit+1 : ℝ)
  have hN : 1≤N := by unfold N; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hM : 1≤M := by unfold M; linarith [Nat.cast_nonneg (α := ℝ) g.rankLimit]
  have hn : N≤M := by
    unfold N M
    have h := g.pathEndIndex_le s.val
    exact_mod_cast Nat.add_le_add_right h 1
  have hJ' : (0:ℝ)≤J := (mul_nonneg (by norm_num) (sq_nonneg _)).trans hJ
  have hCompare : M≤M^2 := by nlinarith
  have hLocal (t : g.PathStart) :
      g.pathMass v t/(2*N)≤J*E t+(if t=s then E₀ else 0) := by
    by_cases h : t=s
    · subst t
      rw [ite_eq_left rfl]
      have h := g.pathMass_le_legalEnergy s U hU P Q hP hQ hReject v
        (show 10000*N≤J by linarith [hn.trans hCompare])
      have hS := g.pathStubEnergy_nonneg initialFree finalFree v s
      have h := h.trans (show J*(‖f 0-P (f 0)‖^2+g.pathDifferenceEnergy U v s)+‖Q (f n)‖^2≤J*E s+E₀ by
        dsimp only [E,E₀]
        nlinarith [mul_nonneg hJ' hS])
      exact h
    · rw [ite_eq_right h,add_zero]
      have hE := g.pathMass_le_energy_of_pin U (fun e => (hU e).1) initialFree finalFree v t (hIllegal t h)
      have hNonneg : 0≤E t := by
        refine add_nonneg ?_ (g.pathStubEnergy_nonneg initialFree finalFree v t)
        unfold pathDifferenceEnergy
        exact Finset.sum_nonneg fun _ _ => vecNormSq_nonneg _
      have hScale : 2*M^2≤(2*N)*J := by
        have hNJ : J≤N*J := le_mul_of_one_le_left hJ' hN
        nlinarith [sq_nonneg M]
      exact (div_le_iff₀ (by linarith)).mpr (hE.trans ((mul_le_mul_of_nonneg_right hScale hNonneg).trans_eq (by ring)))
  have hEnergy := g.pathPropagation_rayleigh_components U (fun e => (hU e).1) initialFree finalFree hInitial hFinal v
  dsimp only
  rw [hEnergy,← g.sum_pathMass,Finset.sum_div]
  calc
    _ ≤ ∑ t : g.PathStart, (J*E t+(if t=s then E₀ else 0)) := Finset.sum_le_sum fun t _ => hLocal t
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum]
      simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      dsimp only [E,E₀,f,n]
      ring

end
end QMA1D.ClockPathGraph
