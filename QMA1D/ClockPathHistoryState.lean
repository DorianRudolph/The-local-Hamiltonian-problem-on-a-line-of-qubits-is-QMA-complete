import QMA1D.ClockDataMask

/-! A history state is supported on just one path, with zero propagation energy there. -/

namespace QMA1D.ClockPathGraph

open Matrix
open scoped Classical

set_option maxHeartbeats 1500000

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] (g : ClockPathGraph C)
variable {F : C → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

abbrev PathDataCoordinates :=
  Σ s : g.PathStart, Σ t : Fin (g.pathEndIndex s.val+1), F (g.pathVertex s.val t.val)

def pathDataEquiv : g.PathDataCoordinates (F := F) ≃ (Σ c, F c) :=
  (Equiv.sigmaAssoc (fun (s : g.PathStart) (t : Fin (g.pathEndIndex s.val+1)) =>
    F (g.pathVertex s.val t.val))).symm.trans
      (Equiv.sigmaCongr g.componentEquiv (fun _ => Equiv.refl _))

@[simp] theorem pathDataEquiv_mk (s : g.PathStart) (t : Fin (g.pathEndIndex s.val+1))
    (x : F (g.pathVertex s.val t.val)) :
    g.pathDataEquiv ⟨s,t,x⟩=⟨g.pathVertex s.val t.val,x⟩ := rfl

def pathHistoryBlock (s : g.PathStart)
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1 ∧ U e*(U e)ᴴ=1)
    (w : EuclideanSpace ℂ (F s.val)) (p : g.PathDataCoordinates (F := F)) : ℂ :=
  if h : p.1=s then
    (g.pathPrefixUnitary p.1 U hU p.2.1.val (Nat.le_of_lt_succ p.2.1.isLt) (h.symm ▸ w)) p.2.2
  else 0

def pathHistoryState (s : g.PathStart)
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1 ∧ U e*(U e)ᴴ=1)
    (w : EuclideanSpace ℂ (F s.val)) (x : Σ c,F c) : ℂ :=
  g.pathHistoryBlock s U hU w (g.pathDataEquiv.symm x)

theorem pathHistoryState_inside (s : g.PathStart)
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1 ∧ U e*(U e)ᴴ=1)
    (w : EuclideanSpace ℂ (F s.val)) (t : ℕ) (ht : t≤g.pathEndIndex s.val)
    (x : F (g.pathVertex s.val t)) :
    g.pathHistoryState s U hU w ⟨g.pathVertex s.val t,x⟩=(g.pathPrefixUnitary s U hU t ht w) x := by
  let p : g.PathDataCoordinates (F := F) := ⟨s,⟨t,Nat.lt_succ_of_le ht⟩,x⟩
  have hp : g.pathDataEquiv p=⟨g.pathVertex s.val t,x⟩ := rfl
  change g.pathHistoryBlock s U hU w (g.pathDataEquiv.symm ⟨g.pathVertex s.val t,x⟩)=_
  rw [← hp,Equiv.symm_apply_apply]
  unfold pathHistoryBlock
  have h : p.1=s := rfl
  rw [dite_eq_left h]

theorem pathHistoryState_outside (s u : g.PathStart) (hs : u≠s)
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1 ∧ U e*(U e)ᴴ=1)
    (w : EuclideanSpace ℂ (F s.val)) (t : ℕ) (ht : t≤g.pathEndIndex u.val)
    (x : F (g.pathVertex u.val t)) :
    g.pathHistoryState s U hU w ⟨g.pathVertex u.val t,x⟩=0 := by
  let p : g.PathDataCoordinates (F := F) := ⟨u,⟨t,Nat.lt_succ_of_le ht⟩,x⟩
  have hp : g.pathDataEquiv p=⟨g.pathVertex u.val t,x⟩ := rfl
  change g.pathHistoryBlock s U hU w (g.pathDataEquiv.symm ⟨g.pathVertex u.val t,x⟩)=_
  rw [← hp,Equiv.symm_apply_apply]
  unfold pathHistoryBlock
  have h : p.1≠s := hs
  rw [dite_eq_right h]

private theorem vecNormSq_zero {ι : Type*} [Fintype ι] : vecNormSq (0 : ι → ℂ)=0 := by
  simp [vecNormSq_sum_normSq]

private theorem vecNormSq_euclidean {ι : Type*} [Fintype ι] (x : EuclideanSpace ℂ ι) :
    vecNormSq (WithLp.ofLp x)=‖x‖^2 := by
  simp only [vecNormSq_sum_normSq,EuclideanSpace.norm_sq_eq,Complex.sq_norm]

theorem pathHistoryState_mass (s : g.PathStart)
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1 ∧ U e*(U e)ᴴ=1) (w : EuclideanSpace ℂ (F s.val)) :
    vecNormSq (g.pathHistoryState s U hU w)=(g.pathEndIndex s.val+1 : ℝ)*‖w‖^2 := by
  let v := g.pathHistoryState s U hU w
  rw [← g.sum_pathMass,Finset.sum_eq_single s]
  · change (∑ t : Fin (g.pathEndIndex s.val+1),
        vecNormSq (fun j => v ⟨g.pathVertex s.val t.val,j⟩)) = _
    have h (t : Fin (g.pathEndIndex s.val+1)) :
        (fun j => v ⟨g.pathVertex s.val t.val,j⟩)=
          WithLp.ofLp (g.pathPrefixUnitary s U hU t.val (Nat.le_of_lt_succ t.isLt) w) := by
      funext j
      exact g.pathHistoryState_inside s U hU w t.val (Nat.le_of_lt_succ t.isLt) j
    simp only [h,vecNormSq_euclidean,LinearIsometryEquiv.norm_map,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  · intro t _ ht
    unfold pathMass
    exact Finset.sum_eq_zero fun i _ => by
      have h : (fun j => v ⟨g.pathVertex t.val i.val,j⟩)=0 := by
        funext j
        exact g.pathHistoryState_outside s t ht U hU w i.val (Nat.le_of_lt_succ i.isLt) j
      rw [h,vecNormSq_zero]
  · simp

theorem pathHistoryState_propagation (s : g.PathStart)
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1 ∧ U e*(U e)ᴴ=1)
    (initialFree finalFree : C → Prop)
    (hInitial : ∀ a, initialFree a → g.prev a=none) (hFinal : ∀ a, finalFree a → g.next a=none)
    (hS : initialFree s.val) (hE : finalFree (g.pathVertex s.val (g.pathEndIndex s.val)))
    (w : EuclideanSpace ℂ (F s.val)) :
    rayleigh (g.pathPropagation U initialFree finalFree) (g.pathHistoryState s U hU w)=0 := by
  let v := g.pathHistoryState s U hU w
  rw [g.pathPropagation_rayleigh_components U (fun e => (hU e).1) initialFree finalFree hInitial hFinal]
  apply Finset.sum_eq_zero
  intro u _
  by_cases hu : u=s
  · subst u
    rw [pathStubEnergy,ite_eq_left hS]
    dsimp only
    simp only [ite_eq_left hE,add_zero,pathDifferenceEnergy]
    apply Finset.sum_eq_zero
    intro t _
    let e := g.componentEdge s t
    let x := g.pathPrefixUnitary s U hU t.val t.isLt.le w
    let y := g.pathPrefixUnitary s U hU (t.val+1) t.isLt w
    have hX : (fun j : F e.source => v ⟨e.source,j⟩)=WithLp.ofLp x := by
      funext j
      exact g.pathHistoryState_inside s U hU w t.val t.isLt.le j
    have hY : (fun j : F e.target => v ⟨e.target,j⟩)=WithLp.ofLp y := by
      funext j
      exact g.pathHistoryState_inside s U hU w (t.val+1) t.isLt j
    have hStep : WithLp.ofLp y=(U e).mulVec (WithLp.ofLp x) := rfl
    change vecNormSq ((fun j : F e.target => v ⟨e.target,j⟩) -
      (U e).mulVec (fun j : F e.source => v ⟨e.source,j⟩))=0
    rw [hX,hY,hStep,sub_self,vecNormSq_zero]
  · have hZero (t : ℕ) (ht : t≤g.pathEndIndex u.val) :
        (fun j => v ⟨g.pathVertex u.val t,j⟩)=0 := by
      funext j
      exact g.pathHistoryState_outside s u hu U hU w t ht j
    have hDiff : g.pathDifferenceEnergy U v u=0 := by
      unfold pathDifferenceEnergy
      apply Finset.sum_eq_zero
      intro t _
      let e := g.componentEdge u t
      have hX : (fun j : F e.source => v ⟨e.source,j⟩)=0 := hZero t.val t.isLt.le
      have hY : (fun j : F e.target => v ⟨e.target,j⟩)=0 := hZero (t.val+1) t.isLt
      change vecNormSq ((fun j : F e.target => v ⟨e.target,j⟩) -
        (U e).mulVec (fun j : F e.source => v ⟨e.source,j⟩))=0
      rw [hX,hY,Matrix.mulVec_zero,sub_zero,vecNormSq_zero]
    have hStub : g.pathStubEnergy initialFree finalFree v u=0 := by
      have hX := hZero 0 (Nat.zero_le _)
      have hY := hZero (g.pathEndIndex u.val) le_rfl
      simp only [g.pathVertex_zero] at hX
      rw [pathStubEnergy,hX]
      dsimp only
      rw [hY,vecNormSq_zero]
      by_cases h : initialFree u.val <;> simp [h] <;> exact vecNormSq_zero
    rw [hDiff,hStub,add_zero]

theorem pathHistoryState_weighted (s : g.PathStart)
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1 ∧ U e*(U e)ᴴ=1) (w : EuclideanSpace ℂ (F s.val))
    (weight : (Σ c,F c) → ℝ) :
    (∑ x, weight x * Complex.normSq (g.pathHistoryState s U hU w x)) =
      ∑ t : Fin (g.pathEndIndex s.val+1),
        ∑ x : F (g.pathVertex s.val t.val), weight ⟨g.pathVertex s.val t.val,x⟩ *
          Complex.normSq ((g.pathPrefixUnitary s U hU t.val (Nat.le_of_lt_succ t.isLt) w) x) := by
  let v := g.pathHistoryState s U hU w
  let E (p : g.PathDataCoordinates (F := F)) := weight (g.pathDataEquiv p) * Complex.normSq (v (g.pathDataEquiv p))
  change (∑ x, weight x * Complex.normSq (v x))=_
  rw [← Fintype.sum_equiv g.pathDataEquiv E _ (fun _ => rfl)]
  simp only [Fintype.sum_sigma]
  rw [Finset.sum_eq_single s]
  · apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro x _
    unfold E v
    rw [pathDataEquiv_mk,pathHistoryState_inside g s U hU w t.val (Nat.le_of_lt_succ t.isLt) x]
  · intro u _ hu
    apply Finset.sum_eq_zero
    intro t _
    apply Finset.sum_eq_zero
    intro x _
    unfold E v
    rw [pathDataEquiv_mk,pathHistoryState_outside g s u hu U hU w t.val (Nat.le_of_lt_succ t.isLt) x]
    simp
  · simp


end
end QMA1D.ClockPathGraph
