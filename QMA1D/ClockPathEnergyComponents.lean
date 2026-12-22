import QMA1D.ClockPathEnergy
import QMA1D.HNNPinnedClockPath

/-! Resolve the energy of the clock graph into its individual paths. -/

namespace QMA1D.ClockPathGraph

open Matrix
open scoped Classical

set_option maxHeartbeats 1500000

noncomputable section

variable {C : Type*} [Fintype C] [DecidableEq C] (g : ClockPathGraph C)

def componentEdge (s : g.PathStart) (t : Fin (g.pathEndIndex s.val)) : g.Edge :=
  ⟨(g.pathVertex s.val t.val,g.pathVertex s.val (t.val+1)),g.pathVertex_next s.val t.val t.isLt⟩

theorem pathVertex_prev (s : g.PathStart) (t : ℕ) (ht : t<g.pathEndIndex s.val) :
    g.prev (g.pathVertex s.val (t+1))=some (g.pathVertex s.val t) :=
  (g.inverse _ _).mp (g.pathVertex_next s.val t ht)

def componentEdgeEquiv : (Σ s : g.PathStart, Fin (g.pathEndIndex s.val)) ≃ g.Edge :=
  Equiv.ofBijective (fun p => g.componentEdge p.1 p.2) (by
    let j (p : Σ s : g.PathStart, Fin (g.pathEndIndex s.val)) :
        Σ s : g.PathStart, Fin (g.pathEndIndex s.val+1) := ⟨p.1, p.2.castSucc⟩
    constructor
    · intro p q h
      have h' : j p=j q := g.componentEquiv.injective (congrArg Edge.source h)
      rcases p with ⟨s,t⟩
      rcases q with ⟨u,v⟩
      have hS : s=u := congrArg Sigma.fst h'
      subst u
      exact Sigma.ext rfl (heq_of_eq (Fin.castSucc_injective _ (eq_of_heq (Sigma.mk.inj_iff.mp h').2)))
    · intro e
      let p := g.componentEquiv.symm e.source
      have hP : g.pathVertex p.1.val p.2.val=e.source := g.componentEquiv.apply_symm_apply _
      have ht : p.2.val < g.pathEndIndex p.1.val := by
        by_contra! h
        have hEnd : p.2.val=g.pathEndIndex p.1.val := by have := p.2.isLt; omega
        have hN := g.pathVertex_last p.1.val
        rw [← hEnd,hP] at hN
        have hEdge : g.next e.source=some e.target := e.property
        rw [hEdge] at hN
        cases hN
      refine ⟨⟨p.1,⟨p.2.val,ht⟩⟩,?_⟩
      exact Edge.source_injective hP)

variable {F : C → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

def pathMass (v : (Σ i,F i) → ℂ) (s : g.PathStart) : ℝ :=
  ∑ t : Fin (g.pathEndIndex s.val+1), vecNormSq (fun j : F (g.pathVertex s.val t.val) =>
    v ⟨g.pathVertex s.val t.val,j⟩)

def pathDifferenceEnergy (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (v : (Σ i,F i) → ℂ) (s : g.PathStart) : ℝ :=
  ∑ t : Fin (g.pathEndIndex s.val),
    let e := g.componentEdge s t
    vecNormSq ((fun j => v ⟨e.target,j⟩) - (U e).mulVec (fun i => v ⟨e.source,i⟩))

def pathStubEnergy (initialFree finalFree : C → Prop) (v : (Σ i,F i) → ℂ) (s : g.PathStart) : ℝ :=
  (if initialFree s.val then 0 else vecNormSq (fun j : F s.val => v ⟨s.val,j⟩)) +
  let t := g.pathVertex s.val (g.pathEndIndex s.val)
  (if finalFree t then 0 else vecNormSq (fun j : F t => v ⟨t,j⟩))

theorem sum_pathMass (v : (Σ i,F i) → ℂ) : ∑ s, g.pathMass v s=vecNormSq v := by
  let f (i : C) := vecNormSq (fun j : F i => v ⟨i,j⟩)
  calc
    _ = ∑ p, f (g.componentEquiv p) := (Fintype.sum_sigma (fun p => f (g.componentEquiv p))).symm
    _ = ∑ i, f i := Fintype.sum_equiv g.componentEquiv _ _ fun _ => rfl
    _ = _ := by simp only [f,vecNormSq_sum_normSq,Fintype.sum_sigma]

theorem sum_pathDifferenceEnergy (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (v : (Σ i,F i) → ℂ) :
    ∑ s, g.pathDifferenceEnergy U v s =
      ∑ e, vecNormSq ((fun j => v ⟨e.target,j⟩) - (U e).mulVec (fun i => v ⟨e.source,i⟩)) := by
  let f (e : g.Edge) := vecNormSq ((fun j => v ⟨e.target,j⟩) - (U e).mulVec (fun i => v ⟨e.source,i⟩))
  calc
    _ = ∑ p, f (g.componentEdgeEquiv p) := (Fintype.sum_sigma (fun p => f (g.componentEdgeEquiv p))).symm
    _ = _ := Fintype.sum_equiv g.componentEdgeEquiv _ f (fun _ => rfl)

theorem sum_pathStubEnergy (initialFree finalFree : C → Prop) (v : (Σ i,F i) → ℂ) :
    ∑ s, g.pathStubEnergy initialFree finalFree v s =
      ∑ a, g.stubDiagonal initialFree finalFree a * vecNormSq (fun i : F a => v ⟨a,i⟩) := by
  rw [← Fintype.sum_equiv g.componentEquiv _ _ (fun _ => rfl),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro s _
  let n := g.pathEndIndex s.val
  let c (t : ℕ) := g.pathVertex s.val t
  let m (t : ℕ) := vecNormSq (fun i : F (c t) => v ⟨c t,i⟩)
  have hp (t : Fin (n+1)) : g.prev (c t.val)=none ↔ t=0 := by
    constructor
    · intro h
      by_contra ht
      have ht' : 0<t.val := by
        by_contra! hz
        exact ht (Fin.ext (show t.val=0 by omega))
      have hp := g.pathVertex_prev s (t.val-1) (by have := t.isLt; omega)
      rw [show t.val-1+1=t.val by omega,h] at hp
      cases hp
    · rintro rfl
      exact s.property
  have hn (t : Fin (n+1)) : g.next (c t.val)=none ↔ t=Fin.last n := by
    constructor
    · intro h
      by_contra ht
      have ht' : t.val<n := by
        have hNe : t.val≠n := fun hEq => ht (Fin.ext hEq)
        have := t.isLt
        omega
      have hp := g.pathVertex_next s.val t.val ht'
      rw [h] at hp
      cases hp
    · rintro rfl
      exact g.pathVertex_last s.val
  change g.pathStubEnergy initialFree finalFree v s =
    ∑ t : Fin (n+1), g.stubDiagonal initialFree finalFree (c t.val)*m t.val
  have hIf (P Q : Prop) [Decidable P] [Decidable Q] (r : ℝ) :
      (if P ∧ ¬Q then 1 else 0)*r = if P then (if Q then 0 else r) else 0 := by
    by_cases hP : P <;> by_cases hQ : Q <;> simp [hP,hQ]
  simp only [stubDiagonal,add_mul,hIf,hp,hn,Finset.sum_add_distrib]
  simp [pathStubEnergy,m,c,n]
  by_cases h : initialFree s.val <;> simp [h] <;> rfl

theorem pathPropagation_rayleigh_components
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ) (hU : ∀ e, (U e)ᴴ*U e=1)
    (initialFree finalFree : C → Prop)
    (hInitial : ∀ a, initialFree a → g.prev a=none) (hFinal : ∀ a, finalFree a → g.next a=none)
    (v : (Σ i,F i) → ℂ) :
    rayleigh (g.pathPropagation U initialFree finalFree) v =
      ∑ s, (g.pathDifferenceEnergy U v s + g.pathStubEnergy initialFree finalFree v s) := by
  rw [g.pathPropagation_rayleigh U hU initialFree finalFree hInitial hFinal,
    Finset.sum_add_distrib,g.sum_pathDifferenceEnergy,g.sum_pathStubEnergy]

end
end QMA1D.ClockPathGraph
