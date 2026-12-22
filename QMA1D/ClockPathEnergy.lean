import QMA1D.ClockFiberEnergy
import QMA1D.ClockPathComponents

/-! Propagation energy as a sum over clock edges and penalties at broken endpoints. -/

namespace QMA1D

open Matrix
open scoped Classical

set_option maxHeartbeats 1500000

noncomputable section

namespace ClockPathGraph

variable {C : Type*} [Fintype C] [DecidableEq C] (g : ClockPathGraph C)

abbrev Edge := {e : C × C // g.next e.1=some e.2}

def Edge.source {g : ClockPathGraph C} (e : g.Edge) := e.val.1
def Edge.target {g : ClockPathGraph C} (e : g.Edge) := e.val.2

theorem Edge.source_injective {g : ClockPathGraph C} : Function.Injective (Edge.source (g := g)) := by
  intro a b h
  have ha := a.property
  have hb := b.property
  change a.val.1=b.val.1 at h
  rw [h,hb] at ha
  exact Subtype.ext (Prod.ext h (Option.some.inj ha).symm)

theorem Edge.target_injective {g : ClockPathGraph C} : Function.Injective (Edge.target (g := g)) := by
  intro a b h
  have ha := (g.inverse _ _).mp a.property
  have hb := (g.inverse _ _).mp b.property
  change a.val.2=b.val.2 at h
  rw [h,hb] at ha
  exact Subtype.ext (Prod.ext (Option.some.inj ha).symm h)

theorem sum_outgoing_indicator (a : C) :
    (∑ e : g.Edge, if e.source=a then (1:ℂ) else 0) = if g.next a=none then 0 else 1 := by
  cases hN : g.next a with
  | none =>
    rw [if_pos rfl]
    apply Finset.sum_eq_zero
    intro e _
    have h : e.source≠a := by
      intro hS
      have h := e.property
      change e.val.1=a at hS
      rw [hS,hN] at h
      cases h
    rw [if_neg h]
  | some b =>
    let e : g.Edge := ⟨(a,b),hN⟩
    rw [if_neg (Option.some_ne_none b),Finset.sum_eq_single e]
    · exact if_pos (show e.source=a by rfl)
    · intro u _ hu
      exact if_neg (fun h => hu ((Edge.source_injective (g := g)) h))
    · simp

theorem sum_incoming_indicator (b : C) :
    (∑ e : g.Edge, if e.target=b then (1:ℂ) else 0) = if g.prev b=none then 0 else 1 := by
  cases hP : g.prev b with
  | none =>
    rw [if_pos rfl]
    apply Finset.sum_eq_zero
    intro e _
    have h : e.target≠b := by
      intro hT
      have h := (g.inverse _ _).mp e.property
      change e.val.2=b at hT
      rw [hT,hP] at h
      cases h
    rw [if_neg h]
  | some a =>
    let e : g.Edge := ⟨(a,b),(g.inverse _ _).mpr hP⟩
    rw [if_neg (Option.some_ne_none a),Finset.sum_eq_single e]
    · exact if_pos (show e.target=b by rfl)
    · intro u _ hu
      exact if_neg (fun h => hu ((Edge.target_injective (g := g)) h))
    · simp

variable {F : C → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- The nonzero forward blocks are the specified transport matrices. -/
def forwardBlocks (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ) :
    Matrix (Σ i, F i) (Σ i, F i) ℂ :=
  ∑ e : g.Edge, clockFiberForward e.source e.target (U e)

theorem forwardBlocks_at_edge (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (e : g.Edge) (i : F e.target) (j : F e.source) :
    g.forwardBlocks U ⟨e.target,i⟩ ⟨e.source,j⟩ = U e i j := by
  rw [forwardBlocks,Matrix.sum_apply,Finset.sum_eq_single e]
  · exact clockFiberForward_active _ _ _ _ _
  · intro f _ h
    exact clockFiberForward_inactive _ _ _ _ _ (Or.inr fun hf => h (Edge.source_injective hf.symm))
  · simp

theorem forwardBlocks_no_edge (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (x y : Σ i, F i) (h : g.next y.1≠some x.1) : g.forwardBlocks U x y=0 := by
  rw [forwardBlocks,Matrix.sum_apply]
  apply Finset.sum_eq_zero
  intro e _
  apply clockFiberForward_inactive
  by_contra! hEq
  obtain ⟨hX,hY⟩ := hEq
  exact h (hY.symm ▸ hX.symm ▸ e.property)

def stubDiagonal (initialFree finalFree : C → Prop) (a : C) : ℝ :=
  (if g.prev a=none ∧ ¬ initialFree a then 1 else 0) +
  (if g.next a=none ∧ ¬ finalFree a then 1 else 0)

def pathPropagation (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (initialFree finalFree : C → Prop) : Matrix (Σ i, F i) (Σ i, F i) ℂ :=
  Matrix.diagonal (fun x => (if initialFree x.1 then 0 else 1) + (if finalFree x.1 then 0 else 1)) -
    (g.forwardBlocks U + (g.forwardBlocks U)ᴴ)

theorem pathPropagation_expanded (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1)
    (initialFree finalFree : C → Prop)
    (hInitial : ∀ a, initialFree a → g.prev a=none) (hFinal : ∀ a, finalFree a → g.next a=none) :
    g.pathPropagation U initialFree finalFree =
      (∑ e, (clockFiberDifference e.source e.target (U e))ᴴ *
        clockFiberDifference e.source e.target (U e)) +
      Matrix.diagonal (fun x : Σ i, F i => (g.stubDiagonal initialFree finalFree x.1 : ℂ)) := by
  have hD (a : C) (P : Prop) (o : Option C) (h : P → o=none) :
      (if P then (0:ℂ) else 1)=(if o=none then 0 else 1)+(if o=none ∧ ¬P then 1 else 0) := by
    by_cases hP : P
    · simp [hP,h hP]
    · by_cases ho : o=none <;> simp [hP,ho]
  have hDiag :
      Matrix.diagonal (fun x : Σ i, F i => (if initialFree x.1 then (0:ℂ) else 1) +
        (if finalFree x.1 then 0 else 1)) =
      (∑ e : g.Edge, (clockFiberProjection (F := F) e.source + clockFiberProjection e.target)) +
        Matrix.diagonal (fun x : Σ i, F i => (g.stubDiagonal initialFree finalFree x.1 : ℂ)) := by
    ext x y : 1
    by_cases h : x=y
    · subst y
      have hCast (P : Prop) [Decidable P] : Complex.ofReal (if P then (1:ℝ) else 0)=(if P then 1 else 0) := by
        by_cases hp : P <;> simp [hp]
      simp only [Matrix.add_apply,Matrix.diagonal_apply_eq,Matrix.sum_apply,clockFiberProjection,
        Finset.sum_add_distrib,stubDiagonal,Complex.ofReal_add,hCast]
      rw [show (∑ e : g.Edge, if x.1=e.source then (1:ℂ) else 0) = (if g.next x.1=none then 0 else 1) by
        simpa only [eq_comm] using g.sum_outgoing_indicator x.1,
        show (∑ e : g.Edge, if x.1=e.target then (1:ℂ) else 0) = (if g.prev x.1=none then 0 else 1) by
          simpa only [eq_comm] using g.sum_incoming_indicator x.1]
      rw [hD x.1 _ _ (hInitial x.1), hD x.1 _ _ (hFinal x.1)]
      abel
    · simp [Matrix.diagonal_apply,h,Matrix.add_apply,Matrix.sum_apply,clockFiberProjection]
  rw [pathPropagation,hDiag]
  simp only [clockFiberDifference_gram _ _ _ (hU _),forwardBlocks,Matrix.conjTranspose_sum,
    Finset.sum_sub_distrib,Finset.sum_add_distrib]
  abel

theorem pathPropagation_rayleigh (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1)
    (initialFree finalFree : C → Prop)
    (hInitial : ∀ a, initialFree a → g.prev a=none) (hFinal : ∀ a, finalFree a → g.next a=none)
    (v : (Σ i, F i) → ℂ) :
    rayleigh (g.pathPropagation U initialFree finalFree) v =
      (∑ e, vecNormSq ((fun j => v ⟨e.target,j⟩) - (U e).mulVec (fun i => v ⟨e.source,i⟩))) +
      ∑ a, g.stubDiagonal initialFree finalFree a * vecNormSq (fun i : F a => v ⟨a,i⟩) := by
  have hAdd (A B : Matrix (Σ i, F i) (Σ i, F i) ℂ) :
      rayleigh (A+B) v=rayleigh A v+rayleigh B v := by
    simp [rayleigh,Matrix.add_mulVec,innerVec,Pi.add_apply,mul_add,Finset.sum_add_distrib,Complex.add_re]
  rw [g.pathPropagation_expanded U hU initialFree finalFree hInitial hFinal,hAdd,rayleigh_finset_sum,
    rayleigh_diagonal_real]
  simp only [rayleigh_gram_eq_vecNormSq,clockFiberDifference_mulVec,Finset.univ_sigma_univ,
    Finset.sum_sigma',vecNormSq_sum_normSq,Finset.mul_sum]

end ClockPathGraph
end
end QMA1D
