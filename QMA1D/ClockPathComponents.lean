import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! A ranked graph with one predecessor and successor at most is a union of paths. -/

namespace QMA1D

structure ClockPathGraph (C : Type*) where
  next : C → Option C
  prev : C → Option C
  rank : C → ℕ
  rankLimit : ℕ
  rank_le : ∀ x, rank x ≤ rankLimit
  inverse : ∀ x y, next x = some y ↔ prev y = some x
  increases : ∀ x y, next x = some y → rank x < rank y

namespace ClockPathGraph

variable {C : Type*} (g : ClockPathGraph C)

def follow (x : C) : ℕ → Option C
  | 0 => some x
  | k+1 => (follow x k).bind g.next

theorem follow_add (x : C) (m n : ℕ) : g.follow x (m+n) = (g.follow x m).bind (fun y => g.follow y n) := by
  induction n with
  | zero => simp [follow]
  | succ k ih =>
    rw [Nat.add_succ,follow,ih,Option.bind_assoc]
    rfl

def startAndDepth (x : C) : C × ℕ :=
  match hp : g.prev x with
  | none => (x,0)
  | some y => let (s,n) := startAndDepth y; (s,n+1)
termination_by g.rank x
decreasing_by exact g.increases y x ((g.inverse y x).mpr hp)

def start (x : C) : C := (g.startAndDepth x).1

def depth (x : C) : ℕ := (g.startAndDepth x).2

theorem startAndDepth_of_prev {x y : C} (h : g.prev y = some x) :
    g.startAndDepth y = (g.start x,g.depth x+1) := by
  rw [startAndDepth,h]
  rfl

theorem follow_start (x : C) : g.follow (g.start x) (g.depth x) = some x ∧ g.prev (g.start x) = none := by
  induction h : g.rank x using Nat.strong_induction_on generalizing x with
  | ind r ih =>
    cases hp : g.prev x with
    | none =>
      have hA : g.startAndDepth x=(x,0) := by rw [startAndDepth,hp]
      simp only [start,depth,hA,follow,hp,and_self]
    | some y =>
      have hN := (g.inverse y x).mpr hp
      have hr : g.rank y<r := (g.increases y x hN).trans_eq h
      have h' := ih _ hr y rfl
      have hS : g.start x=g.start y ∧ g.depth x=g.depth y+1 := by
        simp only [start,depth,g.startAndDepth_of_prev hp,and_self]
      rw [hS.1,hS.2,follow,h'.1]
      exact ⟨hN,h'.2⟩

theorem forward_depth {x y : C} (h : g.next x = some y) :
    g.start y = g.start x ∧ g.depth y = g.depth x+1 := by
  simp [start,depth,g.startAndDepth_of_prev ((g.inverse x y).mp h)]

theorem follow_depth {x y : C} {k : ℕ} (h : g.follow x k = some y) :
    g.start y = g.start x ∧ g.depth y = g.depth x+k := by
  induction k generalizing y with
  | zero => simp [follow] at h; simp [h]
  | succ k ih =>
    cases hz : g.follow x k with
    | none => simp [follow,hz] at h
    | some z =>
      have hN : g.next z = some y := by simpa [follow,hz] using h
      exact ⟨(g.forward_depth hN).1.trans (ih hz).1,by
        rw [(g.forward_depth hN).2,(ih hz).2]; omega⟩

theorem follow_rank_bound {x y : C} {k : ℕ} (h : g.follow x k = some y) : g.rank x+k ≤ g.rank y := by
  induction k generalizing y with
  | zero => simp [follow] at h; simp [h]
  | succ k ih =>
    cases hz : g.follow x k with
    | none => simp [follow,hz] at h
    | some z =>
      have hN : g.next z = some y := by simpa [follow,hz] using h
      have hI := g.increases z y hN
      have hPrev := ih hz
      omega

theorem follow_eq_none_of_limit (x : C) (k : ℕ) (hk : g.rankLimit<k) : g.follow x k = none := by
  cases h : g.follow x k with
  | none => rfl
  | some y =>
    have hR := g.follow_rank_bound h
    have hY := g.rank_le y
    omega

def pathEndIndex (x : C) : ℕ :=
  Nat.find (show ∃ k, g.follow x (k+1)=none from
    ⟨g.rankLimit,g.follow_eq_none_of_limit x (g.rankLimit+1) (by omega)⟩)

theorem pathEndIndex_le (x : C) : g.pathEndIndex x≤g.rankLimit :=
  Nat.find_min' _ (g.follow_eq_none_of_limit x (g.rankLimit+1) (by omega))

theorem pathEndIndex_spec (x : C) : g.follow x (g.pathEndIndex x+1) = none := by
  unfold pathEndIndex
  exact Nat.find_spec (p := fun k => g.follow x (k+1)=none) _

theorem follow_exists_to_end (x : C) (k : ℕ) (h : k≤g.pathEndIndex x) : ∃ y, g.follow x k=some y := by
  cases k with
  | zero => exact ⟨x,rfl⟩
  | succ k =>
    cases hk : g.follow x (k+1) with
    | none => exact (Nat.find_min _ (by have := h; omega : k<g.pathEndIndex x) hk).elim
    | some y => exact ⟨y,rfl⟩

theorem follow_implies_le_end {x y : C} {k : ℕ} (h : g.follow x k=some y) : k≤g.pathEndIndex x := by
  by_contra! hK
  have hEq : k=g.pathEndIndex x+1+(k-(g.pathEndIndex x+1)) := by omega
  rw [hEq,g.follow_add,g.pathEndIndex_spec] at h
  cases h

theorem follow_endpoint {x y : C} (h : g.follow x (g.pathEndIndex x)=some y) : g.next y=none := by
  have hn := g.pathEndIndex_spec x
  rw [follow,h] at hn
  exact hn

/-- A vertex belongs to the successive vertices of a path exactly when its first vertex is the same. -/
theorem path_component_iff {s y : C} (hs : g.prev s=none) :
    (∃ i : Fin (g.pathEndIndex s+1), g.follow s i.val=some y) ↔ g.start y=s := by
  have hStart : g.start s=s := by rw [start,startAndDepth,hs]
  constructor
  · rintro ⟨i,hi⟩
    exact (g.follow_depth hi).1.trans hStart
  · intro h
    have hy := (g.follow_start y).1
    rw [h] at hy
    exact ⟨⟨g.depth y,by have := g.follow_implies_le_end hy; omega⟩,hy⟩

theorem component_index_unique {s y : C} {i j : ℕ}
    (hi : g.follow s i=some y) (hj : g.follow s j=some y) : i=j := by
  have h₀ := (g.follow_depth hi).2
  have h₁ := (g.follow_depth hj).2
  omega

def pathVertex (s : C) (k : ℕ) : C := (g.follow s k).getD s

theorem pathVertex_spec (s : C) (k : ℕ) (h : k≤g.pathEndIndex s) :
    g.follow s k = some (g.pathVertex s k) := by
  obtain ⟨y,hy⟩ := g.follow_exists_to_end s k h
  simp [pathVertex,hy]

@[simp] theorem pathVertex_zero (s : C) : g.pathVertex s 0=s := rfl

theorem pathVertex_next (s : C) (k : ℕ) (hk : k<g.pathEndIndex s) :
    g.next (g.pathVertex s k) = some (g.pathVertex s (k+1)) := by
  have h := g.pathVertex_spec s (k+1) (by omega)
  rw [follow,g.pathVertex_spec s k (by omega)] at h
  exact h

theorem pathVertex_last (s : C) : g.next (g.pathVertex s (g.pathEndIndex s))=none :=
  g.follow_endpoint (g.pathVertex_spec s _ le_rfl)

abbrev PathStart := {s : C // g.prev s=none}

noncomputable def componentEquiv : (Σ s : g.PathStart, Fin (g.pathEndIndex s.val+1)) ≃ C :=
  Equiv.ofBijective (fun p => g.pathVertex p.1.val p.2.val) (by
    constructor
    · rintro ⟨s,i⟩ ⟨t,j⟩ h
      have hI := g.pathVertex_spec s.val i.val (by have := i.isLt; omega)
      have hJ := g.pathVertex_spec t.val j.val (by have := j.isLt; omega)
      have hStartI := (g.path_component_iff s.property).mp ⟨i,hI⟩
      have hStartJ := (g.path_component_iff t.property).mp ⟨j,hJ⟩
      have hST : s=t := Subtype.ext (hStartI.symm.trans ((congrArg g.start h).trans hStartJ))
      subst t
      change g.pathVertex s.val i.val = g.pathVertex s.val j.val at h
      rw [← h] at hJ
      have hIJ : i=j := Fin.ext (g.component_index_unique hI hJ)
      subst j
      rfl
    · intro y
      have hS := (g.follow_start y).2
      obtain ⟨i,hi⟩ := (g.path_component_iff hS).mpr rfl
      refine ⟨⟨⟨g.start y,hS⟩,i⟩,?_⟩
      simp [pathVertex,hi])

end ClockPathGraph
end QMA1D
