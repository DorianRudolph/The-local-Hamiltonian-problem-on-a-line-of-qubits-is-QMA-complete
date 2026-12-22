import QMA1D.HNNConfigurationRewrite

/-! Executable forward steps for the guarded eight-state clock rules. -/

namespace QMA1D

private def hnnMatchGuard (guard : Option HNNLabel) (inBounds : Bool) (x : HNNLabel) : Bool :=
  match guard with
  | none => true
  | some y => inBounds && x == y

private theorem hnnMatchGuard_spec (guard : Option HNNLabel) (inBounds : Bool) (x : HNNLabel) :
    hnnMatchGuard guard inBounds x = true ↔ ∀ y, guard = some y → inBounds = true ∧ x = y := by
  cases guard <;> simp [hnnMatchGuard]

def hnnForwardCheck (width length : ℕ) (c : ℕ → HNNLabel) (i : ℕ) (r : HNNRule) : Bool :=
  decide (i+1 < length) && r.atBond width i && ((c i,c (i+1)) == r.rewrite.fromPair) &&
  hnnMatchGuard r.rewrite.leftGuard (decide (0 < i)) (c (i-1)) &&
  hnnMatchGuard r.rewrite.rightGuard (decide (i+2 < length)) (c (i+2))

theorem hnnForwardCheck_spec (width length : ℕ) (c : ℕ → HNNLabel) (i : ℕ) (r : HNNRule) :
    hnnForwardCheck width length c i r = true ↔ r.forwardApplicable width length c i := by
  simp only [hnnForwardCheck, HNNRule.forwardApplicable, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, hnnMatchGuard_spec]
  tauto

def hnnForwardOptions (width length : ℕ) (c : ℕ → HNNLabel) : List (ℕ × HNNRule) :=
  ((List.range (length-1)).flatMap fun i => HNNRule.all.map fun r => (i,r)).filter
    fun step => hnnForwardCheck width length c step.1 step.2

theorem hnnForwardOptions_spec (width length : ℕ) (c : ℕ → HNNLabel) (i : ℕ) (r : HNNRule) :
    (i,r) ∈ hnnForwardOptions width length c ↔ r.forwardApplicable width length c i := by
  rw [hnnForwardOptions, List.mem_filter, hnnForwardCheck_spec]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by have := h.1; omega), ?_⟩
  exact List.mem_map.mpr ⟨r, by cases r <;> simp [HNNRule.all], rfl⟩

/-- Follow the first applicable rule at each step. The fuel bounds the number of scans. -/
def hnnRunForward (width length : ℕ) : ℕ → (ℕ → HNNLabel) → List (ℕ × HNNRule)
  | 0, _ => []
  | fuel+1, c =>
    match (hnnForwardOptions width length c).head? with
    | none => []
    | some (i,r) => (i,r) :: hnnRunForward width length fuel (hnnRewriteAt c i r.rewrite.toPair)

theorem hnnRunForward_length_le (width length fuel : ℕ) (c : ℕ → HNNLabel) :
    (hnnRunForward width length fuel c).length ≤ fuel := by
  induction fuel generalizing c with
  | zero => rfl
  | succ k ih =>
    rw [hnnRunForward]
    split
    · simp
    · rename_i i r _
      exact Nat.succ_le_succ (ih (hnnRewriteAt c i r.rewrite.toPair))

def hnnFollowPath (c : ℕ → HNNLabel) (trace : List (ℕ × HNNRule)) : ℕ → HNNLabel :=
  trace.foldl (fun u (i,r) => hnnRewriteAt u i r.rewrite.toPair) c

/-- The first full round for three qubits matches Table 2, followed by five transitions
to the final active site in the second block. -/
theorem hnnRunForward_threeQubits_twoRounds :
    (hnnRunForward 3 12 38 (hnnInitialConfiguration 3)).length = 37 ∧
      (hnnFollowPath (hnnInitialConfiguration 3) (hnnRunForward 3 12 38 (hnnInitialConfiguration 3))) 11 =
        .active := by
  decide +kernel

end QMA1D
