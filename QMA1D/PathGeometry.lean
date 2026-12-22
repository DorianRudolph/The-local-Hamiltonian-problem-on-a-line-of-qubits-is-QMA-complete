import QMA1D.Step3_MedChain

/-! Qubit count and block-uniform Clifford rotations of the first reduction. -/

namespace QMA1D

open Matrix

section QubitCount

/-- Total physical qubits in the Part I open 1D chain:
`n` Data blocks (`7n`), `2(n-1)` Aux chains (`126(n-1)`), and `n-1` Med chains (`4096(n-1)`). -/
def nPath (n : ℕ) : ℕ :=
  7 * n + 2 * 63 * (n - 1) + 4096 * (n - 1)

lemma nPath_eq (n : ℕ) (hn : 1 ≤ n) : nPath n = 4229 * n - 4222 := by
  unfold nPath
  omega

end QubitCount

section CliffordAxisRotation

/-- A signed Pauli axis `(±, axis)` representing `±σ^a`. -/
structure SignedPauli where
  sign : Int -- `+1` or `-1`
  axis : PauliAxis
  deriving DecidableEq, Repr

/-- Subblock classification for the block-uniform Clifford rotation (Section 6.1). -/
inductive SubblockKind
  | oddSite
  | evenSite
  | oddMed
  | evenMed
  deriving DecidableEq, Repr

/-- Single-qubit Clifford signed axis permutation table from Section 6.1:
- Odd encoded site: `(X, Y, Z) ↦ (-Z, Y, X)`
- Even encoded site: `(X, Y, Z) ↦ (X, -Z, Y)`
- Odd central chain: `(X, Y, Z) ↦ (X, Y, Z)`
- Even central chain: `(X, Y, Z) ↦ (Y, -X, Z)` -/
def cliffordPerm : SubblockKind → PauliAxis → SignedPauli
  | .oddSite,  .X => ⟨-1, .Z⟩
  | .oddSite,  .Y => ⟨ 1, .Y⟩
  | .oddSite,  .Z => ⟨ 1, .X⟩
  | .evenSite, .X => ⟨ 1, .X⟩
  | .evenSite, .Y => ⟨-1, .Z⟩
  | .evenSite, .Z => ⟨ 1, .Y⟩
  | .oddMed,   .X => ⟨ 1, .X⟩
  | .oddMed,   .Y => ⟨ 1, .Y⟩
  | .oddMed,   .Z => ⟨ 1, .Z⟩
  | .evenMed,  .X => ⟨ 1, .Y⟩
  | .evenMed,  .Y => ⟨-1, .X⟩
  | .evenMed,  .Z => ⟨ 1, .Z⟩

lemma cliffordPerm_med_preserves_Z (b : SubblockKind) (hb : b = .oddMed ∨ b = .evenMed) :
    cliffordPerm b .Z = ⟨1, .Z⟩ := by
  rcases hb with rfl | rfl <;> rfl

lemma cliffordPerm_internal_matching (b : SubblockKind) (a : PauliAxis) :
    (cliffordPerm b a).sign * (cliffordPerm b a).sign = 1 := by
  cases b <;> cases a <;> decide

lemma cliffordPerm_oddEdge_left :
    (cliffordPerm .oddSite .Z).axis = (cliffordPerm .oddMed .X).axis ∧
    (cliffordPerm .oddSite .Z).sign * (cliffordPerm .oddMed .X).sign = 1 := by
  decide

lemma cliffordPerm_oddEdge_right :
    (cliffordPerm .oddMed .Y).axis = (cliffordPerm .evenSite .Z).axis ∧
    (cliffordPerm .oddMed .Y).sign * (cliffordPerm .evenSite .Z).sign = 1 := by
  decide

lemma cliffordPerm_evenEdge_left :
    (cliffordPerm .evenSite .Z).axis = (cliffordPerm .evenMed .X).axis ∧
    (cliffordPerm .evenSite .Z).sign * (cliffordPerm .evenMed .X).sign = 1 := by
  decide

lemma cliffordPerm_evenEdge_right :
    (cliffordPerm .evenMed .Y).axis = (cliffordPerm .oddSite .Z).axis ∧
    (cliffordPerm .evenMed .Y).sign * (cliffordPerm .oddSite .Z).sign = -1 := by
  decide

end CliffordAxisRotation

end QMA1D
