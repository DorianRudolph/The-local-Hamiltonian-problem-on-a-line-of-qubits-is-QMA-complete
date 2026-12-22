import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! The configuration alphabet and nearest-neighbor penalty table of Hallgren–Nagaj–Narayanaswami.
The positions here are zero-based. See §3.1 and Tables 1 and 5 of arXiv:1312.1469. -/

namespace QMA1D

inductive HNNLabel
  | dead | unborn | idle | pusher | data | active
  deriving DecidableEq

instance : Fintype HNNLabel where
  elems := {.dead, .unborn, .idle, .pusher, .data, .active}
  complete x := by cases x <;> simp

inductive HNNBasis
  | dead | unborn | idle | pusher
  | data (bit : Bool)
  | active (bit : Bool)
  deriving DecidableEq, Fintype

def HNNBasis.label : HNNBasis → HNNLabel
  | .dead => .dead
  | .unborn => .unborn
  | .idle => .idle
  | .pusher => .pusher
  | .data _ => .data
  | .active _ => .active

def HNNLabel.hasQubit : HNNLabel → Bool
  | .data | .active => true
  | _ => false

theorem hnnBasis_card : Fintype.card HNNBasis = 8 := by decide

theorem hnnBasis_label_card (label : HNNLabel) :
    Fintype.card {b : HNNBasis // b.label = label} =
      (if label.hasQubit then 2 else 1) := by
  cases label <;> decide

inductive HNNBondPosition
  | interiorPair | interiorDivider | firstPair | blockDivider | lastPair
  deriving DecidableEq

instance : Fintype HNNBondPosition where
  elems := {.interiorPair, .interiorDivider, .firstPair, .blockDivider, .lastPair}
  complete x := by cases x <;> simp

/-- Types A, B, C, D and E from Table 5, in that order. -/
def hnnBondPosition (width i : ℕ) : HNNBondPosition :=
  if i % 2 = 0 then
    if i % (2*width) = 0 then .firstPair
    else if (i+2) % (2*width) = 0 then .lastPair
    else .interiorPair
  else if (i+1) % (2*width) = 0 then .blockDivider
  else .interiorDivider

abbrev HNNPair := HNNLabel × HNNLabel

open HNNLabel HNNBondPosition

/-- Allowed adjacent labels at each of the five types of bond. -/
def hnnAllowedPair (pos : HNNBondPosition) : HNNPair → Bool
  | (.dead, .dead) | (.unborn, .unborn) | (.idle, .data) | (.data, .idle) => true
  | (.dead, .pusher) | (.idle, .pusher) | (.pusher, .unborn) | (.pusher, .idle) =>
    pos == interiorPair || pos == firstPair || pos == lastPair
  | (.dead, .data) | (.data, .unborn) => pos != blockDivider
  | (.dead, .active) => pos == firstPair || pos == blockDivider
  | (.idle, .active) => pos == interiorPair || pos == lastPair
  | (.pusher, .data) | (.data, .pusher) | (.data, .data) =>
    pos == interiorDivider || pos == blockDivider
  | (.data, .active) | (.active, .data) => pos == interiorDivider
  | (.active, .unborn) => pos == blockDivider || pos == lastPair
  | (.active, .idle) => pos == interiorPair || pos == firstPair
  | _ => false

theorem hnnAllowedPair_card :
    Fintype.card {p : HNNBondPosition × HNNPair // hnnAllowedPair p.1 p.2 = true} = 56 := by
  decide

def hnnLeftAllowed (x : HNNLabel) : Bool := x == .dead || x == .active
def hnnRightAllowed (x : HNNLabel) : Bool := x == .unborn || x == .active

def hnnInitialConfiguration (width : ℕ) (i : ℕ) : HNNLabel :=
  if i = 0 then .active
  else if 2*width ≤ i+1 then .unborn
  else if i % 2 = 0 then .data
  else .idle

theorem hnnInitialConfiguration_active_iff (width i : ℕ) :
    hnnInitialConfiguration width i = .active ↔ i = 0 := by
  unfold hnnInitialConfiguration
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

theorem hnnInitialConfiguration_hasQubit (width i : ℕ) (hw : 0 < width) :
    (hnnInitialConfiguration width i).hasQubit = true ↔ i < 2*width ∧ i % 2 = 0 := by
  unfold hnnInitialConfiguration
  split
  · subst i; simp [HNNLabel.hasQubit, hw]
  · split
    · simp only [HNNLabel.hasQubit, Bool.false_eq_true, false_iff, not_and]
      omega
    · split <;> simp_all [HNNLabel.hasQubit] <;> omega

/-- Each rule changes just one bond. The unchanged context is checked on the forward and
backward configurations by the same two optional guards. -/
structure HNNRewrite where
  fromPair : HNNPair
  toPair : HNNPair
  leftGuard : Option HNNLabel := none
  rightGuard : Option HNNLabel := none

inductive HNNRule
  | gate
  | moveActive | startActive | finishActive
  | moveFirst | moveMiddle | moveLast | moveOnly
  | createBoundaryPusher | createInteriorPusher
  | pushData | pushIdle
  | removeBoundaryPusher | removeInteriorPusher
  deriving DecidableEq

def HNNRule.all : List HNNRule :=
  [.gate, .moveActive, .startActive, .finishActive, .moveFirst, .moveMiddle, .moveLast,
    .moveOnly, .createBoundaryPusher, .createInteriorPusher, .pushData, .pushIdle,
    .removeBoundaryPusher, .removeInteriorPusher]

instance : Fintype HNNRule where
  elems := HNNRule.all.toFinset
  complete x := by cases x <;> simp [HNNRule.all]

/-- The two sites changed by each rule in Table 1, with its unchanged context. -/
def HNNRule.rewrite : HNNRule → HNNRewrite
  | .gate => ⟨(.active, .data), (.data, .active), none, none⟩
  | .moveActive => ⟨(.active, .idle), (.idle, .active), none, none⟩
  | .startActive => ⟨(.active, .idle), (.dead, .active), none, none⟩
  | .finishActive => ⟨(.active, .unborn), (.idle, .active), none, none⟩
  | .moveFirst => ⟨(.data, .idle), (.dead, .data), some .dead, some .data⟩
  | .moveMiddle => ⟨(.data, .idle), (.idle, .data), some .data, some .data⟩
  | .moveLast => ⟨(.data, .unborn), (.idle, .data), some .data, some .unborn⟩
  | .moveOnly => ⟨(.data, .unborn), (.dead, .data), some .dead, some .unborn⟩
  | .createBoundaryPusher => ⟨(.active, .unborn), (.data, .pusher), none, some .unborn⟩
  | .createInteriorPusher => ⟨(.data, .unborn), (.data, .pusher), none, some .unborn⟩
  | .pushData => ⟨(.data, .pusher), (.pusher, .data), none, none⟩
  | .pushIdle => ⟨(.idle, .pusher), (.pusher, .idle), none, none⟩
  | .removeBoundaryPusher => ⟨(.pusher, .data), (.dead, .active), some .dead, none⟩
  | .removeInteriorPusher => ⟨(.pusher, .data), (.dead, .data), some .dead, none⟩

def hnnPairQubits (p : HNNPair) : ℕ := p.1.hasQubit.toNat + p.2.hasQubit.toNat

theorem hnnRewrite_qubits (r : HNNRule) :
    hnnPairQubits r.rewrite.fromPair = hnnPairQubits r.rewrite.toPair := by
  cases r <;> decide

/-- Geometric applicability of a rewrite, independently of the adjacent symbols. -/
def HNNRule.atBond (r : HNNRule) (width i : ℕ) : Bool :=
  let pos := hnnBondPosition width i
  match r with
  | .gate => pos == interiorDivider
  | .moveActive => pos == interiorPair
  | .startActive => pos == firstPair
  | .finishActive => pos == lastPair
  | .moveFirst => pos == interiorPair || pos == lastPair
  | .moveMiddle | .moveOnly | .pushIdle => i % 2 == 0
  | .moveLast => pos == firstPair || pos == interiorPair
  | .createBoundaryPusher | .removeBoundaryPusher => pos == blockDivider
  | .createInteriorPusher | .removeInteriorPusher => pos == interiorDivider
  | .pushData => i % 2 == 1

end QMA1D
