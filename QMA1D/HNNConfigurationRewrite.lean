import QMA1D.HNNConfigurationPhases

/-! A local rewrite updates two positions and accounts for the movement of the data qubits. -/

namespace QMA1D

def hnnRewriteAt (c : ℕ → HNNLabel) (i : ℕ) (p : HNNPair) : ℕ → HNNLabel :=
  Function.update (Function.update c i p.1) (i+1) p.2

@[simp] theorem hnnRewriteAt_left (c : ℕ → HNNLabel) (i : ℕ) (p : HNNPair) :
    hnnRewriteAt c i p i = p.1 := by
  simp [hnnRewriteAt, show i ≠ i+1 by omega]

@[simp] theorem hnnRewriteAt_right (c : ℕ → HNNLabel) (i : ℕ) (p : HNNPair) :
    hnnRewriteAt c i p (i+1) = p.2 := by simp [hnnRewriteAt]

theorem hnnRewriteAt_other (c : ℕ → HNNLabel) (i : ℕ) (p : HNNPair) {j : ℕ}
    (hl : j ≠ i) (hr : j ≠ i+1) : hnnRewriteAt c i p j = c j := by
  simp [hnnRewriteAt, hl, hr]

def hnnQubitCount (length : ℕ) (c : ℕ → HNNLabel) : ℕ :=
  ∑ i ∈ Finset.range length, (c i).hasQubit.toNat

def hnnQubitPositionSum (length : ℕ) (c : ℕ → HNNLabel) : ℕ :=
  ∑ i ∈ Finset.range length, i * (c i).hasQubit.toNat

def HNNRule.movesQubit : HNNRule → Bool
  | .moveActive | .startActive | .finishActive | .moveFirst | .moveMiddle |
    .moveLast | .moveOnly | .pushData => true
  | _ => false

def HNNRule.forwardApplicable (r : HNNRule) (width length : ℕ) (c : ℕ → HNNLabel) (i : ℕ) : Prop :=
  i+1 < length ∧ r.atBond width i = true ∧ (c i, c (i+1)) = r.rewrite.fromPair ∧
    (∀ x, r.rewrite.leftGuard = some x → 0 < i ∧ c (i-1) = x) ∧
    (∀ x, r.rewrite.rightGuard = some x → i+2 < length ∧ c (i+2) = x)

private theorem hnnRewriteAt_weight (weight : ℕ → HNNLabel → ℕ) (length : ℕ)
    (c : ℕ → HNNLabel) (i : ℕ) (p : HNNPair) (hi : i+1 < length) :
    (∑ j ∈ Finset.range length, weight j (hnnRewriteAt c i p j)) + weight i (c i) + weight (i+1) (c (i+1)) =
      (∑ j ∈ Finset.range length, weight j (c j)) + weight i p.1 + weight (i+1) p.2 := by
  let R := Finset.range length
  have hr : i+1 ∈ R := Finset.mem_range.mpr hi
  have hl : i ∈ R.erase (i+1) := Finset.mem_erase.mpr ⟨by omega, Finset.mem_range.mpr (by omega)⟩
  change (∑ j ∈ R, weight j (hnnRewriteAt c i p j)) + _ + _ =
    (∑ j ∈ R, weight j (c j)) + _ + _
  rw [← Finset.sum_erase_add R (fun j => weight j (hnnRewriteAt c i p j)) hr,
    ← Finset.sum_erase_add R (fun j => weight j (c j)) hr,
    ← Finset.sum_erase_add (R.erase (i+1)) (fun j => weight j (hnnRewriteAt c i p j)) hl,
    ← Finset.sum_erase_add (R.erase (i+1)) (fun j => weight j (c j)) hl]
  have hOther :
      (∑ j ∈ (R.erase (i+1)).erase i, weight j (hnnRewriteAt c i p j)) =
        ∑ j ∈ (R.erase (i+1)).erase i, weight j (c j) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [hnnRewriteAt_other _ _ _ (Finset.mem_erase.mp hj).1
      (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1]
  simp only [hOther, hnnRewriteAt_left, hnnRewriteAt_right]
  omega

theorem hnnRewriteAt_qubitCount (r : HNNRule) (length : ℕ) (c : ℕ → HNNLabel) (i : ℕ)
    (hi : i+1 < length) (hPair : (c i,c (i+1)) = r.rewrite.fromPair) :
    hnnQubitCount length (hnnRewriteAt c i r.rewrite.toPair) = hnnQubitCount length c := by
  have h := hnnRewriteAt_weight (fun _ x => x.hasQubit.toNat) length c i r.rewrite.toPair hi
  have hCount := hnnRewrite_qubits r
  rw [← hPair] at hCount
  unfold hnnPairQubits at hCount
  simp only [hnnQubitCount] at *
  omega

private theorem hnnRewrite_positionWeight (r : HNNRule) (i : ℕ) :
    i * r.rewrite.toPair.1.hasQubit.toNat + (i+1) * r.rewrite.toPair.2.hasQubit.toNat =
      (i * r.rewrite.fromPair.1.hasQubit.toNat + (i+1)*r.rewrite.fromPair.2.hasQubit.toNat) +
        r.movesQubit.toNat := by
  cases r <;> simp [HNNRule.rewrite, HNNLabel.hasQubit, HNNRule.movesQubit]

theorem hnnRewriteAt_qubitPositionSum (r : HNNRule) (length : ℕ) (c : ℕ → HNNLabel) (i : ℕ)
    (hi : i+1 < length) (hPair : (c i,c (i+1)) = r.rewrite.fromPair) :
    hnnQubitPositionSum length (hnnRewriteAt c i r.rewrite.toPair) =
      hnnQubitPositionSum length c + r.movesQubit.toNat := by
  have h := hnnRewriteAt_weight (fun j x => j*x.hasQubit.toNat) length c i r.rewrite.toPair hi
  have hPos := hnnRewrite_positionWeight r i
  rw [← hPair] at hPos
  simp only [hnnQubitPositionSum] at *
  omega

end QMA1D
