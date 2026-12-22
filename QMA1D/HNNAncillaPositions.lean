import QMA1D.HNNGateTimeline
import QMA1D.HNNReadoutEnergy

/-! No carrier moves left. An initial identity sweep makes the local ancilla tests consistent. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

private theorem leftCarrier_nonincrease (r : HNNRule) :
    r.rewrite.toPair.1.hasQubit.toNat≤r.rewrite.fromPair.1.hasQubit.toNat := by cases r <;> decide

theorem hnnDataCount_prefix_rewrite (c : ℕ → HNNLabel) (i k : ℕ) (r : HNNRule)
    (hC : (c i,c (i+1))=r.rewrite.fromPair) :
    hnnDataCount (hnnRewriteAt c i r.rewrite.toPair) 0 k≤hnnDataCount c 0 k := by
  let d := hnnRewriteAt c i r.rewrite.toPair
  have hD : (d i,d (i+1))=r.rewrite.toPair :=
    Prod.ext (hnnRewriteAt_left _ _ _) (hnnRewriteAt_right _ _ _)
  have hBefore : ∀ j < i, d j=c j := fun j hj => hnnRewriteAt_other _ _ _ (by omega) (by omega)
  have hEq : hnnDataCount d 0 i=hnnDataCount c 0 i := by
    apply hnnDataCount_congr
    intro j _ hj
    rw [hBefore j (by omega)]
  by_cases hk : k ≤ i
  · have hh : hnnDataCount d 0 k=hnnDataCount c 0 k := by
      apply hnnDataCount_congr
      intro j _ hj
      rw [hBefore j (by omega)]
    exact hh.le
  · by_cases hi : k=i+1
    · have hL : (d i).hasQubit.toNat≤(c i).hasQubit.toNat := by
        simpa only [← congrArg Prod.fst hC,← congrArg Prod.fst hD] using leftCarrier_nonincrease r
      change hnnDataCount d 0 k≤hnnDataCount c 0 k
      rw [hi,hnnDataCount_add,hnnDataCount_add,hEq,zero_add]
      change hnnDataCount c 0 i+((d i).hasQubit.toNat+0)≤hnnDataCount c 0 i+((c i).hasQubit.toNat+0)
      omega
    · have hAfter : hnnDataCount d (i+2) (k-(i+2))=hnnDataCount c (i+2) (k-(i+2)) := by
        apply hnnDataCount_congr
        intro j hj _
        exact congrArg HNNLabel.hasQubit (hnnRewriteAt_other _ _ _ (by omega) (by omega))
      have hBoth : hnnDataCount d i 2=hnnDataCount c i 2 := by
        change hnnPairQubits (d i,d (i+1))=hnnPairQubits (c i,c (i+1))
        rw [hC,hD,hnnRewrite_qubits]
      have hTotal (a : ℕ → HNNLabel) : hnnDataCount a 0 k =
          hnnDataCount a 0 i + (hnnDataCount a i 2 + hnnDataCount a (i+2) (k-(i+2))) := by
        conv_lhs => rw [show k=i+(2+(k-(i+2))) by omega]
        rw [hnnDataCount_add,zero_add,hnnDataCount_add]
      change hnnDataCount d 0 k≤hnnDataCount c 0 k
      rw [hTotal d,hTotal c,hEq,hBoth,hAfter]

theorem HNNAllowedRunWith.prefixDataCount_nonincrease {width length : ℕ}
    {P : HNNRule → Prop} {a b : ℕ → HNNLabel}
    (h : HNNAllowedRunWith width length P a b) (k : ℕ) :
    hnnDataCount b 0 k≤hnnDataCount a 0 k := by
  induction h with
  | refl => exact le_rfl
  | @extend c i r _ hA _ _ ih =>
    exact (hnnDataCount_prefix_rewrite c i k r hA.2.2.1).trans ih

theorem hnnClockStep_prefixDataCount_nonincrease {width rounds : ℕ}
    {a b : HNNAllowedClock width rounds} (h : hnnClockStep a b) (k : ℕ) :
    hnnDataCount b.val 0 k≤hnnDataCount a.val 0 k := by
  obtain ⟨i,r,hA,hR⟩ := h
  rw [hR]
  exact hnnDataCount_prefix_rewrite a.val i k r hA.2.2.1

theorem hnnClockFollow_prefixDataCount_nonincrease {width rounds : ℕ} (hw : 2≤width)
    {a b : HNNAllowedClock width rounds} {t : ℕ}
    (h : (hnnClockGraph width rounds hw).follow a t=some b) (k : ℕ) :
    hnnDataCount b.val 0 k≤hnnDataCount a.val 0 k := by
  let g := hnnClockGraph width rounds hw
  change g.follow a t=some b at h
  induction t generalizing b with
  | zero =>
    have hb : a=b := Option.some.inj h
    rw [hb]
  | succ t ih =>
    cases hC : g.follow a t with
    | none => rw [ClockPathGraph.follow,hC] at h; cases h
    | some c =>
      rw [ClockPathGraph.follow,hC] at h
      exact (hnnClockStep_prefixDataCount_nonincrease ((hnnClockGraph_next_iff hw c b).mp h) k).trans (ih hC)

theorem hnnInitialDataCount_prefix_even (width i : ℕ) (hw : 0<width) :
    hnnDataCount (hnnInitialConfiguration width) 0 (2*i) ≤ i := by
  let c := hnnInitialConfiguration width
  have hB (j : ℕ) : hnnDataCount c (2*j) 2≤1 := by
    have hOdd : (c (2*j+1)).hasQubit=false := Bool.eq_false_iff.mpr (fun h => by
      have hh := (hnnInitialConfiguration_hasQubit width _ hw).mp h
      omega)
    change (c (2*j)).hasQubit.toNat+((c (2*j+1)).hasQubit.toNat+0)≤1
    simp only [hOdd,Bool.toNat_false,zero_add,add_zero]
    cases (c (2*j)).hasQubit <;> decide
  change hnnDataCount c 0 (2*i) ≤ i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,hnnDataCount_add,zero_add]
    exact (Nat.add_le_add ih (hB i))

theorem hnnDataCount_zero_label_blank (c : ℕ → HNNLabel) (k j : ℕ)
    (h : hnnDataCount c 0 k=0) (hj : j<k) : (c j).hasQubit=false := by
  have hDec : hnnDataCount c 0 k=hnnDataCount c 0 j+
      ((c j).hasQubit.toNat+hnnDataCount c (j+1) (k-j-1)) := by
    conv_lhs => rw [show k=j+((k-j-1)+1) by omega]
    rw [hnnDataCount_add,zero_add,hnnDataCount_succ]
  by_contra hb
  have hb' : (c j).hasQubit=true := Bool.eq_true_of_not_eq_false hb
  rw [hb',Bool.toNat_true,h] at hDec
  omega

end QMA1D
