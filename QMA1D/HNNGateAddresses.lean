import QMA1D.HNNDataCircuitCoordinates
import QMA1D.HNNClockComponents

/-! The data address of each gate in a legal sweep is its adjacent logical pair. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

private theorem hnnDataCount_pairs (c : ℕ → HNNLabel) (start n : ℕ)
    (h : ∀ i<n, (c (start+2*i)).hasQubit.toNat + (c (start+2*i+1)).hasQubit.toNat=1) :
    hnnDataCount c start (2*n)=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,hnnDataCount_add,ih (fun i hi => h i (by omega))]
    change n+((c (start+2*n)).hasQubit.toNat + ((c (start+2*n+1)).hasQubit.toNat+0))=n+1
    rw [add_zero,h n (by omega)]

private theorem hnnDataCount_empty (c : ℕ → HNNLabel) (start n : ℕ)
    (h : ∀ j, start≤j → j<start+n → (c j).hasQubit=false) :
    hnnDataCount c start n=0 := by
  have hD := hnnDataCount_congr c (fun _ => .unborn) start n h
  rw [hD,hnnDataCount]
  simp [HNNLabel.hasQubit,List.map_const']

theorem hnnInitialDataCount (width length : ℕ) (hw : 0<width) (hL : 2*width≤length) :
    hnnDataCount (hnnInitialConfiguration width) 0 length=width := by
  let c := hnnInitialConfiguration width
  have hSplit : hnnDataCount c 0 length = hnnDataCount c 0 (2*width) +
      hnnDataCount c (2*width) (length-2*width) := by
    conv_lhs => rw [show length=2*width+(length-2*width) by omega]
    rw [hnnDataCount_add,zero_add]
  have hPair (i : ℕ) (hi : i<width) :
      (c (0+2*i)).hasQubit.toNat+(c (0+2*i+1)).hasQubit.toNat=1 := by
    have h₁ : (c (0+2*i)).hasQubit=true :=
      (hnnInitialConfiguration_hasQubit width _ hw).mpr ⟨by omega,by omega⟩
    have h₂ : (c (0+2*i+1)).hasQubit=false := Bool.eq_false_iff.mpr (fun h => by
      have h' := (hnnInitialConfiguration_hasQubit width _ hw).mp h
      omega)
    rw [h₁,h₂]
    rfl
  have hTail : hnnDataCount c (2*width) (length-2*width)=0 := by
    apply hnnDataCount_empty
    intro j hj _
    exact Bool.eq_false_iff.mpr (fun h => by
      have h' := (hnnInitialConfiguration_hasQubit width _ hw).mp h
      omega)
  change hnnDataCount c 0 length=width
  rw [hSplit,hnnDataCount_pairs c 0 width hPair,hTail,add_zero]

theorem hnnGateSweep_data_address (width start t : ℕ) (hOdd : t%2=1) :
    hnnDataCount (hnnGateSweepConfiguration width start t) 0 (start+t)=t/2 := by
  let c := hnnGateSweepConfiguration width start t
  let k := t/2
  have ht : t=2*k+1 := by dsimp only [k]; omega
  have hBefore : hnnDataCount c 0 start=0 := by
    apply hnnDataCount_empty
    intro j _ hj
    have hJ : j<start := by omega
    simp [c,hnnGateSweepConfiguration,hJ,HNNLabel.hasQubit]
  have hPair (i : ℕ) (hi : i<k) :
      (c (start+2*i)).hasQubit.toNat+(c (start+2*i+1)).hasQubit.toNat=1 := by
    have h₀ : ¬start+2*i<start := by omega
    have h₁ : ¬start+2*i+1<start := by omega
    have ha : start+2*i-start=2*i := by omega
    have hb : start+2*i+1-start=2*i+1 := by omega
    have hp : (2*i)%2=0 := by omega
    have hq : (2*i+1)%2≠0 := by omega
    unfold c
    simp only [hnnGateSweepConfiguration,h₀,h₁,ha,hb,ite_eq_right,
      show 2*i≠t by omega,show 2*i+1≠t by omega,show 2*i<t by omega,
      show 2*i+1<t by omega,ite_true,hp,hq]
    by_cases h : 2*i=0 <;> simp [h,HNNLabel.hasQubit]
  have hLast : hnnDataCount c (start+2*k) 1=0 := by
    change (c (start+2*k)).hasQubit.toNat+0=0
    have h₀ : ¬start+2*k<start := by omega
    have ha : start+2*k-start=2*k := by omega
    have hp : (2*k)%2=0 := by omega
    unfold c
    simp only [hnnGateSweepConfiguration,h₀,ha,ite_eq_right,show 2*k≠t by omega,
      show 2*k<t by omega,ite_true,hp]
    by_cases h : 2*k=0 <;> simp [h,HNNLabel.hasQubit]
  change hnnDataCount c 0 (start+t)=k
  rw [hnnDataCount_add,zero_add,hBefore,zero_add,ht,hnnDataCount_add,hnnDataCount_pairs c start k hPair,
    hLast,add_zero]

theorem hnnClockStep_data_count {width rounds : ℕ} {a b : HNNAllowedClock width rounds}
    (h : hnnClockStep a b) :
    hnnDataCount b.val 0 (2*width*rounds)=hnnDataCount a.val 0 (2*width*rounds) := by
  obtain ⟨i,r,hA,hR⟩ := h
  let e : Fin (2*width*rounds-1) := ⟨i,by have := hA.1; omega⟩
  apply hnnDataCount_rewrite e r hA.2.2.1
  · rw [hR]
    exact Prod.ext (hnnRewriteAt_left _ _ _) (hnnRewriteAt_right _ _ _)
  · intro j
    rw [hR]
    apply hnnRewriteAt_other
    · exact fun h => j.property.1 (Fin.ext h)
    · exact fun h => j.property.2 (Fin.ext h)

theorem hnnLegalPath_data_count {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (s : (hnnClockGraph width rounds hw).PathStart) (hs : s.val.val=hnnInitialConfiguration width)
    (t : ℕ) (ht : t≤(hnnClockGraph width rounds hw).pathEndIndex s.val) :
    hnnDataCount ((hnnClockGraph width rounds hw).pathVertex s.val t).val 0 (2*width*rounds)=width := by
  let g := hnnClockGraph width rounds hw
  induction t with
  | zero =>
    rw [g.pathVertex_zero,hs]
    exact hnnInitialDataCount width _ (by omega) (Nat.le_mul_of_pos_right _ hr)
  | succ t ih =>
    change t+1≤g.pathEndIndex s.val at ht
    have hN := g.pathVertex_next s.val t (by omega)
    have ht' : t≤(hnnClockGraph width rounds hw).pathEndIndex s.val := Nat.le_of_succ_le ht
    exact (hnnClockStep_data_count ((hnnClockGraph_next_iff hw _ _).mp hN)).trans (ih ht')

end QMA1D
