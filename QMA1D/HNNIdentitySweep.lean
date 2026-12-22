import QMA1D.HNNIdentityTransport
import QMA1D.HNNAncillaWords

/-! Initializing the first sweep with identity gates protects all clean ancillas. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

attribute [local irreducible] hnnClockGraph

private theorem hnnClockPathVertex_of_follow {width rounds : ℕ} (hw : 2≤width)
    (s : HNNAllowedClock width rounds) {b : HNNAllowedClock width rounds} {k : ℕ}
    (h : (hnnClockGraph width rounds hw).follow s k=some b) :
    (hnnClockGraph width rounds hw).pathVertex s k=b := by
  rw [ClockPathGraph.pathVertex,h]
  rfl

private theorem hnnFirstSweep_identity_steps {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hI : ∀ i, i.val<2*width → gate i=1)
    (s : (hnnClockGraph width rounds hw).PathStart) (hS : s.val.val=hnnInitialConfiguration width)
    (k : ℕ) (hk : k<2*width-1) (hk' : k<(hnnClockGraph width rounds hw).pathEndIndex s.val) :
    let g := hnnClockGraph width rounds hw
    let e := g.componentEdge s ⟨k,hk'⟩
    ∀ (x : HNNDataFiber width rounds e.source) (y : HNNDataFiber width rounds e.target),
      hnnClockEdgeMatrix hw gate e y x=
        if hnnConfigurationData y.val=hnnConfigurationData x.val then 1 else 0 := by
  let g := hnnClockGraph width rounds hw
  have hStart : s.val.val=hnnGateSweepConfiguration width (2*width*0) 0 := by
    rwa [Nat.mul_zero,hnnGateSweep_initial]
  obtain ⟨b,c,hB,hC,_,hA,hR⟩ :=
    hnnClockGateSweep_follow_step hw hr s.val hStart k (by omega)
  simp only [Nat.mul_zero,zero_add] at hA hR
  let e := g.componentEdge s ⟨k,hk'⟩
  have hb : e.source=b := hnnClockPathVertex_of_follow hw s.val hB
  have hc : e.target=c := hnnClockPathVertex_of_follow hw s.val hC
  let i : Fin (2*width*rounds-1) := ⟨k,by have := hA.1; omega⟩
  exact hnnClockEdgeMatrix_ordered_identity hw gate e i (hnnGateSweepRule width k)
    (by rw [hb]; exact hA) (by rw [hb,hc]; exact hR) (Or.inr (hI i (show k<2*width by omega)))

private theorem hnnEarlyIdentity_or_blank {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (ancillas : ℕ) (ha : ancillas≤width)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hI : ∀ i, i.val<2*width → gate i=1)
    (s : (hnnClockGraph width rounds hw).PathStart) (hS : s.val.val=hnnInitialConfiguration width)
    (t : ℕ) (ht : t≤(hnnClockGraph width rounds hw).pathEndIndex s.val) :
    let g := hnnClockGraph width rounds hw
    (∀ k (hk : k<t),
      let e := g.componentEdge s ⟨k,hk.trans_le ht⟩
      ∀ (x : HNNDataFiber width rounds e.source) (y : HNNDataFiber width rounds e.target),
        hnnClockEdgeMatrix hw gate e y x=
          if hnnConfigurationData y.val=hnnConfigurationData x.val then 1 else 0) ∨
    hnnDataCount (g.pathVertex s.val t).val 0 (2*ancillas)=0 := by
  let g := hnnClockGraph width rounds hw
  have hStart : s.val.val=hnnGateSweepConfiguration width (2*width*0) 0 := by
    rwa [Nat.mul_zero,hnnGateSweep_initial]
  let M := 2*width-1
  obtain ⟨b,hB,hBV⟩ := hnnClockGateSweep_follow hw hr s.val hStart M (by dsimp only [M]; omega)
  by_cases hr1 : rounds=1
  · have hFinal : b.val (2*width*rounds-1)=.active := by
      rw [show 2*width*rounds-1=2*width-1 by rw [hr1,Nat.mul_one],hBV,Nat.mul_zero]
      simp [hnnGateSweepConfiguration,M]
    have hEnd : g.follow s.val (M+1)=none := by
      rw [ClockPathGraph.follow,hB]
      exact hnnClockGraph_next_none_at_final hw b hFinal
    have hT : t≤M := by
      by_contra! h
      obtain ⟨c,hC⟩ := g.follow_exists_to_end s.val (M+1) (Nat.succ_le_of_lt h |>.trans ht)
      rw [hC] at hEnd
      cases hEnd
    exact Or.inl (fun k hk => hnnFirstSweep_identity_steps hw hr gate hI s hS k (hk.trans_le hT) (hk.trans_le ht))
  · obtain ⟨d,n,hD,hND,hMove⟩ := hnnClockBetweenRounds_follow hw (round := 0)
      (by omega) b hBV
    let S := M+n
    have hd : g.follow s.val S=some d := by
      change g.follow s.val (M+n)=some d
      rw [g.follow_add,hB]; exact hND
    by_cases hT : t≤S
    · left
      intro k hk
      by_cases hkM : k<M
      · exact hnnFirstSweep_identity_steps hw hr gate hI s hS k hkM (hk.trans_le ht)
      · let j := k-M
        have hj : j<n := by dsimp only [S] at hT; dsimp only [j]; omega
        obtain ⟨u,v,hU,hV,i,r,hA,hR,hNG⟩ := hMove j hj
        have hK : k=M+j := by dsimp only [j]; omega
        have hKV : k+1=M+(j+1) := by omega
        have hu : g.follow s.val k=some u := by rw [hK,g.follow_add,hB]; exact hU
        have hv : g.follow s.val (k+1)=some v := by rw [hKV,g.follow_add,hB]; exact hV
        let e := g.componentEdge s ⟨k,hk.trans_le ht⟩
        have hEU : e.source=u := hnnClockPathVertex_of_follow hw s.val hu
        have hEV : e.target=v := hnnClockPathVertex_of_follow hw s.val hv
        let j' : Fin (2*width*rounds-1) := ⟨i,by have := hA.1; omega⟩
        exact hnnClockEdgeMatrix_ordered_identity hw gate e j' r
          (by rw [hEU]; exact hA) (by rw [hEU,hEV]; exact hR) (Or.inl hNG)
    · right
      have hFollow : g.follow d (t-S)=some (g.pathVertex s.val t) := by
        have hPath := g.pathVertex_spec s.val t ht
        rw [show t=S+(t-S) by omega,g.follow_add,hd] at hPath
        simpa only [Option.bind_some,show S+(t-S)=t by omega] using hPath
      have hBlank : hnnDataCount d.val 0 (2*ancillas)=0 := by
        unfold hnnDataCount
        apply List.sum_eq_zero
        intro a hA
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hA
        obtain ⟨j,hj,hJ⟩ := List.mem_range'.mp hi
        have hI' : i<2*width := by omega
        rw [hD]
        simp [hnnGateSweepConfiguration,hI',HNNLabel.hasQubit]
      exact Nat.eq_zero_of_le_zero ((hnnClockFollow_prefixDataCount_nonincrease hw hFollow (2*ancillas)).trans_eq hBlank)

theorem hnnFirstIdentitySweep_clean_history {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (ancillas : ℕ) (ha : ancillas≤width)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hI : ∀ i, i.val<2*width → gate i=1)
    (hGate : ∀ i, (gate i)ᴴ*gate i=1)
    (s : (hnnClockGraph width rounds hw).PathStart) (hS : s.val.val=hnnInitialConfiguration width)
    (w : EuclideanSpace ℂ (HNNDataFiber width rounds s.val))
    (hClean : ∀ x : HNNDataFiber width rounds s.val, (∃ j<ancillas,
      (hnnConfigurationData x.val)[j]? = some true) → w x=0)
    (t : ℕ) (ht : t≤(hnnClockGraph width rounds hw).pathEndIndex s.val)
    (x : HNNDataFiber width rounds ((hnnClockGraph width rounds hw).pathVertex s.val t))
    (hBad : hnnInvalidAncillaCount ancillas x.val≠0) :
    ((hnnClockGraph width rounds hw).pathPrefixUnitary s (hnnClockEdgeMatrix hw gate)
      (hnnClockEdgeMatrix_isometries hw gate hGate) t ht w) x=0 := by
  let g := hnnClockGraph width rounds hw
  let P (u : List Bool) := ∃ j<ancillas, u[j]? = some true
  obtain hMove | hBlank := hnnEarlyIdentity_or_blank hw hr ancillas ha gate hI s hS t ht
  · apply hnnClockPath_identity_preserves_support hw gate hGate s t ht w P hClean hMove x
    by_contra hWord
    apply hBad
    apply hnnInvalidAncillaCount_zero_of_ordered_clean x
    · intro a
      have hF := hnnClockFollow_prefixDataCount_nonincrease hw (g.pathVertex_spec s.val t ht) (2*a)
      rw [hS] at hF
      exact hF.trans (hnnInitialDataCount_prefix_even width a (by omega))
    · intro j hj h
      exact hWord ⟨j,hj,h⟩
  · exact (hBad (hnnInvalidAncillaCount_zero_of_blank_prefix x hBlank)).elim

end
end QMA1D
