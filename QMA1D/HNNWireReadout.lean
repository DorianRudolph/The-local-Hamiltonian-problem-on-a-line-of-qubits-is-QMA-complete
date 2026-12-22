import QMA1D.HNNAncillaWords
import QMA1D.HNNProjectedSoundness
import QMA1D.HNNGateAddresses

/-! Initial and terminal physical measurements agree with the ordered wire tests. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem hnnInitialDataCount_prefix_even_eq (width i : ℕ) (hw : 0<width) (hi : i≤width) :
    hnnDataCount (hnnInitialConfiguration width) 0 (2*i)=i := by
  let c := hnnInitialConfiguration width
  have hPair (j : ℕ) (hj : j<width) : hnnDataCount c (2*j) 2=1 := by
    have hEven : (c (2*j)).hasQubit=true :=
      (hnnInitialConfiguration_hasQubit width _ hw).mpr ⟨by omega,by omega⟩
    have hOdd : (c (2*j+1)).hasQubit=false := Bool.eq_false_iff.mpr (fun h => by
      have hh := (hnnInitialConfiguration_hasQubit width _ hw).mp h
      omega)
    change (c (2*j)).hasQubit.toNat+((c (2*j+1)).hasQubit.toNat+0)=1
    rw [hEven,hOdd]
    rfl
  change hnnDataCount c 0 (2*i)=i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Nat.mul_succ,hnnDataCount_add,zero_add,ih (by omega),hPair i (by omega)]

theorem hnnInitialAncillaTest_exact {width length ancillas : ℕ}
    (hw : 0<width) (hL : 2*width≤length) (ha : ancillas≤width)
    (x : HNNConfigurationFiber length (hnnInitialConfiguration width)) :
    hnnInvalidAncillaCount ancillas x.val ≠ 0 ↔
      ∃ j<ancillas, (hnnConfigurationData x.val)[j]? = some true := by
  constructor
  · intro hn
    by_contra hb
    exact hn (hnnInvalidAncillaCount_zero_of_ordered_clean x (fun i => hnnInitialDataCount_prefix_even width i hw)
      (fun j hj h => hb ⟨j,hj,h⟩))
  · rintro ⟨j,hj,hBit⟩ hZero
    let i : Fin length := ⟨2*j,by omega⟩
    have hLabel : (x.val i).label=if j=0 then HNNLabel.active else HNNLabel.data := by
      rw [x.property]
      change hnnInitialConfiguration width (2*j)=_
      by_cases h : j=0
      · simp [hnnInitialConfiguration,h]
      · simp [hnnInitialConfiguration,h,show 2*j≠0 by omega,show ¬2*width≤2*j+1 by omega,
          show (2*j)%2=0 by omega]
    have hSome : ∃ b, (x.val i).qubitContent=some b := by
      cases hX : x.val i <;> (by_cases hj' : j=0 <;> simp_all [HNNBasis.label,HNNBasis.qubitContent])
    obtain ⟨b,hQ⟩ := hSome
    have h := hnnConfigurationData_carrier x i b hQ
    change (hnnConfigurationData x.val)[hnnDataCount (hnnInitialConfiguration width) 0 (2*j)]?=some b at h
    rw [hnnInitialDataCount_prefix_even_eq width j hw (by omega),hBit] at h
    have hb : b=true := (Option.some.inj h).symm
    subst b
    have hX : x.val i=if j=0 then HNNBasis.active true else HNNBasis.data true := by
      cases hC : x.val i <;> (by_cases hj' : j=0 <;> simp_all [HNNBasis.label,HNNBasis.qubitContent])
    have hViol : hnnViolatesInitialization ancillas x.val i=true := by
      change hnnViolatesInitialization ancillas x.val i=_
      unfold hnnViolatesInitialization
      have hi : i.val%2=0 ∧ i.val/2<ancillas := by dsimp only [i]; omega
      rw [ite_eq_left hi,hX]
      by_cases h0 : j=0
      · simp [i,h0]
      · simp [i,h0,show 2*j≠0 by omega]
    have hBad := hnnInvalidAncillaCount_one_le_of_violation i hViol
    omega

theorem hnnTerminalReadout_exact {length width : ℕ} (hL : 0<length)
    {c : ℕ → HNNLabel} (hFinal : c (length-1)=.active)
    (hCount : hnnDataCount c 0 length=width)
    (x : HNNConfigurationFiber length c) :
    hnnLateReject x.val=true ↔ (hnnConfigurationData x.val)[width-1]? = some false := by
  let i : Fin length := ⟨length-1,by omega⟩
  have hLabel : (x.val i).label=.active := (x.property i).trans hFinal
  have hX : ∃ b, x.val i=.active b := by
    cases h : x.val i <;> simp_all [HNNBasis.label]
  obtain ⟨b,hB⟩ := hX
  have hParts : hnnDataCount c 0 length=hnnDataCount c 0 (length-1)+1 := by
    conv_lhs => rw [show length=(length-1)+1 by omega,hnnDataCount_add,zero_add]
    change hnnDataCount c 0 (length-1)+((c (length-1)).hasQubit.toNat+0)=_
    rw [hFinal]
    rfl
  have hPrefix : hnnDataCount c 0 (length-1)=width-1 := by omega
  have hQ : (x.val i).qubitContent=some b := by rw [hB]; rfl
  have hWire := hnnConfigurationData_carrier x i b hQ
  change (hnnConfigurationData x.val)[hnnDataCount c 0 (length-1)]?=some b at hWire
  rw [hPrefix] at hWire
  have hP : hnnPhysicalWord x.val (length-1)=.active b :=
    (hnnPhysicalWord_in_range x.val i).trans hB
  rw [hnnLateReject,hWire,hP]
  cases b <;> decide

end QMA1D
