import QMA1D.BinaryDivision
import QMA1D.DyadicLocalSampling

/-! Classical selection of a Pauli test by scanning binary interval lengths. -/

namespace QMA1D

def binarySampleWeights : List (List Bool) → List Bool → Option ℕ × ℕ
  | [], _ => (none,1)
  | w::ws, x =>
    let c := binaryPadColumns x w
    let r := binarySubtractColumns false c
    let cost := 8*c.length+8
    if r.2 then (some 0,cost)
    else
      let z := binarySampleWeights ws r.1
      (z.1.map Nat.succ,z.2+cost)

theorem binarySampleWeights_exact (ws : List (List Bool)) (x : List Bool) :
    (binarySampleWeights ws x).1=sampleIntegerWeights (ws.map binaryValueLE) (binaryValueLE x) := by
  induction ws generalizing x with
  | nil => rfl
  | cons w ws ih =>
    let c := binaryPadColumns x w
    let r := binarySubtractColumns false c
    have hu : r.2=true ↔ binaryValueLE x<binaryValueLE w := binarySubtractColumns_underflow x w
    have h := binarySubtractColumns_value false c
    rw [(binaryPadColumns_value x w).1,(binaryPadColumns_value x w).2] at h
    change ((if r.2 then _ else _) : Option ℕ × ℕ).1 =
      if binaryValueLE x<binaryValueLE w then some 0
      else (sampleIntegerWeights (ws.map binaryValueLE) (binaryValueLE x-binaryValueLE w)).map Nat.succ
    by_cases hr : r.2=true
    · simp [hr,hu.mp hr]
    · have hFalse : r.2=false := Bool.eq_false_of_not_eq_true hr
      have hR : binaryValueLE r.1=binaryValueLE x-binaryValueLE w := by
        change binaryValueLE r.1+binaryValueLE w+false.toNat=
          binaryValueLE x+2^c.length*r.2.toNat at h
        rw [hFalse] at h
        simp only [Bool.toNat_false,mul_zero,add_zero] at h
        omega
      simp only [hFalse,Bool.false_eq_true,ite_false,mt hu.mpr hr]
      change (binarySampleWeights ws r.1).1.map Nat.succ=_
      rw [ih,hR]

theorem binarySampleWeights_cost (ws : List (List Bool)) (x : List Bool) (b : ℕ)
    (hx : x.length≤b) (hws : ∀ w∈ws, w.length≤b) :
    (binarySampleWeights ws x).2≤1+ws.length*(8*b+8) := by
  induction ws generalizing x with
  | nil => simp [binarySampleWeights]
  | cons w ws ih =>
    let c := binaryPadColumns x w
    let r := binarySubtractColumns false c
    have hc : c.length≤b := by
      rw [show c.length=(binaryPadColumns x w).length from rfl,binaryPadColumns_length]
      exact max_le hx (hws w (List.mem_cons_self ..))
    have hr : r.1.length≤b := (binarySubtractColumns_length false c).trans_le hc
    have htail := ih r.1 hr (fun v hv => hws v (List.mem_cons_of_mem _ hv))
    have hcCost : 8*c.length+8≤8*b+8 := by omega
    let z := binarySampleWeights ws r.1
    change (if r.2 then (some 0,8*c.length+8) else (z.1.map Nat.succ,z.2+(8*c.length+8))).2≤
      1+(ws.length+1)*(8*b+8)
    rw [show 1+(ws.length+1)*(8*b+8)=1+ws.length*(8*b+8)+(8*b+8) by ring]
    have hz : z.2≤1+ws.length*(8*b+8) := htail
    split <;> dsimp only <;> omega

end QMA1D
