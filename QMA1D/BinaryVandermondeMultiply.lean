import QMA1D.RationalLagrangeReadout
import QMA1D.BinaryRationalWidth

/-! Charged multiplication by each linear factor of the interpolation polynomial. -/

namespace QMA1D

set_option maxHeartbeats 1500000

def rationalBinaryZero : BinaryRational := ⟨⟨false,[]⟩,[true]⟩

theorem rationalBinaryZero_value : rationalBinaryZero.value=0 := by
  simp [rationalBinaryZero,BinaryRational.value,BinaryInteger.value,binaryValueLE]

theorem rationalBinaryZero_canonical : rationalBinaryZero.Canonical := by
  unfold BinaryRational.Canonical rationalBinaryZero
  decide

def binaryMultiplyLinear (a : BinaryRational) : List BinaryRational → List BinaryRational × ℕ
  | [] => ([rationalBinaryZero],1)
  | c::cs =>
    let r := binaryMultiplyLinear a cs
    let b := a.negate.multiply c
    let d := (r.1.headD rationalBinaryZero).add c
    (b.1::d.1::r.1.tail,r.2+b.2+d.2+6)

private theorem binaryMultiplyLinear_head {a : BinaryRational} (cs : List BinaryRational) :
    (binaryMultiplyLinear a cs).1.headD rationalBinaryZero =
      match cs with
      | [] => rationalBinaryZero
      | c::_ => (a.negate.multiply c).1 := by cases cs <;> rfl

private theorem BinaryRational.headD_canonical {l : List BinaryRational} (h : ∀ a∈l, a.Canonical) :
    (l.headD rationalBinaryZero).Canonical := by
  cases l with
  | nil => exact rationalBinaryZero_canonical
  | cons a l => exact h a (List.mem_cons_self ..)

theorem binaryMultiplyLinear_exact (a : BinaryRational) (L : List BinaryRational) (ha : a.Canonical)
    (hL : ∀ x∈L, x.Canonical) :
    (∀ x∈(binaryMultiplyLinear a L).1, x.Canonical) ∧
      (binaryMultiplyLinear a L).1.map BinaryRational.value=rationalMultiplyLinear a.value (L.map BinaryRational.value) := by
  induction L with
  | nil => simp [binaryMultiplyLinear,rationalMultiplyLinear,rationalBinaryZero_value,rationalBinaryZero_canonical]
  | cons c cs ih =>
    have hc := hL c (List.mem_cons_self ..)
    obtain ⟨hC,hE⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
    let r := (binaryMultiplyLinear a cs).1
    let q := r.headD rationalBinaryZero
    have hQ : q.Canonical := BinaryRational.headD_canonical hC
    have hNeg := a.negate_canonical ha
    have hB := BinaryRational.multiply_canonical hNeg hc
    have hD := BinaryRational.add_canonical hQ hc
    refine ⟨?_,?_⟩
    · intro x hx
      change x∈(a.negate.multiply c).1::(q.add c).1::r.tail at hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl|(rfl|hx)
      · exact hB
      · exact hD
      · exact hC x (List.mem_of_mem_tail hx)
    · have hB' := BinaryRational.multiply_exact a.negate c hNeg.2.2.1 hc.2.2.1
      have hD' := BinaryRational.add_exact q c hQ.2.2.1 hc.2.2.1
      have he : q.value=(r.map BinaryRational.value).headD 0 := by
        cases hr : r with
        | nil => simp only [q,hr,List.headD_nil,List.map_nil,rationalBinaryZero_value]
        | cons a l => simp only [q,hr,List.map_cons,List.headD_cons]
      change r.map BinaryRational.value=_ at hE
      simp only [binaryMultiplyLinear,rationalMultiplyLinear,List.map_cons,List.map_tail,hB',hD',
        BinaryRational.negate_exact,q,r] at ⊢
      change (-a.value*c.value)::(q.value+c.value)::(r.map BinaryRational.value).tail=_
      rw [he,hE]

def binaryLinearMultiplyStepBudget (w : ℕ) : ℕ :=
  binaryRationalNormalizeBudget (3*w) + 2*(2+w*(24*w+8)) +
    binaryRationalNormalizeBudget (3*(2*w)+1)+3*(2+(2*w)*(24*(2*w)+8))+(72*(2*w)+8)+6

theorem binaryMultiplyLinear_cost (a : BinaryRational) (L : List BinaryRational) (w : ℕ) (ha : a.Canonical)
    (hL : ∀ x∈L, x.Canonical ∧ RatFitsBits w x.value) (hA : RatFitsBits w a.value) :
    (binaryMultiplyLinear a L).2≤1+L.length*binaryLinearMultiplyStepBudget w := by
  induction L with
  | nil => simp [binaryMultiplyLinear]
  | cons c cs ih =>
    obtain ⟨hc,hcW⟩ := hL c (List.mem_cons_self ..)
    have hTail (a : BinaryRational) (h : a∈cs) := hL a (List.mem_cons_of_mem _ h)
    have hOld := ih hTail
    let r := binaryMultiplyLinear a cs
    let q := r.1.headD rationalBinaryZero
    have hQ := BinaryRational.headD_canonical (binaryMultiplyLinear_exact a cs ha (fun _ hx => (hTail _ hx).1)).1
    have hF : RatFitsBits (2*w) q.value := by
      change RatFitsBits (2*w) ((binaryMultiplyLinear a cs).1.headD rationalBinaryZero).value
      rw [binaryMultiplyLinear_head]
      cases cs with
      | nil =>
        rw [rationalBinaryZero_value]
        exact ratFitsBits_mono (by have := hA.2; by_cases h : w=0 <;> simp_all <;> omega)
          (by unfold RatFitsBits; decide : RatFitsBits 1 0)
      | cons x L =>
        obtain ⟨hX,hWX⟩ := hTail x (List.mem_cons_self ..)
        have hN := a.negate_canonical ha
        simp only [BinaryRational.multiply_exact _ _ hN.2.2.1 hX.2.2.1,BinaryRational.negate_exact]
        exact ratFitsBits_mono (by omega) (ratFitsBits_mul (ratFitsBits_neg hA) hWX)
    have hN := a.negate_canonical ha
    have hwN : RatFitsBits w a.negate.value := by rw [BinaryRational.negate_exact]; exact ratFitsBits_neg hA
    have hM := a.negate.multiply_cost c w (BinaryRational.fits_of_canonical hN hwN) (BinaryRational.fits_of_canonical hc hcW)
    have hD := q.add_cost c (2*w) (BinaryRational.fits_of_canonical hQ hF)
      (BinaryRational.fits_of_canonical hc (ratFitsBits_mono (by omega) hcW))
    change r.2 +(a.negate.multiply c).2+(q.add c).2+6≤1+(cs.length+1)*binaryLinearMultiplyStepBudget w
    rw [Nat.add_mul,one_mul]
    have hCost : (a.negate.multiply c).2+(q.add c).2+6≤binaryLinearMultiplyStepBudget w := by
      unfold binaryLinearMultiplyStepBudget
      omega
    change r.2≤1+cs.length*binaryLinearMultiplyStepBudget w at hOld
    omega

end QMA1D
