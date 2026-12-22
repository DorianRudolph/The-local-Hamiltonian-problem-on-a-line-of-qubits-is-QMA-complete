import QMA1D.BinaryRationalDifferences
import QMA1D.BinaryVandermondeProduct

/-! Set up each Lagrange basis term using charged rational arithmetic. -/

namespace QMA1D

def binaryLagrangePolynomial (a v : BinaryRational) (as : List BinaryRational) : List BinaryRational × ℕ :=
  let d := binaryRationalDifferences a as
  let P := binaryRationalFold .product d.1
  let i := P.1.reciprocal
  let c := v.multiply i.1
  let u := binaryLinearProduct c.1 as
  (u.1,d.2+P.2+i.2+c.2+u.2+4)

theorem binaryLagrangePolynomial_exact (a v : BinaryRational) (as : List BinaryRational)
    (ha : a.Canonical) (hv : v.Canonical) (h : ∀ b∈as, b.Canonical) :
    (∀ x∈(binaryLagrangePolynomial a v as).1, x.Canonical) ∧
      (binaryLagrangePolynomial a v as).1.map BinaryRational.value=
        rationalLinearProduct (v.value/(as.map (fun b => a.value-b.value)).prod) (as.map BinaryRational.value) := by
  let d := binaryRationalDifferences a as
  let P := binaryRationalFold .product d.1
  let i := P.1.reciprocal
  let c := v.multiply i.1
  obtain ⟨hd,hde,_⟩ := binaryRationalDifferences_exact a as ha h
  obtain ⟨hP,hPe⟩ := binaryRationalFold_exact .product d.1 hd
  have hi := BinaryRational.reciprocal_canonical hP
  have hie := (P.1.reciprocal_exact hP.2.2.1).1
  have hc := BinaryRational.multiply_canonical hv hi
  have hce := v.multiply_exact i.1 hv.2.2.1 hi.2.2.1
  obtain ⟨hu,hue⟩ := binaryLinearProduct_exact c.1 as hc h
  refine ⟨hu,?_⟩
  change P.1.value=(d.1.map BinaryRational.value).prod at hPe
  rw [hde] at hPe
  change (binaryLinearProduct c.1 as).1.map BinaryRational.value=_
  rw [hue,show c.1.value=v.value*i.1.value from hce,show i.1.value=P.1.value⁻¹ from hie,hPe,div_eq_mul_inv]

def binaryLagrangeDenominatorWidth (N w : ℕ) : ℕ := 1+N*(2*w+2)

def binaryLagrangePolynomialBudget (N w : ℕ) : ℕ :=
  let D := binaryLagrangeDenominatorWidth N w
  let W := (2*w+D+1)*3^N
  (1+N*(rationalInstructionBudget 0 w+3))+(1+N*(rationalInstructionBudget 0 D+2))+(D+2)+
    rationalInstructionBudget 0 (w+D)+(1+N*(3+(N+1)*binaryLinearMultiplyStepBudget W))+4

theorem binaryLagrangePolynomial_cost (a v : BinaryRational) (as : List BinaryRational) (N w : ℕ)
    (ha : a.Canonical) (hv : v.Canonical) (haw : RatFitsBits w a.value) (hvw : RatFitsBits w v.value)
    (h : ∀ b∈as, b.Canonical ∧ RatFitsBits w b.value) (hN : as.length≤N) :
    (binaryLagrangePolynomial a v as).2≤binaryLagrangePolynomialBudget N w := by
  let d := binaryRationalDifferences a as
  let P := binaryRationalFold .product d.1
  let i := P.1.reciprocal
  let c := v.multiply i.1
  let u := binaryLinearProduct c.1 as
  let D := binaryLagrangeDenominatorWidth N w
  let W := (2*w+D+1)*3^N
  have hd := binaryRationalDifferences_bits a as w ha haw h
  have hSize : d.1.length≤N := (binaryRationalDifferences_exact a as ha (fun _ hx => (h _ hx).1)).2.2.trans_le hN
  have hD : 1+d.1.length*(2*w+1+1)≤D := Nat.add_le_add_left (Nat.mul_le_mul_right _ hSize) _
  have hP := (binaryRationalFold_exact .product d.1 (fun _ hx => (hd _ hx).1)).1
  have hPW := ratFitsBits_mono hD (binaryRationalFold_bits .product d.1 (2*w+1) hd)
  have hi := BinaryRational.reciprocal_canonical hP
  have hiw : RatFitsBits D i.1.value := by
    rw [show i.1.value=P.1.value⁻¹ from (P.1.reciprocal_exact hP.2.2.1).1]
    exact ratFitsBits_inv_total hPW
  have hc := BinaryRational.multiply_canonical hv hi
  have hcw : RatFitsBits (w+D) c.1.value := by
    rw [show c.1.value=_ from v.multiply_exact i.1 hv.2.2.1 hi.2.2.1]
    exact ratFitsBits_mul hvw hiw
  have hDc : d.2≤1+N*(rationalInstructionBudget 0 w+3) := (binaryRationalDifferences_cost a as w ha haw h).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hN) _)
  have hPc : P.2≤1+N*(rationalInstructionBudget 0 D+2) := (binaryRationalFold_cost .product d.1 (2*w+1) D hd hD).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hSize) _)
  have hic : i.2≤D+2 := by
    change P.1.numerator.magnitude.length+2≤D+2
    exact Nat.add_le_add_right (BinaryRational.fits_of_canonical hP hPW).1 _
  have hVc : v.numerator.magnitude.length≤w+D ∧ v.denominator.length≤w+D :=
    BinaryRational.fits_of_canonical hv (ratFitsBits_mono (Nat.le_add_right ..) hvw)
  have hIc : i.1.numerator.magnitude.length≤w+D ∧ i.1.denominator.length≤w+D :=
    BinaryRational.fits_of_canonical hi (ratFitsBits_mono (Nat.le_add_left ..) hiw)
  have hCc : c.2≤rationalInstructionBudget 0 (w+D) := BinaryRationalFoldOp.applyBinary_cost .product _ hVc hIc
  have hUb := binaryLinearProduct_cost c.1 as w (w+D) N hc hcw h hN
  have hw : w+(w+D)+1=2*w+D+1 := by omega
  change u.2≤1+as.length*(3+(N+1)*binaryLinearMultiplyStepBudget ((w+(w+D)+1)*3^N)) at hUb
  rw [hw] at hUb
  have hUc : u.2≤1+N*(3+(N+1)*binaryLinearMultiplyStepBudget W) := hUb.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hN) _)
  change d.2+P.2+i.2+c.2+u.2+4≤
    (1+N*(rationalInstructionBudget 0 w+3))+(1+N*(rationalInstructionBudget 0 D+2))+(D+2)+
      rationalInstructionBudget 0 (w+D)+(1+N*(3+(N+1)*binaryLinearMultiplyStepBudget W))+4
  omega

end QMA1D
