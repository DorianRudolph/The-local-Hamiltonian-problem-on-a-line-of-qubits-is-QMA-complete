import QMA1D.BinaryPartIIPrecision
import QMA1D.BinaryPartIIEmission
import QMA1D.BinaryReferenceProgram
import QMA1D.RoundingResultWidths

/-! Scale, gauge and round the assembled Part II fields and scalar on their common grid. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000

def binaryReferenceScaledEmission {m : ℕ} (p bits : ℕ) (ε : BinaryRational) (P : BinaryReferenceProgram m) :
    (Fin (referenceChainLength m) → PauliAxis → BinaryRational) × BinaryRational × ℕ :=
  let g := binaryCoreBisectionIndex p
  let d := binaryTwoPower p
  let M := binaryEncodeRational (m : ℚ)
  let N := binaryEncodeRational (m+1 : ℚ)
  let s := (binaryReferenceShiftExpression ε P.shift M N g.1 d).run
  let F : BinaryReferenceFieldInputs m :=
    ⟨ε,fun q a => binaryEncodeRational (referenceUnitFieldRat m q a),P.drive,P.controls,s.1⟩
  let R := binaryReferenceChainEmission bits F
  (R.1,R.2.1,g.2+s.2+R.2.2+p+30*(m+1))

def binaryReferenceScaledEmissionBudget (m p bits w : ℕ) : ℕ :=
  let V := w+p+4
  let W := V+21*(V+1)
  binaryCoreBisectionBudget p+21*stepBudget (21*(V+1))+
    (rationalInstructionBudget 0 (W+bits+2)+4*rationalInstructionBudget 2 (W+3*bits+5)+3*bits+12+
      referenceChainLength m*(3*binaryReferenceOutputFieldBudget bits (6*W+2)))+p+30*(m+1)

attribute [local irreducible] binaryCoreBisectionIndex binaryReferenceChainEmission binaryEncodeRational
  binaryReferenceShiftExpression

theorem binaryReferenceScaledEmission_spec {m : ℕ} (p bits w : ℕ) (ε : BinaryRational)
    (P : BinaryReferenceProgram m) (hm : m+1≤w)
    (hε : ε.Canonical ∧ RatFitsBits w ε.value)
    (hD : ∀ q a, (P.drive q a).Canonical ∧ RatFitsBits w (P.drive q a).value)
    (hC : ∀ q a, (P.controls q a).Canonical ∧ RatFitsBits w (P.controls q a).value)
    (hS : P.shift.Canonical ∧ RatFitsBits w P.shift.value) :
    let R := binaryReferenceScaledEmission p bits ε P
    (∀ q a, (R.1 q a).Canonical ∧ (R.1 q a).value=roundNearestDyadicRat bits
      (referenceOutputFieldsRat m ε.value (fun q a => (P.drive q a).value)
        (fun q a => (P.controls q a).value) q a)) ∧
    (R.2.1.Canonical ∧ R.2.1.value=roundNearestDyadicRat bits (ε.value^2*P.shift.value-referenceUnitShiftRat m p) ∧
      RatFitsBits (21*(w+p+5)+3*bits+5) R.2.1.value) ∧
    R.2.2≤binaryReferenceScaledEmissionBudget m p bits w := by
  intro Out
  let g := binaryCoreBisectionIndex p
  let d := binaryTwoPower p
  let M := binaryEncodeRational (m : ℚ)
  let N := binaryEncodeRational (m+1 : ℚ)
  let s := (binaryReferenceShiftExpression ε P.shift M N g.1 d).run
  let unit (q : Fin (referenceChainLength m)) (a : PauliAxis) := binaryEncodeRational (referenceUnitFieldRat m q a)
  let F : BinaryReferenceFieldInputs m := ⟨ε,unit,P.drive,P.controls,s.1⟩
  let R := binaryReferenceChainEmission bits F
  let V := w+p+4
  let W := V+21*(V+1)
  obtain ⟨hgc,hge,hgC⟩ := binaryCoreBisectionIndex_spec p
  have hg : g.1.Canonical ∧ RatFitsBits V g.1.value := ⟨hgc,by
    rw [show g.1.value=_ from hge]
    exact ratFitsBits_mono (by dsimp only [V]; omega) (coreBisectionIndex_bits p)⟩
  have hd : d.Canonical ∧ RatFitsBits V d.value := ⟨binaryTwoPower_canonical p,by
    rw [show d.value=(2:ℚ)^p from binaryTwoPower_exact _]
    exact ratFitsBits_mono (by dsimp only [V]; omega) (ratFitsBits_two_pow _)⟩
  have hCast (k : ℕ) (hk : k≤w) : RatFitsBits V (k : ℚ) :=
    ratFitsBits_natCast _ (hk.trans_lt (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide)
      (by dsimp only [V]; omega)))) (by dsimp only [V]; omega)
  have hWord {r : ℚ} (h : RatFitsBits V r) :
      (binaryEncodeRational r).Canonical ∧ RatFitsBits V (binaryEncodeRational r).value :=
    ⟨binaryEncodeRational_canonical _,(binaryEncodeRational_exact _).symm ▸ h⟩
  have hMv : M.Canonical ∧ RatFitsBits V M.value := hWord (hCast m (by omega))
  have hNv : N.Canonical ∧ RatFitsBits V N.value := hWord (by exact_mod_cast hCast (m+1) hm)
  have hLift {x : BinaryRational} {k l : ℕ} (h : x.Canonical ∧ RatFitsBits k x.value) (hkl : k≤l) :
      x.Canonical ∧ RatFitsBits l x.value := ⟨h.1,ratFitsBits_mono hkl h.2⟩
  have hwV : w≤V := by dsimp only [V]; omega
  have hwW : w≤W := by dsimp only [W,V]; omega
  obtain ⟨hsc,hse,hsv,hsC⟩ := binaryReferenceShiftExpression_spec ε P.shift M N g.1 d V
    (by dsimp only [V]; omega) (hLift hε hwV) (hLift hS hwV) hMv hNv hg hd
  have hsV : s.1.value=ε.value^2*P.shift.value-referenceUnitShiftRat m p := by
    rw [show s.1.value=_ from hse,show M.value=(m:ℚ) from binaryEncodeRational_exact _,
      show N.value=(m+1:ℚ) from binaryEncodeRational_exact _,show g.1.value=_ from hge,
      show d.value=(2:ℚ)^p from binaryTwoPower_exact _]
    rfl
  have hUc (q a) : (unit q a).Canonical ∧ (unit q a).value=referenceUnitFieldRat m q a :=
    ⟨binaryEncodeRational_canonical _,binaryEncodeRational_exact _⟩
  have hUv (q a) : (unit q a).Canonical ∧ RatFitsBits W (unit q a).value :=
    ⟨(hUc q a).1,(hUc q a).2.symm ▸ ratFitsBits_mono (by dsimp only [W,V]; omega) (referenceUnitFieldRat_bits m q a)⟩
  obtain ⟨hRe,hRc,hRs⟩ := binaryReferenceChainEmission_exact bits F hε.1 hsc hUc
    (fun q a => (hD q a).1) (fun q a => (hC q a).1)
  have hRC := binaryReferenceChainEmission_cost bits W F (hLift hε hwW)
    (hLift ⟨hsc,hsv⟩ (Nat.le_add_left ..)) hUv (fun q a => hLift (hD q a) hwW) (fun q a => hLift (hC q a) hwW)
  refine ⟨hRe,⟨hRc,?_,?_⟩,?_⟩
  · exact hRs.trans (congrArg (roundNearestDyadicRat bits) hsV)
  · exact hRs.symm ▸ (roundNearestDyadicRat_width hsv bits :
      RatFitsBits (21*(V+1)+3*bits+5) (roundNearestDyadicRat bits s.1.value))
  · change g.2+s.2+R.2.2+p+30*(m+1)≤binaryReferenceScaledEmissionBudget m p bits w
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hgC hsC) hRC) p) _

end QMA1D
