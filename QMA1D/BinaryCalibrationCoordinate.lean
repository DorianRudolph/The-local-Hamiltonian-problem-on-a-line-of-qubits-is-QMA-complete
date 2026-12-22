import QMA1D.BinaryCalibrationStep
import QMA1D.BinaryCalibrationClamp

/-! One charged dyadic update of a calibration coordinate. -/

namespace QMA1D

def binaryCalibrationCoordinate (bits : ℕ) (r : BinaryRational)
    (F : Fin 9 → Fin 12 → Fin 12 → BinaryRational) (t x : Fin 9 → BinaryRational) (i : Fin 9) : BinaryRational × ℕ :=
  let e := (binaryCalibrationExpression F t x i).run
  let d := binaryDyadicRound bits e.1
  let c := (binaryClampExpression r d.1).run
  (c.1,e.2+d.2+c.2+2)

def binaryCalibrationCoordinateBudget (c w bits : ℕ) : ℕ :=
  let V := 70000*(c+w+1)
  let W := V+2*bits+2
  70000*BinaryRationalExpression.stepBudget V+4*rationalInstructionBudget 2 W+2*bits+8+
    21*BinaryRationalExpression.stepBudget (21*(W+1))+2

theorem binaryCalibrationCoordinate_spec : ∃ c : ℕ, ∀ (p w bits : ℕ) (r : BinaryRational)
    (F : Fin 9 → Fin 12 → Fin 12 → BinaryRational) (t x : Fin 9 → BinaryRational) (i : Fin 9)
    (_hF : ∀ a j k, (F a j k).Canonical ∧ RatFitsBits w (F a j k).value ∧
        (F a j k).value=responseRationalForms (responseSparseRationalGram responseInverseScale p) a j k)
    (_hr : r.Canonical ∧ RatFitsBits w r.value)
    (_ht : ∀ a, (t a).Canonical ∧ RatFitsBits w (t a).value) (_hx : ∀ a, (x a).Canonical ∧ RatFitsBits w (x a).value),
    let R := binaryCalibrationCoordinate bits r F t x i
    R.1.Canonical ∧ R.1.value=clampCoordinate r.value (roundDyadicRat bits
      (responseRationalCalibrationMap p (fun a => (t a).value) (fun a => (x a).value) i)) ∧
      R.2≤binaryCalibrationCoordinateBudget c w bits := by
  obtain ⟨c,hC⟩ := binaryCalibrationExpression_literals
  refine ⟨c,?_⟩
  intro p w bits r F t x i hF hr ht hx R
  let E := binaryCalibrationExpression F t x i
  let e := E.run
  let d := binaryDyadicRound bits e.1
  let C := (binaryClampExpression r d.1).run
  let V := 70000*(c+w+1)
  let W := V+2*bits+2
  have h := hC F t x i (fun a j k => ⟨(hF a j k).1,(hF a j k).2.1⟩) ht hx
  have hSize : E.size≤70000 := binaryCalibrationExpression_size F t x i
  obtain ⟨he,hEq⟩ := E.run_exact (c+w) h
  change e.1.Canonical at he
  change e.1.value=E.value at hEq
  have heBits : RatFitsBits V e.1.value := by
    rw [hEq]
    exact ratFitsBits_mono (Nat.mul_le_mul_right _ hSize) (E.value_bits (c+w) h)
  have heCost : e.2≤70000*BinaryRationalExpression.stepBudget V :=
    (E.run_cost (c+w) V h (Nat.mul_le_mul_right _ hSize)).trans (Nat.mul_le_mul_right _ hSize)
  have hd := binaryDyadicRound_canonical bits e.1 he
  have hdEq := binaryDyadicRound_exact bits e.1 he
  have hdBits : RatFitsBits W d.1.value := by
    change d.1.value=_ at hdEq
    rw [hdEq]
    exact ratFitsBits_roundDyadic heBits bits
  have hdCost : d.2≤4*rationalInstructionBudget 2 W+2*bits+8 := binaryDyadicRound_cost bits V e.1 he heBits
  have hw : w≤W := by dsimp only [W,V]; omega
  obtain ⟨hCl,hClEq,hClCost⟩ := binaryClampExpression_spec r d.1 W ⟨hr.1,ratFitsBits_mono hw hr.2⟩ ⟨hd,hdBits⟩
  refine ⟨hCl,?_,?_⟩
  · rw [show R.1=C.1 from rfl,show C.1.value=_ from hClEq,show d.1.value=_ from hdEq,hEq,
      show E.value=_ from binaryCalibrationExpression_value p F t x i (fun a j k => (hF a j k).2.2)]
  · change C.2≤_ at hClCost
    change e.2+d.2+C.2+2≤_
    unfold binaryCalibrationCoordinateBudget
    change _≤70000*BinaryRationalExpression.stepBudget V+4*rationalInstructionBudget 2 W+2*bits+8+
      21*BinaryRationalExpression.stepBudget (21*(W+1))+2
    omega

end QMA1D
