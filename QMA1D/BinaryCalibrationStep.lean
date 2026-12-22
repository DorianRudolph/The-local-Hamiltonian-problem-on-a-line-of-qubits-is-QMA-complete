import QMA1D.BinaryExpressionSums
import QMA1D.ResponseCalibrationWidths

/-! Fixed arithmetic expressions implement each coordinate of the rational chart update. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000

def binaryChartPointExpression (x : Fin 9 → BinaryRational) (j : Fin 12) : BinaryRationalExpression :=
  (inputConstant ((responseCenterNumerator j : ℚ)/2^24)).add
    (sumFin (fun k : Fin 9 => if responseFree k=j then word (x k) else inputConstant 0))

theorem binaryChartPointExpression_value (x : Fin 9 → BinaryRational) (j : Fin 12) :
    (binaryChartPointExpression x j).value=responseRationalChartPoint (fun k => (x k).value) j := by
  simp only [binaryChartPointExpression,add_value,inputConstant_value,sumFin_value,responseRationalChartPoint]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp

theorem binaryChartPointExpression_size (x : Fin 9 → BinaryRational) (j : Fin 12) :
    (binaryChartPointExpression x j).size≤21 := by
  have h := sumFin_size_le (fun k : Fin 9 => if responseFree k=j then word (x k) else inputConstant 0) 1
    (fun k => by split_ifs <;> exact le_rfl)
  change 1+(sumFin (fun k : Fin 9 => if responseFree k=j then word (x k) else inputConstant 0)).size+1≤21
  omega

def binaryCalibrationExpression (F : Fin 9 → Fin 12 → Fin 12 → BinaryRational) (t x : Fin 9 → BinaryRational)
    (i : Fin 9) : BinaryRationalExpression :=
  let z := binaryChartPointExpression x
  let d (a : Fin 9) := (word (t a)).sub (sumFin fun j => sumFin fun k => (word (F a j k)).mul ((z j).mul (z k)))
  (word (x i)).add (sumFin fun a => (inputConstant (responseRationalChartInverse i a)).mul (d a))

theorem binaryCalibrationExpression_value (p : ℕ) (F : Fin 9 → Fin 12 → Fin 12 → BinaryRational)
    (t x : Fin 9 → BinaryRational) (i : Fin 9)
    (hF : ∀ a j k, (F a j k).value=responseRationalForms (responseSparseRationalGram responseInverseScale p) a j k) :
    (binaryCalibrationExpression F t x i).value=responseRationalCalibrationMap p (fun a => (t a).value) (fun a => (x a).value) i := by
  simp only [binaryCalibrationExpression,add_value,mul_value,sub_value,sumFin_value,inputConstant_value,word_value,
    binaryChartPointExpression_value,responseRationalCalibrationMap,eagerFiniteVector_eq,hF]

theorem binaryCalibrationExpression_size (F : Fin 9 → Fin 12 → Fin 12 → BinaryRational) (t x : Fin 9 → BinaryRational)
    (i : Fin 9) : (binaryCalibrationExpression F t x i).size≤70000 := by
  let z := binaryChartPointExpression x
  let S (a : Fin 9) (j : Fin 12) := sumFin fun k => (word (F a j k)).mul ((z j).mul (z k))
  let d (a : Fin 9) := (word (t a)).sub (sumFin (S a))
  have hZ (j : Fin 12) : (z j).size≤21 := binaryChartPointExpression_size x j
  have hS (a : Fin 9) (j : Fin 12) : (S a j).size≤553 :=
    sumFin_size_le _ 45 (fun k => by change 1+((z j).size+(z k).size+1)+1≤45; have := hZ j; have := hZ k; omega)
  have hD (a : Fin 9) : (d a).size≤6652 := by
    have h := sumFin_size_le (S a) 553 (hS a)
    change 1+((sumFin (S a)).size+1)+1≤6652
    omega
  have hT := sumFin_size_le (fun a : Fin 9 => (inputConstant (responseRationalChartInverse i a)).mul (d a)) 6654
    (fun a => by change 1+(d a).size+1≤6654; have := hD a; omega)
  change 1+(sumFin (fun a : Fin 9 => (inputConstant (responseRationalChartInverse i a)).mul (d a))).size+1≤70000
  omega

theorem binaryCalibrationExpression_literals : ∃ c : ℕ, ∀ {w : ℕ}
    (F : Fin 9 → Fin 12 → Fin 12 → BinaryRational) (t x : Fin 9 → BinaryRational) (i : Fin 9),
    (∀ a j k, (F a j k).Canonical ∧ RatFitsBits w (F a j k).value) →
    (∀ a, (t a).Canonical ∧ RatFitsBits w (t a).value) → (∀ a, (x a).Canonical ∧ RatFitsBits w (x a).value) →
    (binaryCalibrationExpression F t x i).literalsBounded (c+w) := by
  obtain ⟨c,hC⟩ := finiteRatEntryBits (fun j : Fin 12 => (responseCenterNumerator j : ℚ)/2^24)
  obtain ⟨d,hD⟩ := finiteRatEntryBits (fun u : Fin 9 × Fin 9 => responseRationalChartInverse u.1 u.2)
  refine ⟨c+d+1,?_⟩
  intro w F t x i hF ht hx
  let W := c+d+1+w
  have hW : 0<W := by dsimp only [W]; omega
  have hLift {q : BinaryRational} (h : q.Canonical ∧ RatFitsBits w q.value) : (word q).literalsBounded W :=
    ⟨h.1,ratFitsBits_mono (Nat.le_add_left ..) h.2⟩
  have hZ (j : Fin 12) : (binaryChartPointExpression x j).literalsBounded W := by
    refine ⟨inputConstant_bound _ _ (ratFitsBits_mono (by dsimp only [W]; omega) (hC j)),sumFin_bounded _ W hW ?_⟩
    intro a
    split_ifs
    · exact hLift (hx a)
    · exact inputConstant_bound 0 W (ratFitsBits_mono hW (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ)))
  refine ⟨hLift (hx i),sumFin_bounded _ W hW ?_⟩
  intro a
  refine ⟨inputConstant_bound _ _ (ratFitsBits_mono (by dsimp only [W]; omega) (hD (i,a))),
    hLift (ht a),sumFin_bounded _ W hW (fun j => sumFin_bounded _ W hW (fun k => ⟨hLift (hF a j k),hZ j,hZ k⟩))⟩

theorem binaryCalibrationExpression_spec : ∃ c : ℕ, ∀ (p w : ℕ)
    (F : Fin 9 → Fin 12 → Fin 12 → BinaryRational) (t x : Fin 9 → BinaryRational) (i : Fin 9)
    (_hF : ∀ a j k, (F a j k).Canonical ∧ RatFitsBits w (F a j k).value ∧
        (F a j k).value=responseRationalForms (responseSparseRationalGram responseInverseScale p) a j k)
    (_ht : ∀ a, (t a).Canonical ∧ RatFitsBits w (t a).value) (_hx : ∀ a, (x a).Canonical ∧ RatFitsBits w (x a).value),
    let R := (binaryCalibrationExpression F t x i).run
    R.1.Canonical ∧ R.1.value=responseRationalCalibrationMap p (fun a => (t a).value) (fun a => (x a).value) i ∧
      R.2≤70000*stepBudget (70000*(c+w+1)) := by
  obtain ⟨c,hC⟩ := binaryCalibrationExpression_literals
  refine ⟨c,?_⟩
  intro p w F t x i hF ht hx R
  let E := binaryCalibrationExpression F t x i
  have h := hC F t x i (fun a j k => ⟨(hF a j k).1,(hF a j k).2.1⟩) ht hx
  have hSize : E.size≤70000 := binaryCalibrationExpression_size F t x i
  obtain ⟨hc,he⟩ := E.run_exact (c+w) h
  have ht := E.run_cost (c+w) (70000*(c+w+1)) h (Nat.mul_le_mul_right _ hSize)
  exact ⟨hc,he.trans (binaryCalibrationExpression_value p F t x i (fun a j k => (hF a j k).2.2)),
    ht.trans (Nat.mul_le_mul_right _ hSize)⟩

end QMA1D
