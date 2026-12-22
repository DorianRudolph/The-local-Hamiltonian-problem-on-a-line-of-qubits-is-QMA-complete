import QMA1D.BinaryGaussianExpressions
import QMA1D.BinaryResponseCalibration
import QMA1D.ResponseSecondOrderBits

/-! Charged computation of the second-order matrix and its Pauli coordinates. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def binaryResponseSecondOrderExpression (G : Matrix (Fin 24) (Fin 24) BinaryGaussianRat)
    (x : Fin 6 → BinaryGaussianRat) (u v : Fin 4) : BinaryGaussianExpression :=
  let e (j k : Fin 6) := ((BinaryGaussianExpression.word (x j)).star.mul
    (BinaryGaussianExpression.word (G (responseGramIndex j u) (responseGramIndex k v)))).mul (BinaryGaussianExpression.word (x k))
  (BinaryGaussianExpression.sumFin (fun j => BinaryGaussianExpression.sumFin (e j))).neg

theorem binaryResponseSecondOrderExpression_spec (G : Matrix (Fin 24) (Fin 24) BinaryGaussianRat)
    (x : Fin 6 → BinaryGaussianRat) (u v : Fin 4) (w : ℕ) (hw : 0<w)
    (hG : ∀ i j, (G i j).fits w) (hX : ∀ i, (x i).fits w) :
    let R := (binaryResponseSecondOrderExpression G x u v).run
    R.1.value=responseRationalSecondOrder (G.map BinaryGaussianRat.value) (fun i => (x i).value) u v ∧
      R.1.fits (986*(w+1)) ∧ R.2≤1972*BinaryRationalExpression.stepBudget (986*(w+1))+2 := by
  intro Out
  let e (j k : Fin 6) := ((BinaryGaussianExpression.word (x j)).star.mul
    (BinaryGaussianExpression.word (G (responseGramIndex j u) (responseGramIndex k v)))).mul (BinaryGaussianExpression.word (x k))
  have hs (j k : Fin 6) : (e j k).sizeBounded 26 := BinaryGaussianExpression.mul_size
    (BinaryGaussianExpression.mul_size (BinaryGaussianExpression.star_size (⟨le_rfl,le_rfl⟩ : (BinaryGaussianExpression.word (x j)).sizeBounded 1))
      (⟨le_rfl,le_rfl⟩ : (BinaryGaussianExpression.word (G (responseGramIndex j u) (responseGramIndex k v))).sizeBounded 1))
    (⟨le_rfl,le_rfl⟩ : (BinaryGaussianExpression.word (x k)).sizeBounded 1)
  have hL (j k : Fin 6) : (e j k).literalsBounded w := BinaryGaussianExpression.mul_literals
    (BinaryGaussianExpression.mul_literals (BinaryGaussianExpression.star_literals (BinaryGaussianExpression.word_literals (hX j)))
      (BinaryGaussianExpression.word_literals (hG _ _))) (BinaryGaussianExpression.word_literals (hX k))
  have hS : (binaryResponseSecondOrderExpression G x u v).sizeBounded 986 := BinaryGaussianExpression.neg_size
    (BinaryGaussianExpression.sumFin_size _ (fun j => BinaryGaussianExpression.sumFin_size _ (hs j)))
  have hB : (binaryResponseSecondOrderExpression G x u v).literalsBounded w := BinaryGaussianExpression.neg_literals
    (BinaryGaussianExpression.sumFin_literals _ hw (fun j => BinaryGaussianExpression.sumFin_literals _ hw (hL j)))
  obtain ⟨he,hW,hC⟩ := (binaryResponseSecondOrderExpression G x u v).run_spec w 986 hB hS
  exact ⟨he.trans (by simp [binaryResponseSecondOrderExpression,BinaryGaussianExpression.sumFin_value,responseRationalSecondOrder]),hW,hC⟩

def binaryResponseSecondOrder (G : Matrix (Fin 24) (Fin 24) BinaryGaussianRat) (x : Fin 6 → BinaryGaussianRat) :
    Matrix (Fin 4) (Fin 4) BinaryGaussianRat × ℕ :=
  let E := eagerFiniteMatrix (Matrix.of fun u v => (binaryResponseSecondOrderExpression G x u v).run)
  (Matrix.of fun u v => (E u v).1,(∑ u, ∑ v, (E u v).2)+1)

theorem binaryResponseSecondOrder_spec (G : Matrix (Fin 24) (Fin 24) BinaryGaussianRat) (x : Fin 6 → BinaryGaussianRat)
    (w : ℕ) (hw : 0<w) (hG : ∀ i j, (G i j).fits w) (hX : ∀ i, (x i).fits w) :
    let R := binaryResponseSecondOrder G x
    R.1.map BinaryGaussianRat.value=responseRationalSecondOrder (G.map BinaryGaussianRat.value) (fun i => (x i).value) ∧
      (∀ u v, (R.1 u v).fits (986*(w+1))) ∧ R.2≤16*(1972*BinaryRationalExpression.stepBudget (986*(w+1))+2)+1 := by
  intro R
  have h (u v : Fin 4) := binaryResponseSecondOrderExpression_spec G x u v w hw hG hX
  refine ⟨?_,fun u v => ?_,?_⟩
  · ext u v : 1
    simpa only [R,binaryResponseSecondOrder,eagerFiniteMatrix_apply,Matrix.of_apply,Matrix.map_apply] using (h u v).1
  · simpa only [R,binaryResponseSecondOrder,eagerFiniteMatrix_apply,Matrix.of_apply] using (h u v).2.1
  · simp only [R,binaryResponseSecondOrder,eagerFiniteMatrix_apply,Matrix.of_apply]
    apply Nat.add_le_add_right
    calc
      _ ≤ ∑ _ : Fin 4, ∑ _ : Fin 4, (1972*BinaryRationalExpression.stepBudget (986*(w+1))+2) :=
        Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v _ => (h u v).2.2))
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Nat.mul_assoc]
        rfl

def binaryResponsePauliCoordinateExpression (A : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (a : ResponsePauliPair) :
    BinaryRationalExpression :=
  let T (i : Fin 16) :=
    let p : Fin 4 × Fin 4 := finProdFinEquiv.symm i
    (BinaryGaussianExpression.constant (gaussianIntRat (responseByproductPauliProductInteger a p.1 p.2))).mul
      (BinaryGaussianExpression.word (A p.2 p.1))
  (BinaryGaussianExpression.sumFin T).re.div (BinaryRationalExpression.inputConstant 4)

theorem binaryResponsePauliCoordinateExpression_value (A : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (a : ResponsePauliPair) :
    (binaryResponsePauliCoordinateExpression A a).value=responseRationalPauliCoordinate (A.map BinaryGaussianRat.value) a := by
  let T (p : Fin 4 × Fin 4) := (BinaryGaussianExpression.constant (gaussianIntRat (responseByproductPauliProductInteger a p.1 p.2))).mul
    (BinaryGaussianExpression.word (A p.2 p.1))
  have h := BinaryGaussianExpression.sumFin_value (fun i : Fin 16 => T (finProdFinEquiv.symm i))
  have hSum := Fintype.sum_equiv (finProdFinEquiv (m := 4) (n := 4)).symm
    (fun i => (T (finProdFinEquiv.symm i)).value) (fun i => (T i).value) (fun _ => rfl)
  rw [hSum] at h
  rw [binaryResponsePauliCoordinateExpression,BinaryRationalExpression.div_value,BinaryRationalExpression.inputConstant_value]
  change ((BinaryGaussianExpression.sumFin (fun i : Fin 16 => T (finProdFinEquiv.symm i))).value).re/4=_
  rw [h]
  simp [T,responseRationalPauliCoordinate]

theorem binaryResponsePauliCoordinateExpression_spec : ∃ c : ℕ, ∀ (A : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (a : ResponsePauliPair)
    (w : ℕ), (∀ i j, (A i j).fits w) →
    let R := (binaryResponsePauliCoordinateExpression A a).run
    R.1.Canonical ∧ R.1.value=responseRationalPauliCoordinate (A.map BinaryGaussianRat.value) a ∧
      RatFitsBits (148*(w+c+1)) R.1.value ∧ R.2≤148*BinaryRationalExpression.stepBudget (148*(w+c+1)) := by
  obtain ⟨c,hC⟩ := finiteGaussianEntryBits (fun ij : ResponsePauliPair × Fin 4 × Fin 4 =>
    gaussianIntRat (responseByproductPauliProductInteger ij.1 ij.2.1 ij.2.2))
  refine ⟨c+3,?_⟩
  intro A a w hA R
  let W := w+(c+3)
  let T (i : Fin 16) :=
    let p : Fin 4 × Fin 4 := finProdFinEquiv.symm i
    (BinaryGaussianExpression.constant (gaussianIntRat (responseByproductPauliProductInteger a p.1 p.2))).mul
      (BinaryGaussianExpression.word (A p.2 p.1))
  have hT (i : Fin 16) : (T i).literalsBounded W := BinaryGaussianExpression.mul_literals
    (BinaryGaussianExpression.constant_literals ((hC (a,(finProdFinEquiv.symm i : Fin 4 × Fin 4).1,(finProdFinEquiv.symm i : Fin 4 × Fin 4).2)).mono
      (by dsimp only [W]; omega)))
    (BinaryGaussianExpression.word_literals (BinaryGaussianRat.fits_mono (hA _ _) (by dsimp only [W]; omega)))
  have hL : (binaryResponsePauliCoordinateExpression A a).literalsBounded W :=
    ⟨(BinaryGaussianExpression.sumFin_literals T (by dsimp only [W]; omega) hT).1,
      BinaryRationalExpression.inputConstant_bound _ _ (ratFitsBits_mono (by dsimp only [W]; omega) (by norm_num [RatFitsBits] : RatFitsBits 3 (4:ℚ)))⟩
  have hS (i : Fin 16) : (T i).sizeBounded 8 := BinaryGaussianExpression.mul_size (s := 1) (t := 1) ⟨le_rfl,le_rfl⟩ ⟨le_rfl,le_rfl⟩
  have hSize : (binaryResponsePauliCoordinateExpression A a).size≤148 := by
    have h := (BinaryGaussianExpression.sumFin_size T hS).1
    change (BinaryGaussianExpression.sumFin T).re.size+1+2≤148
    exact Nat.add_le_add_right (Nat.add_le_add_right h 1) 2
  obtain ⟨hCan,he,hB,hCost⟩ := (binaryResponsePauliCoordinateExpression A a).run_spec W 148 hL hSize
  refine ⟨hCan,he.trans (binaryResponsePauliCoordinateExpression_value A a),?_,?_⟩
  · exact hB
  · exact hCost

end QMA1D
