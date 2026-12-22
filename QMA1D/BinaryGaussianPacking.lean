import QMA1D.BinaryRationalPacking
import QMA1D.BinaryNeumannLoop
import QMA1D.GaussianMatrixPacking

/-! Pack Gaussian-rational matrices into one common binary denominator. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

private def binaryPackingIndices (n m : ℕ) : List (Fin n × Fin m) := List.ofFn (finProdFinEquiv (m := n) (n := m)).symm

private def binaryPackingEntries {n m : ℕ} (X : Matrix (Fin n) (Fin m) BinaryGaussianRat) : List BinaryRational :=
  (binaryPackingIndices n m).flatMap (fun ij => [(X ij.1 ij.2).re,(X ij.1 ij.2).im])

def binaryPackGaussianRect {n m : ℕ} (X : Matrix (Fin n) (Fin m) BinaryGaussianRat) : BinaryNeumannState n m × ℕ :=
  let D := binaryDenominatorProduct (binaryPackingEntries X)
  let ds := D.1.numerator.magnitude
  let N := eagerFiniteMatrix (Matrix.of fun (i : Fin n) (j : Fin m) =>
    let r := binaryClearDenominator ds (X i j).re
    let s := binaryClearDenominator ds (X i j).im
    ((⟨r.1,s.1⟩ : BinaryGaussianInteger),r.2+s.2+2))
  (⟨Matrix.of fun i j => (N i j).1,ds⟩,D.2+∑ i, ∑ j, (N i j).2)

private theorem binaryNumerator_value (q : BinaryRational) (hq : q.Canonical) : q.numerator.value=q.value.num := by
  let a := q.numerator.value
  let b := binaryValueLE q.denominator
  have ha : a.natAbs=binaryValueLE q.numerator.magnitude := by unfold a BinaryInteger.value; split <;> simp
  let Q : ℚ := ⟨a,b,hq.2.2.1.ne',ha.symm ▸ hq.2.2.2⟩
  have he : Q=q.value := by
    change (⟨a,b,_,_⟩ : ℚ)=(a : ℚ)/b
    rw [Rat.mk_eq_divInt,Rat.divInt_eq_div,Int.cast_natCast]
  exact congrArg Rat.num he

def gaussianRectDenominator {n m : ℕ} (X : Matrix (Fin n) (Fin m) GaussianRat) : ℕ :=
  ∏ ij : Fin n × Fin m, (X ij.1 ij.2).re.den*(X ij.1 ij.2).im.den

def gaussianRectNumerator {n m : ℕ} (X : Matrix (Fin n) (Fin m) GaussianRat) : Matrix (Fin n) (Fin m) GaussianInt :=
  let d := gaussianRectDenominator X
  Matrix.of fun i j => ⟨(X i j).re.num*(d/(X i j).re.den : ℕ), (X i j).im.num*(d/(X i j).im.den : ℕ)⟩

private theorem binaryPackingEntries_product {n m : ℕ} (X : Matrix (Fin n) (Fin m) BinaryGaussianRat)
    (h : ∀ i j, (X i j).re.Canonical ∧ (X i j).im.Canonical) :
    ((binaryPackingEntries X).map (fun q => binaryValueLE q.denominator)).prod=
      gaussianRectDenominator (X.map BinaryGaussianRat.value) := by
  let f (z : Fin n × Fin m) := (X z.1 z.2).re.value.den*(X z.1 z.2).im.value.den
  have hList (L : List (Fin n × Fin m)) :
      ((L.flatMap (fun ij => [(X ij.1 ij.2).re,(X ij.1 ij.2).im])).map (fun q => binaryValueLE q.denominator)).prod =
        (L.map f).prod := by
    induction L with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.flatMap_cons,List.map_append,List.prod_append,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,ih]
      rw [← (BinaryRational.canonical_num_den (h hd.1 hd.2).1).2,← (BinaryRational.canonical_num_den (h hd.1 hd.2).2).2]
  unfold binaryPackingEntries gaussianRectDenominator
  rw [hList,binaryPackingIndices,List.map_ofFn,List.prod_ofFn]
  exact Fintype.prod_equiv (finProdFinEquiv (m := n) (n := m)).symm _ _ (fun _ => rfl)

theorem binaryPackGaussianRect_exact {n m : ℕ} (X : Matrix (Fin n) (Fin m) BinaryGaussianRat)
    (h : ∀ i j, (X i j).re.Canonical ∧ (X i j).im.Canonical) :
    let R := (binaryPackGaussianRect X).1
    R.num.map BinaryGaussianInteger.value=gaussianRectNumerator (X.map BinaryGaussianRat.value) ∧
      binaryValueLE R.den=gaussianRectDenominator (X.map BinaryGaussianRat.value) := by
  intro R
  let D := binaryDenominatorProduct (binaryPackingEntries X)
  let X' := X.map BinaryGaussianRat.value
  obtain ⟨hc,he⟩ := binaryDenominatorProduct_exact (binaryPackingEntries X)
  change D.1.Canonical at hc
  change D.1.value=_ at he
  rw [binaryPackingEntries_product X h] at he
  have hd : binaryValueLE R.den=gaussianRectDenominator X' := by
    change binaryValueLE D.1.numerator.magnitude=_
    rw [← (BinaryRational.canonical_num_den hc).1,he]
    simp [X']
  refine ⟨?_,hd⟩
  ext i j : 1
  simp only [R,binaryPackGaussianRect,Matrix.map_apply,Matrix.of_apply,eagerFiniteMatrix_apply,BinaryGaussianInteger.value]
  apply Zsqrtd.ext
  · change (binaryClearDenominator R.den (X i j).re).1.value=_
    rw [binaryClearDenominator_exact _ _ (h i j).1,hd,binaryNumerator_value _ (h i j).1,
      ← (BinaryRational.canonical_num_den (h i j).1).2]
    rfl
  · change (binaryClearDenominator R.den (X i j).im).1.value=_
    rw [binaryClearDenominator_exact _ _ (h i j).2,hd,binaryNumerator_value _ (h i j).2,
      ← (BinaryRational.canonical_num_den (h i j).2).2]
    rfl

private theorem binaryPackingEntries_length {n m : ℕ} (X : Matrix (Fin n) (Fin m) BinaryGaussianRat) :
    (binaryPackingEntries X).length=2*n*m := by
  have h (L : List (Fin n × Fin m)) : (L.flatMap (fun ij => [(X ij.1 ij.2).re,(X ij.1 ij.2).im])).length=2*L.length := by
    induction L with
    | nil => simp
    | cons hd tl ih => simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,List.length_nil]; omega
  simpa only [binaryPackingEntries,binaryPackingIndices,List.length_ofFn,Nat.mul_assoc] using h (binaryPackingIndices n m)

def binaryPackGaussianRectWidth (n m w : ℕ) : ℕ := 1+2*n*m*(w+2)+w

def binaryPackGaussianRectBudget (n m w : ℕ) : ℕ :=
  let V := 1+2*n*m*(w+2)
  let W := binaryPackGaussianRectWidth n m w
  1+2*n*m*(rationalInstructionBudget 0 V+2)+
    n*m*(2*(1+W*(16*W+8)+2+W*(24*W+8)+4)+2)

theorem binaryPackGaussianRect_resources {n m : ℕ} (X : Matrix (Fin n) (Fin m) BinaryGaussianRat)
    (w : ℕ) (h : ∀ i j, (X i j).fits w) :
    let R := binaryPackGaussianRect X
    R.1.den.length≤binaryPackGaussianRectWidth n m w ∧
      (∀ i j, (R.1.num i j).fits (3*binaryPackGaussianRectWidth n m w)) ∧ R.2≤binaryPackGaussianRectBudget n m w := by
  intro R
  let E := binaryPackingEntries X
  let D := binaryDenominatorProduct E
  let V := 1+2*n*m*(w+2)
  let W := binaryPackGaussianRectWidth n m w
  have hL : E.length=2*n*m := binaryPackingEntries_length X
  have hDen (q : BinaryRational) (hq : q∈E) : q.denominator.length≤w := by
    obtain ⟨ij,_,hm⟩ := List.mem_flatMap.mp hq
    rcases (by simpa using hm : q=(X ij.1 ij.2).re ∨ q=(X ij.1 ij.2).im) with rfl|rfl
    · exact (BinaryRational.fits_of_canonical (h _ _).1.1 (h _ _).1.2).2
    · exact (BinaryRational.fits_of_canonical (h _ _).2.1 (h _ _).2.2).2
  have hD := binaryDenominatorProduct_bits E w hDen
  have hDC := binaryDenominatorProduct_cost E w hDen
  rw [hL] at hD hDC
  have hV : V≤W := by unfold V W binaryPackGaussianRectWidth; omega
  have hW : w≤W := by unfold W binaryPackGaussianRectWidth; omega
  have hd : D.1.numerator.magnitude.length≤W := hD.trans hV
  have hRe (i : Fin n) (j : Fin m) : (X i j).re.Canonical ∧ RatFitsBits W (X i j).re.value :=
    ⟨(h i j).1.1,ratFitsBits_mono hW (h i j).1.2⟩
  have hIm (i : Fin n) (j : Fin m) : (X i j).im.Canonical ∧ RatFitsBits W (X i j).im.value :=
    ⟨(h i j).2.1,ratFitsBits_mono hW (h i j).2.2⟩
  refine ⟨hd,?_,?_⟩
  · intro i j
    simp only [R,binaryPackGaussianRect,Matrix.of_apply,eagerFiniteMatrix_apply,BinaryGaussianInteger.fits]
    exact ⟨binaryClearDenominator_bits _ _ W hd (hRe i j).1 (hRe i j).2,
      binaryClearDenominator_bits _ _ W hd (hIm i j).1 (hIm i j).2⟩
  · let Q := 1+W*(16*W+8)+2+W*(24*W+8)+4
    have hC (i : Fin n) (j : Fin m) : (binaryClearDenominator D.1.numerator.magnitude (X i j).re).2+
        (binaryClearDenominator D.1.numerator.magnitude (X i j).im).2+2≤2*Q+2 := by
      have hR := binaryClearDenominator_cost _ _ W hd (hRe i j).1 (hRe i j).2
      have hI := binaryClearDenominator_cost _ _ W hd (hIm i j).1 (hIm i j).2
      change _≤Q at hR hI
      omega
    have hTotal : (∑ i : Fin n, ∑ j : Fin m, ((binaryClearDenominator D.1.numerator.magnitude (X i j).re).2+
        (binaryClearDenominator D.1.numerator.magnitude (X i j).im).2+2))≤n*m*(2*Q+2) :=
      (Finset.sum_le_sum (g := fun _ => ∑ _ : Fin m, (2*Q+2)) (fun i _ => Finset.sum_le_sum (fun j _ => hC i j))).trans_eq
        (by simp [Nat.mul_assoc])
    simp only [R,binaryPackGaussianRect,eagerFiniteMatrix_apply,Matrix.of_apply]
    change D.2+_≤(1+2*n*m*(rationalInstructionBudget 0 V+2))+n*m*(2*Q+2)
    exact Nat.add_le_add hDC hTotal

def binaryPackGaussianMatrix {n : ℕ} (X : Matrix (Fin n) (Fin n) BinaryGaussianRat) : BinaryNeumannState n n × ℕ :=
  binaryPackGaussianRect X

def binaryPackGaussianWidth (n w : ℕ) : ℕ := binaryPackGaussianRectWidth n n w

def binaryPackGaussianBudget (n w : ℕ) : ℕ := binaryPackGaussianRectBudget n n w

theorem binaryPackGaussianMatrix_exact {n : ℕ} (X : Matrix (Fin n) (Fin n) BinaryGaussianRat)
    (h : ∀ i j, (X i j).re.Canonical ∧ (X i j).im.Canonical) :
    let R := (binaryPackGaussianMatrix X).1
    R.num.map BinaryGaussianInteger.value=gaussianMatrixNumerator (X.map BinaryGaussianRat.value) ∧
      binaryValueLE R.den=gaussianMatrixDenominator (X.map BinaryGaussianRat.value) :=
  binaryPackGaussianRect_exact X h

theorem binaryPackGaussianMatrix_resources {n : ℕ} (X : Matrix (Fin n) (Fin n) BinaryGaussianRat)
    (w : ℕ) (h : ∀ i j, (X i j).fits w) :
    let R := binaryPackGaussianMatrix X
    R.1.den.length≤binaryPackGaussianWidth n w ∧
      (∀ i j, (R.1.num i j).fits (3*binaryPackGaussianWidth n w)) ∧ R.2≤binaryPackGaussianBudget n w :=
  binaryPackGaussianRect_resources X w h

end QMA1D
