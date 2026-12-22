import QMA1D.BinaryGaussianRationalMatrix
import QMA1D.BinaryGaussianEncoding
import QMA1D.BinaryNeumannLoop
import QMA1D.RationalTotalBits

/-! Charged conversion of packed integer numerators into reduced rational entries. -/

namespace QMA1D

open BinaryRationalExpression

def binaryIntegerRat (z : BinaryInteger) : BinaryRational :=
  ⟨⟨z.negative,binaryCanonicalWord z.magnitude⟩,[true]⟩

theorem binaryIntegerRat_canonical (z : BinaryInteger) : (binaryIntegerRat z).Canonical := by
  refine ⟨binaryCanonicalWord_idempotent _,?_,?_,?_⟩
  · change binaryCanonicalWord [true]=[true]; decide
  · change 0<binaryValueLE [true]; decide
  · change Nat.Coprime _ 1; simp

@[simp] theorem binaryIntegerRat_value (z : BinaryInteger) : (binaryIntegerRat z).value=(z.value : ℚ) := by
  cases h : z.negative <;> simp [binaryIntegerRat,BinaryRational.value,BinaryInteger.value,h,binaryValueLE,binaryCanonicalWord_value]

theorem binaryIntegerRat_bits (z : BinaryInteger) (w : ℕ) (h : z.magnitude.length≤w) :
    RatFitsBits (w+1) (binaryIntegerRat z).value := by
  rw [binaryIntegerRat_value]
  apply ratFitsBits_intCast _ _ (by omega)
  have he : z.value.natAbs=binaryValueLE z.magnitude := by unfold BinaryInteger.value; split <;> simp
  rw [he]
  exact (binaryValueLE_lt_radix z.magnitude).trans_le (Nat.pow_le_pow_right (by decide) (h.trans (Nat.le_succ w)))

def binaryScaleGaussianInteger (scale : BinaryRational) (z : BinaryGaussianInteger) : BinaryGaussianRat × ℕ :=
  let r := scale.multiply (binaryIntegerRat z.re)
  let i := scale.multiply (binaryIntegerRat z.im)
  (⟨r.1,i.1⟩,r.2+i.2+z.re.magnitude.length+z.im.magnitude.length+4)

theorem binaryScaleGaussianInteger_exact (scale : BinaryRational) (z : BinaryGaussianInteger) (h : scale.Canonical) :
    let R := (binaryScaleGaussianInteger scale z).1
    R.re.Canonical ∧ R.im.Canonical ∧ R.value=gaussianRatScale scale.value (gaussianIntRat z.value) := by
  let r := binaryIntegerRat z.re
  let i := binaryIntegerRat z.im
  have hr := binaryIntegerRat_canonical z.re
  have hi := binaryIntegerRat_canonical z.im
  refine ⟨BinaryRational.multiply_canonical h hr,BinaryRational.multiply_canonical h hi,?_⟩
  apply QuadraticAlgebra.ext
  · change (scale.multiply r).1.value=_
    rw [scale.multiply_exact _ h.2.2.1 hr.2.2.1]
    simp [r,binaryIntegerRat_value,gaussianRatScale,BinaryGaussianInteger.value,gaussianIntRat]
  · change (scale.multiply i).1.value=_
    rw [scale.multiply_exact _ h.2.2.1 hi.2.2.1]
    simp [i,binaryIntegerRat_value,gaussianRatScale,BinaryGaussianInteger.value,gaussianIntRat]

theorem binaryScaleGaussianInteger_cost (scale : BinaryRational) (z : BinaryGaussianInteger) (w v : ℕ)
    (h : scale.Canonical ∧ RatFitsBits v scale.value) (hz : z.fits w) :
    (binaryScaleGaussianInteger scale z).2≤2*rationalInstructionBudget 0 (w+v+1)+2*w+4 := by
  let W := w+v+1
  have hr := binaryIntegerRat_canonical z.re
  have hi := binaryIntegerRat_canonical z.im
  have hR := binaryIntegerRat_bits z.re w hz.1
  have hI := binaryIntegerRat_bits z.im w hz.2
  have hS := BinaryRational.fits_of_canonical h.1 (ratFitsBits_mono (q := W) (by dsimp only [W]; omega) h.2)
  have hrCost := BinaryRationalFoldOp.applyBinary_cost .product W hS (BinaryRational.fits_of_canonical hr (ratFitsBits_mono (by dsimp only [W]; omega) hR))
  have hiCost := BinaryRationalFoldOp.applyBinary_cost .product W hS (BinaryRational.fits_of_canonical hi (ratFitsBits_mono (by dsimp only [W]; omega) hI))
  change (scale.multiply (binaryIntegerRat z.re)).2≤_ at hrCost
  change (scale.multiply (binaryIntegerRat z.im)).2≤_ at hiCost
  change (scale.multiply (binaryIntegerRat z.re)).2+(scale.multiply (binaryIntegerRat z.im)).2+z.re.magnitude.length+z.im.magnitude.length+4≤
    2*rationalInstructionBudget 0 W+2*w+4
  obtain ⟨hrLen,hiLen⟩ := hz
  omega

def binaryPackedMatrixRational {n m : ℕ} (scale : BinaryRational) (S : BinaryNeumannState n m) :
    Matrix (Fin n) (Fin m) BinaryGaussianRat × ℕ :=
  let e := ((word scale).div (word (binaryIntegerRat ⟨false,S.den⟩))).run
  let R := eagerFiniteMatrix (Matrix.of fun (i : Fin n) (j : Fin m) => binaryScaleGaussianInteger e.1 (S.num i j))
  (Matrix.of fun i j => (R i j).1,e.2+(∑ i, ∑ j, (R i j).2)+S.den.length+3)

private theorem binaryPackedFactor_exact {n m : ℕ} (scale : BinaryRational) (S : BinaryNeumannState n m) (h : scale.Canonical) :
    let e := ((word scale).div (word (binaryIntegerRat ⟨false,S.den⟩))).run
    e.1.Canonical ∧ e.1.value=scale.value/(binaryValueLE S.den : ℚ) := by
  let d : BinaryInteger := ⟨false,S.den⟩
  let E := (word scale).div (word (binaryIntegerRat d))
  obtain ⟨w,hw⟩ := finiteRatEntryBits (fun _ : Unit => scale.value)
  let W := w+S.den.length+1
  have hL : E.literalsBounded W := ⟨⟨h,ratFitsBits_mono (by dsimp only [W]; omega) (hw ())⟩,
    binaryIntegerRat_canonical d,ratFitsBits_mono (by dsimp only [W]; omega) (binaryIntegerRat_bits d S.den.length le_rfl)⟩
  obtain ⟨hc,he⟩ := E.run_exact W hL
  exact ⟨hc,he.trans (by simp [E,d,BinaryInteger.value])⟩

theorem binaryPackedMatrixRational_exact {n m : ℕ} (scale : BinaryRational) (S : BinaryNeumannState n m) (h : scale.Canonical) :
    let R := (binaryPackedMatrixRational scale S).1
    (∀ i j, (R i j).re.Canonical ∧ (R i j).im.Canonical) ∧
      R.map BinaryGaussianRat.value=(S.num.map BinaryGaussianInteger.value).map
        (gaussianRatScale (scale.value/(binaryValueLE S.den : ℚ)) ∘ gaussianIntRat) := by
  intro R
  let e := ((word scale).div (word (binaryIntegerRat ⟨false,S.den⟩))).run
  obtain ⟨hc,he⟩ := binaryPackedFactor_exact scale S h
  change e.1.value=_ at he
  have hR (i : Fin n) (j : Fin m) := binaryScaleGaussianInteger_exact e.1 (S.num i j) hc
  refine ⟨fun i j => ?_,?_⟩
  · simpa only [R,binaryPackedMatrixRational,Matrix.of_apply,eagerFiniteMatrix_apply] using
      And.intro (hR i j).1 (hR i j).2.1
  ext i j : 1
  simp only [R,binaryPackedMatrixRational,Matrix.map_apply,Matrix.of_apply,eagerFiniteMatrix_apply,Function.comp_apply]
  change (binaryScaleGaussianInteger e.1 (S.num i j)).1.value=_
  rw [(hR i j).2.2,he]

theorem binaryPackedMatrixRational_bits {n m : ℕ} (scale : BinaryRational) (S : BinaryNeumannState n m) (w v : ℕ)
    (hScale : scale.Canonical ∧ RatFitsBits v scale.value) (hd : S.den.length≤w) (hS : ∀ i j, (S.num i j).fits w) (i j) :
    ((binaryPackedMatrixRational scale S).1 i j).fits (v+2*w+2) := by
  let d : BinaryInteger := ⟨false,S.den⟩
  let E := (word scale).div (word (binaryIntegerRat d))
  obtain ⟨hc,he⟩ := binaryPackedFactor_exact scale S hScale.1
  change E.run.1.Canonical at hc
  change E.run.1.value=_ at he
  have hD : RatFitsBits (w+1) (binaryValueLE S.den : ℚ) := by
    have h := binaryIntegerRat_bits d w hd
    simpa only [binaryIntegerRat_value,d,BinaryInteger.value,Bool.false_eq_true,ite_false,Int.cast_natCast] using h
  have hf : RatFitsBits (v+(w+1)) E.run.1.value := by rw [he]; exact ratFitsBits_div_total hScale.2 hD
  let z := S.num i j
  let q := E.run.1
  have hRe := binaryIntegerRat_bits z.re w (hS i j).1
  have hIm := binaryIntegerRat_bits z.im w (hS i j).2
  have hRC := binaryIntegerRat_canonical z.re
  have hIC := binaryIntegerRat_canonical z.im
  have hRV := q.multiply_exact (binaryIntegerRat z.re) hc.2.2.1 hRC.2.2.1
  have hIV := q.multiply_exact (binaryIntegerRat z.im) hc.2.2.1 hIC.2.2.1
  simp only [binaryPackedMatrixRational,eagerFiniteMatrix_apply,Matrix.of_apply]
  change ((q.multiply (binaryIntegerRat z.re)).1.Canonical ∧ RatFitsBits _ (q.multiply (binaryIntegerRat z.re)).1.value) ∧
    ((q.multiply (binaryIntegerRat z.im)).1.Canonical ∧ RatFitsBits _ (q.multiply (binaryIntegerRat z.im)).1.value)
  refine ⟨⟨BinaryRational.multiply_canonical hc hRC,?_⟩,⟨BinaryRational.multiply_canonical hc hIC,?_⟩⟩
  · rw [hRV]
    exact ratFitsBits_mono (by omega) (ratFitsBits_mul hf hRe)
  · rw [hIV]
    exact ratFitsBits_mono (by omega) (ratFitsBits_mul hf hIm)

def binaryPackedMatrixRationalBudget (n m w v : ℕ) : ℕ :=
  let W := w+v+1
  let s := 4*(W+1)
  4*stepBudget s+n*m*(2*rationalInstructionBudget 0 (w+s+1)+2*w+4)+w+3

theorem binaryPackedMatrixRational_cost {n m : ℕ} (scale : BinaryRational) (S : BinaryNeumannState n m) (w v : ℕ)
    (hScale : scale.Canonical ∧ RatFitsBits v scale.value) (hd : S.den.length≤w) (hS : ∀ i j, (S.num i j).fits w) :
    (binaryPackedMatrixRational scale S).2≤binaryPackedMatrixRationalBudget n m w v := by
  let W := w+v+1
  let s := 4*(W+1)
  let den : BinaryInteger := ⟨false,S.den⟩
  let E := (word scale).div (word (binaryIntegerRat den))
  have hL : E.literalsBounded W := ⟨⟨hScale.1,ratFitsBits_mono (by dsimp only [W]; omega) hScale.2⟩,
    binaryIntegerRat_canonical den,ratFitsBits_mono (by dsimp only [W]; omega) (binaryIntegerRat_bits den w hd)⟩
  have hC := E.run_cost W s hL le_rfl
  obtain ⟨hc,he⟩ := E.run_exact W hL
  have hV : RatFitsBits s E.run.1.value := by rw [he]; exact E.value_bits W hL
  let Q := 2*rationalInstructionBudget 0 (w+s+1)+2*w+4
  have hTerm (i : Fin n) (j : Fin m) : (binaryScaleGaussianInteger E.run.1 (S.num i j)).2≤Q :=
    binaryScaleGaussianInteger_cost E.run.1 (S.num i j) w s ⟨hc,hV⟩ (hS i j)
  have hTotal : (∑ i : Fin n, ∑ j : Fin m, (binaryScaleGaussianInteger E.run.1 (S.num i j)).2)≤n*m*Q := by
    calc
      _ ≤ ∑ _ : Fin n, ∑ _ : Fin m, Q := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hTerm i j))
      _ = _ := by simp [Nat.mul_assoc]
  simp only [binaryPackedMatrixRational,eagerFiniteMatrix_apply,Matrix.of_apply]
  change E.run.2+(∑ i : Fin n, ∑ j : Fin m, (binaryScaleGaussianInteger E.run.1 (S.num i j)).2)+S.den.length+3≤_
  change _≤4*stepBudget s+n*m*Q+w+3
  change E.run.2≤4*stepBudget s at hC
  omega

end QMA1D
