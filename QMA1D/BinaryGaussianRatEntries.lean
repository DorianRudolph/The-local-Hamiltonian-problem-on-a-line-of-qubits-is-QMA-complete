import QMA1D.BinaryGaussianRationalMatrix

/-! Charged scalar operations on the entries of Gaussian-rational matrices. -/

namespace QMA1D

def BinaryGaussianRat.neg (z : BinaryGaussianRat) : BinaryGaussianRat := ⟨z.re.negate,z.im.negate⟩
def BinaryGaussianRat.star (z : BinaryGaussianRat) : BinaryGaussianRat := ⟨z.re,z.im.negate⟩

@[simp] theorem BinaryGaussianRat.neg_value (z : BinaryGaussianRat) : z.neg.value=-z.value := by
  apply QuadraticAlgebra.ext <;> simp [neg,value,BinaryRational.negate_exact]

@[simp] theorem BinaryGaussianRat.star_value (z : BinaryGaussianRat) : z.star.value=Star.star z.value := by
  apply QuadraticAlgebra.ext <;> simp [BinaryGaussianRat.star,value,BinaryRational.negate_exact]

theorem BinaryGaussianRat.fits_mono {z : BinaryGaussianRat} {p q : ℕ} (h : z.fits p) (hW : p≤q) : z.fits q :=
  ⟨⟨h.1.1,ratFitsBits_mono hW h.1.2⟩,⟨h.2.1,ratFitsBits_mono hW h.2.2⟩⟩

theorem BinaryGaussianRat.value_fits {z : BinaryGaussianRat} {w : ℕ} (h : z.fits w) : GaussianRatFitsBits w z.value :=
  ⟨h.1.2,h.2.2⟩

theorem BinaryGaussianRat.fits_of_value {z : BinaryGaussianRat} {w : ℕ}
    (h : z.re.Canonical ∧ z.im.Canonical) (hW : GaussianRatFitsBits w z.value) : z.fits w :=
  ⟨⟨h.1,hW.1⟩,⟨h.2,hW.2⟩⟩

def binaryEncodeGaussianRat (z : GaussianRat) : BinaryGaussianRat := ⟨binaryEncodeRational z.re,binaryEncodeRational z.im⟩

@[simp] theorem binaryEncodeGaussianRat_value (z : GaussianRat) : (binaryEncodeGaussianRat z).value=z :=
  QuadraticAlgebra.ext (binaryEncodeRational_exact _) (binaryEncodeRational_exact _)

theorem binaryEncodeGaussianRat_fits {z : GaussianRat} {w : ℕ} (h : GaussianRatFitsBits w z) : (binaryEncodeGaussianRat z).fits w :=
  BinaryGaussianRat.fits_of_value ⟨binaryEncodeRational_canonical _,binaryEncodeRational_canonical _⟩ (by rwa [binaryEncodeGaussianRat_value])

theorem BinaryGaussianRat.neg_fits {z : BinaryGaussianRat} {w : ℕ} (h : z.fits w) : z.neg.fits w := by
  refine ⟨⟨BinaryRational.negate_canonical h.1.1,?_⟩,⟨BinaryRational.negate_canonical h.2.1,?_⟩⟩
  · exact (z.re.negate_exact.symm ▸ ratFitsBits_neg h.1.2)
  · exact (z.im.negate_exact.symm ▸ ratFitsBits_neg h.2.2)

theorem BinaryGaussianRat.star_fits {z : BinaryGaussianRat} {w : ℕ} (h : z.fits w) : z.star.fits w := by
  exact ⟨h.1,⟨BinaryRational.negate_canonical h.2.1,z.im.negate_exact.symm ▸ ratFitsBits_neg h.2.2⟩⟩

def BinaryGaussianRat.add (z y : BinaryGaussianRat) : BinaryGaussianRat × ℕ :=
  let r := z.re.add y.re
  let i := z.im.add y.im
  (⟨r.1,i.1⟩,r.2+i.2+2)

theorem BinaryGaussianRat.add_spec (z y : BinaryGaussianRat) (p q : ℕ) (hz : z.fits p) (hy : y.fits q) :
    (z.add y).1.value=z.value+y.value ∧ (z.add y).1.fits (p+q+1) := by
  have hr := z.re.add_exact y.re hz.1.1.2.2.1 hy.1.1.2.2.1
  have hi := z.im.add_exact y.im hz.2.1.2.2.1 hy.2.1.2.2.1
  refine ⟨QuadraticAlgebra.ext hr hi,⟨⟨BinaryRational.add_canonical hz.1.1 hy.1.1,?_⟩,
    ⟨BinaryRational.add_canonical hz.2.1 hy.2.1,?_⟩⟩⟩
  · exact (hr.symm ▸ ratFitsBits_add hz.1.2 hy.1.2)
  · exact (hi.symm ▸ ratFitsBits_add hz.2.2 hy.2.2)

theorem BinaryGaussianRat.add_cost (z y : BinaryGaussianRat) (w : ℕ) (hz : z.fits w) (hy : y.fits w) :
    (z.add y).2≤2*rationalInstructionBudget 0 w+2 := by
  have hr := BinaryRationalFoldOp.applyBinary_cost .sum w (BinaryRational.fits_of_canonical hz.1.1 hz.1.2)
    (BinaryRational.fits_of_canonical hy.1.1 hy.1.2)
  have hi := BinaryRationalFoldOp.applyBinary_cost .sum w (BinaryRational.fits_of_canonical hz.2.1 hz.2.2)
    (BinaryRational.fits_of_canonical hy.2.1 hy.2.2)
  change (z.re.add y.re).2≤_ at hr
  change (z.im.add y.im).2≤_ at hi
  change (z.re.add y.re).2+(z.im.add y.im).2+2≤_
  omega

def BinaryGaussianRat.scale (q : BinaryRational) (z : BinaryGaussianRat) : BinaryGaussianRat × ℕ :=
  let r := q.multiply z.re
  let i := q.multiply z.im
  (⟨r.1,i.1⟩,r.2+i.2+2)

theorem BinaryGaussianRat.scale_spec (q : BinaryRational) (z : BinaryGaussianRat) (p w : ℕ)
    (hq : q.Canonical ∧ RatFitsBits p q.value) (hz : z.fits w) :
    (z.scale q).1.value=gaussianRatScale q.value z.value ∧ (z.scale q).1.fits (p+w) := by
  have hr := q.multiply_exact z.re hq.1.2.2.1 hz.1.1.2.2.1
  have hi := q.multiply_exact z.im hq.1.2.2.1 hz.2.1.2.2.1
  refine ⟨QuadraticAlgebra.ext hr hi,⟨⟨BinaryRational.multiply_canonical hq.1 hz.1.1,?_⟩,
    ⟨BinaryRational.multiply_canonical hq.1 hz.2.1,?_⟩⟩⟩
  · exact (hr.symm ▸ ratFitsBits_mul hq.2 hz.1.2)
  · exact (hi.symm ▸ ratFitsBits_mul hq.2 hz.2.2)

theorem BinaryGaussianRat.scale_cost (q : BinaryRational) (z : BinaryGaussianRat) (w : ℕ)
    (hq : q.Canonical ∧ RatFitsBits w q.value) (hz : z.fits w) : (z.scale q).2≤2*rationalInstructionBudget 0 w+2 := by
  have hQ := BinaryRational.fits_of_canonical hq.1 hq.2
  have hr := BinaryRationalFoldOp.applyBinary_cost .product w hQ (BinaryRational.fits_of_canonical hz.1.1 hz.1.2)
  have hi := BinaryRationalFoldOp.applyBinary_cost .product w hQ (BinaryRational.fits_of_canonical hz.2.1 hz.2.2)
  change (q.multiply z.re).2≤_ at hr
  change (q.multiply z.im).2≤_ at hi
  change (q.multiply z.re).2+(q.multiply z.im).2+2≤_
  omega

end QMA1D
