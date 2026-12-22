import QMA1D.RationalConvergence
import QMA1D.TwoLevelAxisCoordinates
import QMA1D.GaussianRational

/-! Rational evaluation of the explicit two-level longitudinal rotation. -/

namespace QMA1D

open Matrix

def twoLevelRadiusRat (p : ℕ) (x y z : ℚ) : ℚ :=
  rationalSqrtDyadic (max 0 (x^2+y^2+z^2)) p

def twoLevelSeedRat (positiveZ : Bool) (p : ℕ) (x y z : ℚ) : GaussianRat × GaussianRat :=
  let r := twoLevelRadiusRat p x y z
  if positiveZ then (⟨r+z,0⟩,⟨x,y⟩)
  else (⟨x,-y⟩,⟨r-z,0⟩)

def gaussianNormSqRat (z : GaussianRat) : ℚ := z.re^2+z.im^2

def twoLevelAxisBasisRat (positiveZ : Bool) (p : ℕ) (x y z : ℚ) : Matrix (Fin 2) (Fin 2) GaussianRat :=
  let q := twoLevelSeedRat positiveZ p x y z
  let d := rationalSqrtDyadic (max 0 (gaussianNormSqRat q.1+gaussianNormSqRat q.2)) p
  let u := gaussianRatScale d⁻¹ q.1
  let v := gaussianRatScale d⁻¹ q.2
  !![u,-star v;v,star u]

noncomputable section

def GaussianRationalConvergence (q : ℕ → GaussianRat) (z : ℂ) : Prop :=
  RationalConvergence (fun p => (q p).re) z.re ∧ RationalConvergence (fun p => (q p).im) z.im

theorem GaussianRationalConvergence.neg {q : ℕ → GaussianRat} {z : ℂ}
    (h : GaussianRationalConvergence q z) : GaussianRationalConvergence (fun p => -q p) (-z) := by
  exact ⟨h.1.neg,h.2.neg⟩

theorem GaussianRationalConvergence.star {q : ℕ → GaussianRat} {z : ℂ}
    (h : GaussianRationalConvergence q z) : GaussianRationalConvergence (fun p => star (q p)) (star z) := by
  simpa only [GaussianRationalConvergence,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,
    Complex.star_def,Complex.conj_re,Complex.conj_im,zero_mul,add_zero] using And.intro h.1 h.2.neg

theorem GaussianRationalConvergence.normSq {q : ℕ → GaussianRat} {z : ℂ}
    (h : GaussianRationalConvergence q z) : RationalConvergence (fun p => gaussianNormSqRat (q p)) (Complex.normSq z) := by
  simpa only [gaussianNormSqRat,Complex.normSq_apply,pow_two] using h.1.square.add h.2.square

theorem GaussianRationalConvergence.scale {q : ℕ → GaussianRat} {z : ℂ}
    (h : GaussianRationalConvergence q z) {f : ℕ → ℚ} {u : ℝ} (hf : RationalConvergence f u) :
    GaussianRationalConvergence (fun p => gaussianRatScale (f p) (q p)) ((u : ℂ)*z) := by
  simpa only [GaussianRationalConvergence,gaussianRatScale,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,add_zero] using And.intro (hf.mul h.1) (hf.mul h.2)

theorem GaussianRationalConvergence.add {q r : ℕ → GaussianRat} {z w : ℂ}
    (h : GaussianRationalConvergence q z) (g : GaussianRationalConvergence r w) :
    GaussianRationalConvergence (fun p => q p+r p) (z+w) := ⟨h.1.add g.1,h.2.add g.2⟩

theorem GaussianRationalConvergence.mul {q r : ℕ → GaussianRat} {z w : ℂ}
    (h : GaussianRationalConvergence q z) (g : GaussianRationalConvergence r w) :
    GaussianRationalConvergence (fun p => q p*r p) (z*w) := by
  refine ⟨?_,?_⟩
  · simpa only [QuadraticAlgebra.re_mul,Complex.mul_re,neg_one_mul,neg_mul,one_mul,sub_eq_add_neg] using
      ((h.1.mul g.1).sub (h.2.mul g.2))
  · simpa only [QuadraticAlgebra.im_mul,Complex.mul_im,zero_mul,add_zero,add_comm] using
      ((h.1.mul g.2).add (h.2.mul g.1))

theorem GaussianRationalConvergence.constant (q : GaussianRat) :
    GaussianRationalConvergence (fun _ => q) (gaussianRatComplex q) := by
  exact ⟨RationalConvergence.constant _,RationalConvergence.constant _⟩

theorem GaussianRationalConvergence.sum {ι : Type*} (s : Finset ι) {q : ι → ℕ → GaussianRat} {z : ι → ℂ}
    (h : ∀ i∈s, GaussianRationalConvergence (q i) (z i)) :
    GaussianRationalConvergence (fun p => ∑ i∈s, q i p) (∑ i∈s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,map_zero] using GaussianRationalConvergence.constant 0
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private theorem twoLevelSeedRat_convergence (positiveZ : Bool) {X Y Z : ℕ → ℚ} {x y z : ℝ}
    (hX : RationalConvergence X x) (hY : RationalConvergence Y y) (hZ : RationalConvergence Z z)
    (hP : 0<x^2+y^2+z^2) :
    let _r := twoLevelAxisLength x y z
    let Q (p : ℕ) := twoLevelSeedRat positiveZ p (X p) (Y p) (Z p)
    let q := twoLevelAxisSeed positiveZ x y z
    GaussianRationalConvergence (fun p => (Q p).1) q.1 ∧ GaussianRationalConvergence (fun p => (Q p).2) q.2 := by
  intro _r Q q
  have hR : RationalConvergence (fun p => twoLevelRadiusRat p (X p) (Y p) (Z p)) _r :=
    (((hX.square.add hY.square).add hZ.square).sqrt hP)
  have hz : RationalConvergence (fun _ => (0 : ℚ)) (0 : ℝ) := by
    simpa only [Rat.cast_zero] using RationalConvergence.constant (0 : ℚ)
  cases positiveZ
  · simpa [Q,q,twoLevelSeedRat,twoLevelAxisSeed,GaussianRationalConvergence,Complex.mul_re,Complex.mul_im]
      using And.intro (And.intro hX hY.neg) (And.intro (hR.sub hZ) hz)
  · simpa [Q,q,twoLevelSeedRat,twoLevelAxisSeed,GaussianRationalConvergence,Complex.mul_re,Complex.mul_im]
      using And.intro (And.intro (hR.add hZ) hz) (And.intro hX hY)

theorem twoLevelAxisBasisRat_convergence (positiveZ : Bool) {X Y Z : ℕ → ℚ} {x y z : ℝ}
    (hX : RationalConvergence X x) (hY : RationalConvergence Y y) (hZ : RationalConvergence Z z)
    (hP : 0<x^2+y^2+z^2) (hSign : if positiveZ then 0≤z else z≤0) :
    ∀ i j : Fin 2, GaussianRationalConvergence
      (fun p => twoLevelAxisBasisRat positiveZ p (X p) (Y p) (Z p) i j)
      (twoLevelAxisBasis positiveZ x y z i j) := by
  let Q (p : ℕ) := twoLevelSeedRat positiveZ p (X p) (Y p) (Z p)
  let q := twoLevelAxisSeed positiveZ x y z
  let r := twoLevelAxisLength x y z
  let d := Real.sqrt (Complex.normSq q.1+Complex.normSq q.2)
  let D (p : ℕ) := rationalSqrtDyadic (max 0 (gaussianNormSqRat (Q p).1+gaussianNormSqRat (Q p).2)) p
  have hr : 0<r := Real.sqrt_pos.mpr hP
  have hd : 0<Complex.normSq q.1+Complex.normSq q.2 := by
    cases positiveZ
    · have h : 0<r-z := sub_pos.mpr ((show z≤0 from hSign).trans_lt hr)
      exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr h.ne'))
    · have h : 0<r+z := add_pos_of_pos_of_nonneg hr (show 0≤z from hSign)
      exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr h.ne')) (Complex.normSq_nonneg _)
  obtain ⟨hq₁,hq₂⟩ := twoLevelSeedRat_convergence positiveZ hX hY hZ hP
  have hD : RationalConvergence D d := (hq₁.normSq.add hq₂.normSq).sqrt hd
  have hInv := hD.inv (Real.sqrt_pos.mpr hd).ne'
  let u (p : ℕ) := gaussianRatScale (D p)⁻¹ (Q p).1
  let v (p : ℕ) := gaussianRatScale (D p)⁻¹ (Q p).2
  have hu : GaussianRationalConvergence u ((d⁻¹ : ℝ) * q.1) := hq₁.scale hInv
  have hv : GaussianRationalConvergence v ((d⁻¹ : ℝ) * q.2) := hq₂.scale hInv
  intro i j
  have hU : twoLevelAxisBasis positiveZ x y z =
      !![((d⁻¹ : ℝ) : ℂ)*q.1,-star (((d⁻¹ : ℝ) : ℂ)*q.2);
         ((d⁻¹ : ℝ) : ℂ)*q.2,star (((d⁻¹ : ℝ) : ℂ)*q.1)] := by
    ext a b : 1
    fin_cases a <;> fin_cases b <;>
      simp [twoLevelAxisBasis,twoLevelSeedMatrix,d,q,Complex.conj_ofReal,smul_eq_mul]
  rw [hU]
  fin_cases i <;> fin_cases j <;> first | exact hu | exact hv | exact hu.star | exact hv.star.neg

end
end QMA1D
