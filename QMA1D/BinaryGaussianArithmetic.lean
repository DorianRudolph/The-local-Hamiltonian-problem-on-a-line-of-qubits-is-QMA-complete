import QMA1D.BinarySignedArithmetic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! Charged signed binary operations on the Gaussian integers used by the matrix recurrences. -/

namespace QMA1D

structure BinaryGaussianInteger where
  re : BinaryInteger
  im : BinaryInteger

def BinaryGaussianInteger.value (x : BinaryGaussianInteger) : GaussianInt := ⟨x.re.value,x.im.value⟩

def BinaryGaussianInteger.fits (w : ℕ) (x : BinaryGaussianInteger) : Prop :=
  x.re.magnitude.length≤w ∧ x.im.magnitude.length≤w

private def BinaryInteger.flipSign (x : BinaryInteger) : BinaryInteger := { x with negative := !x.negative }

private theorem BinaryInteger.flipSign_exact (x : BinaryInteger) : x.flipSign.value=-x.value := by
  cases h : x.negative <;> simp [flipSign,BinaryInteger.value,h]

def BinaryGaussianInteger.add (x y : BinaryGaussianInteger) : BinaryGaussianInteger × ℕ :=
  let a := x.re.add y.re
  let b := x.im.add y.im
  (⟨a.1,b.1⟩,a.2+b.2+2)

def BinaryGaussianInteger.negate (x : BinaryGaussianInteger) : BinaryGaussianInteger :=
  ⟨x.re.flipSign,x.im.flipSign⟩

def BinaryGaussianInteger.multiply (x y : BinaryGaussianInteger) : BinaryGaussianInteger × ℕ :=
  let a := x.re.multiply y.re
  let b := x.im.multiply y.im
  let c := x.re.multiply y.im
  let d := x.im.multiply y.re
  let r := a.1.add b.1.flipSign
  let s := c.1.add d.1
  (⟨r.1,s.1⟩,a.2+b.2+c.2+d.2+r.2+s.2+4)

theorem BinaryGaussianInteger.add_exact (x y : BinaryGaussianInteger) : (x.add y).1.value=x.value+y.value := by
  apply Zsqrtd.ext <;> simp only [add,value,Zsqrtd.re_add,Zsqrtd.im_add,BinaryInteger.add_exact]

theorem BinaryGaussianInteger.negate_exact (x : BinaryGaussianInteger) : x.negate.value=-x.value := by
  apply Zsqrtd.ext <;> simp only [negate,value,Zsqrtd.re_neg,Zsqrtd.im_neg,BinaryInteger.flipSign_exact]

theorem BinaryGaussianInteger.multiply_exact (x y : BinaryGaussianInteger) :
    (x.multiply y).1.value=x.value*y.value := by
  apply Zsqrtd.ext <;> simp only [multiply,value,Zsqrtd.re_mul,Zsqrtd.im_mul,BinaryInteger.add_exact,
    BinaryInteger.multiply_exact,BinaryInteger.flipSign_exact,neg_mul,one_mul]

theorem BinaryGaussianInteger.add_size_cost (x y : BinaryGaussianInteger) (w : ℕ)
    (hx : x.fits w) (hy : y.fits w) :
    (x.add y).1.fits (w+1) ∧ (x.add y).2≤48*w+18 := by
  obtain ⟨ha,hac⟩ := BinaryInteger.add_size_cost x.re y.re w hx.1 hy.1
  obtain ⟨hb,hbc⟩ := BinaryInteger.add_size_cost x.im y.im w hx.2 hy.2
  exact ⟨⟨ha,hb⟩,by dsimp only [add]; omega⟩

theorem BinaryGaussianInteger.multiply_size_cost (x y : BinaryGaussianInteger) (w : ℕ)
    (hx : x.fits w) (hy : y.fits w) :
    (x.multiply y).1.fits (3*w+1) ∧ (x.multiply y).2≤4*(2+w*(24*w+8))+144*w+20 := by
  obtain ⟨ha,hac⟩ := BinaryInteger.multiply_size_cost x.re y.re w hx.1 hy.1
  obtain ⟨hb,hbc⟩ := BinaryInteger.multiply_size_cost x.im y.im w hx.2 hy.2
  obtain ⟨hc,hcc⟩ := BinaryInteger.multiply_size_cost x.re y.im w hx.1 hy.2
  obtain ⟨hd,hdc⟩ := BinaryInteger.multiply_size_cost x.im y.re w hx.2 hy.1
  obtain ⟨hr,hrc⟩ := BinaryInteger.add_size_cost _ (x.im.multiply y.im).1.flipSign (3*w) ha hb
  obtain ⟨hs,hsc⟩ := BinaryInteger.add_size_cost _ _ (3*w) hc hd
  exact ⟨⟨hr,hs⟩,by dsimp only [multiply]; omega⟩

end QMA1D
