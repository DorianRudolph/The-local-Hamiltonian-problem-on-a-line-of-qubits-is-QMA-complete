import QMA1D.GaussianRational
import QMA1D.RationalProgramBits
import QMA1D.RationalLinearSolveBits

/-! Reduced numerator and denominator bounds for Gaussian-rational arithmetic. -/

namespace QMA1D

def GaussianRatFitsBits (p : ℕ) (x : GaussianRat) : Prop := RatFitsBits p x.re ∧ RatFitsBits p x.im

theorem GaussianRatFitsBits.mono {p q : ℕ} {x : GaussianRat} (h : GaussianRatFitsBits p x) (hW : p≤q) :
    GaussianRatFitsBits q x := ⟨ratFitsBits_mono hW h.1,ratFitsBits_mono hW h.2⟩

theorem GaussianRatFitsBits.zero : GaussianRatFitsBits 1 0 := by unfold GaussianRatFitsBits RatFitsBits; decide
theorem GaussianRatFitsBits.one : GaussianRatFitsBits 1 1 := by unfold GaussianRatFitsBits RatFitsBits; decide

theorem GaussianRatFitsBits.neg {p : ℕ} {x : GaussianRat} (h : GaussianRatFitsBits p x) :
    GaussianRatFitsBits p (-x) := ⟨ratFitsBits_neg h.1,ratFitsBits_neg h.2⟩

theorem GaussianRatFitsBits.star {p : ℕ} {x : GaussianRat} (h : GaussianRatFitsBits p x) :
    GaussianRatFitsBits p (star x) := by
  simpa only [GaussianRatFitsBits,QuadraticAlgebra.re_star,QuadraticAlgebra.im_star,zero_mul,add_zero] using
    And.intro h.1 (ratFitsBits_neg h.2)

theorem GaussianRatFitsBits.add {p q : ℕ} {x y : GaussianRat} (h : GaussianRatFitsBits p x)
    (g : GaussianRatFitsBits q y) : GaussianRatFitsBits (p+q+1) (x+y) :=
  ⟨ratFitsBits_add h.1 g.1,ratFitsBits_add h.2 g.2⟩

theorem GaussianRatFitsBits.mul {p q : ℕ} {x y : GaussianRat} (h : GaussianRatFitsBits p x)
    (g : GaussianRatFitsBits q y) : GaussianRatFitsBits (2*(p+q)+1) (x*y) := by
  unfold GaussianRatFitsBits
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,neg_one_mul,neg_mul,one_mul,zero_mul,add_zero,two_mul]
  exact ⟨ratFitsBits_add (ratFitsBits_mul h.1 g.1) (ratFitsBits_neg (ratFitsBits_mul h.2 g.2)),
    ratFitsBits_add (ratFitsBits_mul h.1 g.2) (ratFitsBits_mul h.2 g.1)⟩

theorem GaussianRatFitsBits.scale {p q : ℕ} {r : ℚ} {x : GaussianRat} (h : RatFitsBits p r)
    (g : GaussianRatFitsBits q x) : GaussianRatFitsBits (p+q) (gaussianRatScale r x) :=
  ⟨ratFitsBits_mul h g.1,ratFitsBits_mul h g.2⟩

theorem GaussianRatFitsBits.sum {ι : Type*} (s : Finset ι) (x : ι → GaussianRat) (p : ℕ)
    (h : ∀ i∈s, GaussianRatFitsBits p (x i)) : GaussianRatFitsBits (1+s.card*(p+1)) (∑ i∈s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,Finset.card_empty,zero_mul,add_zero] using GaussianRatFitsBits.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.card_insert_of_notMem hi]
    have h' := (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))
    refine h'.mono ?_
    rw [Nat.add_mul,one_mul]
    omega

theorem GaussianRatFitsBits.matrix_mul {ι κ τ : Type*} [Fintype κ] {A : Matrix ι κ GaussianRat}
    {B : Matrix κ τ GaussianRat} {p q : ℕ} (hA : ∀ i j, GaussianRatFitsBits p (A i j))
    (hB : ∀ i j, GaussianRatFitsBits q (B i j)) (i : ι) (j : τ) :
    GaussianRatFitsBits (1+Fintype.card κ*(2*(p+q)+2)) ((A*B) i j) := by
  rw [Matrix.mul_apply]
  simpa only [Finset.card_univ,Nat.add_assoc] using GaussianRatFitsBits.sum Finset.univ _ _
    (fun k _ => (hA i k).mul (hB k j))

end QMA1D
