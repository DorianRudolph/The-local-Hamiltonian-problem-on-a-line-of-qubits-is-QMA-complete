import QMA1D.ResponseFastStencil
import QMA1D.ResponseWitnessData

/-! Uniform bounds for signed digits of the integer stencil action. -/

namespace QMA1D

open Matrix

def responseComponentBound (z : GaussianInt) (r : ℤ) : Prop :=
  |z.re| ≤ r ∧ |z.im| ≤ r

private theorem response_bound_add {a b : GaussianInt} {r s : ℤ}
    (ha : responseComponentBound a r) (hb : responseComponentBound b s) :
    responseComponentBound (a + b) (r + s) := by
  constructor
  · rw [Zsqrtd.re_add]
    exact (abs_add_le a.re b.re).trans (add_le_add ha.1 hb.1)
  · rw [Zsqrtd.im_add]
    exact (abs_add_le a.im b.im).trans (add_le_add ha.2 hb.2)

private theorem response_abs_mul_gaussian {a x : GaussianInt} {r w : ℤ}
    (hr : 0 ≤ r) (ha : |a.re| + |a.im| ≤ w) (hx : responseComponentBound x r) :
    responseComponentBound (a * x) (w * r) := by
  have hm (p q : ℤ) (hq : |q| ≤ r) : |p * q| ≤ |p| * r := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hq (abs_nonneg p)
  constructor
  · rw [Zsqrtd.re_mul]
    rw [neg_one_mul, neg_mul]
    calc
      _ ≤ |a.re * x.re| + |-(a.im * x.im)| := abs_add_le _ _
      _ ≤ |a.re| * r + |a.im| * r := by
        rw [abs_neg]
        exact add_le_add (hm _ _ hx.1) (hm _ _ hx.2)
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right ha hr
  · rw [Zsqrtd.im_mul]
    calc
      _ ≤ |a.re * x.im| + |a.im * x.re| := abs_add_le _ _
      _ ≤ |a.re| * r + |a.im| * r := add_le_add (hm _ _ hx.2) (hm _ _ hx.1)
      _ ≤ _ := by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right ha hr

private theorem response_component_sum {α : Type*} [Fintype α] (f : α → GaussianInt) (r : ℤ)
    (hf : ∀ a, responseComponentBound (f a) r) :
    responseComponentBound (∑ a, f a) ((Fintype.card α : ℤ) * r) := by
  classical
  have h (s : Finset α) : responseComponentBound (∑ a ∈ s, f a) ((s.card : ℤ) * r) := by
    induction s using Finset.induction_on with
    | empty => simp [responseComponentBound]
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, Nat.cast_add, add_mul, Nat.cast_one, one_mul]
        exact add_comm r ((s.card : ℤ) * r) ▸ response_bound_add (hf a) ih
  simpa only [Finset.card_univ] using h Finset.univ

alias responseComponentBound.add := response_bound_add
alias responseComponentBound.weightedMul := response_abs_mul_gaussian
alias responseComponentBound.sum := response_component_sum

theorem responseComponentBound.mono {a : GaussianInt} {r s : ℤ}
    (ha : responseComponentBound a r) (hrs : r ≤ s) : responseComponentBound a s :=
  ⟨ha.1.trans hrs, ha.2.trans hrs⟩

theorem responseComponentBound.star {a : GaussianInt} {r : ℤ}
    (ha : responseComponentBound a r) : responseComponentBound (star a) r := by
  simpa only [responseComponentBound, Zsqrtd.re_star, Zsqrtd.im_star, abs_neg] using ha

theorem responseComponentBound.sub {a b : GaussianInt} {r s : ℤ}
    (ha : responseComponentBound a r) (hb : responseComponentBound b s) :
    responseComponentBound (a - b) (r + s) := by
  rw [sub_eq_add_neg]
  refine ha.add ?_
  simpa only [responseComponentBound, Zsqrtd.re_neg, Zsqrtd.im_neg, abs_neg] using hb

theorem responseComponentBound.mul {a b : GaussianInt} {r s : ℤ}
    (ha : responseComponentBound a r) (hb : responseComponentBound b s) :
    responseComponentBound (a * b) ((r + r) * s) :=
  response_abs_mul_gaussian ((abs_nonneg b.re).trans hb.1) (add_le_add ha.1 ha.2) hb

private theorem response_field_coeff_bound : ∀ (q : Fin 16) (u v : Fin 2),
    |(responseCertificateField q u v).re| + |(responseCertificateField q u v).im| ≤ (4 : ℤ) := by
  decide +kernel

private theorem response_bond_coeff_bound : ∀ (q : Fin 15) (u v : Fin 4),
    |(responseCertificateBond q u v).re| + |(responseCertificateBond q u v).im| ≤ (4 : ℤ) := by
  decide +kernel

alias responseFieldCoeffBound := response_field_coeff_bound
alias responseBondCoeffBound := response_bond_coeff_bound

private theorem response_neighbor_bound {m : Type*} (X : m → GaussianInt) (k : Option m) (r : ℤ)
    (hr : 0 ≤ r) (hX : ∀ a, responseComponentBound (X a) r) :
    responseComponentBound (responseNeighborValue X k) r := by
  cases k with
  | none => simpa [responseNeighborValue, responseComponentBound] using hr
  | some _ => exact hX _

/-- The non-scalar local terms have a certified bound on every output component. -/
theorem responseFastStencilMultiply_component_bound {n : Type*}
    (X : Matrix (Fin 65472) n GaussianInt) (r : ℤ) (hr : 0 ≤ r)
    (hX : ∀ i j, responseComponentBound (X i j) r) (i : Fin 65472) (j : n) :
    responseComponentBound (responseFastStencilMultiply X i j) (368 * r) := by
  rw [responseFastStencilMultiply_eq, responseStencilMultiply_eq]
  unfold responseStencilMultiply
  have hb (b : Fin 15) : responseComponentBound
      (∑ t : Fin 2 × Fin 2,
        responseCertificateBondPair b (responseRowBits i (bondLeft b), responseRowBits i (bondRight b)) t *
        responseNeighborValue (fun k => X k j) (responseBondNeighbor i b t)) (4 * (4 * r)) := by
    simpa only [Fintype.card_prod, Fintype.card_fin, Nat.reduceMul, Nat.cast_ofNat] using
      response_component_sum (fun t : Fin 2 × Fin 2 =>
        responseCertificateBondPair b (responseRowBits i (bondLeft b), responseRowBits i (bondRight b)) t *
        responseNeighborValue (fun k => X k j) (responseBondNeighbor i b t)) (4 * r)
        (fun t => response_abs_mul_gaussian hr (response_bond_coeff_bound b _ _)
          (response_neighbor_bound _ _ _ hr (fun k => hX k j)))
  have hf (q : Fin 16) : responseComponentBound
      (∑ t : Fin 2, responseCertificateField q (responseRowBits i q) t *
        responseNeighborValue (fun k => X k j) (responseFieldNeighbor i q t)) (2 * (4 * r)) := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using
      response_component_sum (fun t : Fin 2 =>
        responseCertificateField q (responseRowBits i q) t *
        responseNeighborValue (fun k => X k j) (responseFieldNeighbor i q t)) (4 * r)
        (fun t => response_abs_mul_gaussian hr (response_field_coeff_bound q _ _)
          (response_neighbor_bound _ _ _ hr (fun k => hX k j)))
  have h := response_bound_add
    (response_component_sum _ (4 * (4 * r)) hb) (response_component_sum _ (2 * (4 * r)) hf)
  norm_num only [Fintype.card_fin, Nat.cast_ofNat] at h
  convert h using 1 <;> ring

/-- The stored witness's bare stencil action fits into signed radix-(2^80) digits. -/
theorem responseStoredWitness_action_digit_range (i : Fin 65472) (j : Fin 24) :
    (-(2 : ℤ)^79 ≤ (responseFastStencilMultiply responseStoredWitnessNumerator i j).re ∧
      (responseFastStencilMultiply responseStoredWitnessNumerator i j).re < (2 : ℤ)^79) ∧
    (-(2 : ℤ)^79 ≤ (responseFastStencilMultiply responseStoredWitnessNumerator i j).im ∧
      (responseFastStencilMultiply responseStoredWitnessNumerator i j).im < (2 : ℤ)^79) := by
  have hh := responseFastStencilMultiply_component_bound responseStoredWitnessNumerator
    (2^63) (by positivity) responseStoredWitness_component_bound i j
  have hre := abs_le.mp hh.1
  have him := abs_le.mp hh.2
  omega

end QMA1D
