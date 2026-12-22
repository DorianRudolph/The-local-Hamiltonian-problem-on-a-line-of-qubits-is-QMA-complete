import QMA1D.ResponseSparseInverseAction

/-! Common denominators prevent bit growth from repeated rational reductions in the sparse inverse. -/

namespace QMA1D

open Matrix

def gaussianIntegerMagnitude (z : GaussianInt) : ℕ := z.re.natAbs+z.im.natAbs

@[simp] theorem gaussianIntegerMagnitude_zero : gaussianIntegerMagnitude 0=0 := rfl

@[simp] theorem gaussianIntegerMagnitude_natCast (d : ℕ) :
    gaussianIntegerMagnitude (d : GaussianInt)=d := by
  simp [gaussianIntegerMagnitude]

theorem gaussianIntegerMagnitude_add_le (x y : GaussianInt) :
    gaussianIntegerMagnitude (x+y)≤gaussianIntegerMagnitude x+gaussianIntegerMagnitude y := by
  change (x.re+y.re).natAbs+(x.im+y.im).natAbs≤(x.re.natAbs+x.im.natAbs)+(y.re.natAbs+y.im.natAbs)
  have hr := Int.natAbs_add_le x.re y.re
  have hi := Int.natAbs_add_le x.im y.im
  omega

theorem gaussianIntegerMagnitude_mul_le (x y : GaussianInt) :
    gaussianIntegerMagnitude (x*y)≤gaussianIntegerMagnitude x*gaussianIntegerMagnitude y := by
  have hr : ((x*y).re).natAbs≤x.re.natAbs*y.re.natAbs+x.im.natAbs*y.im.natAbs := by
    rw [Zsqrtd.re_mul]
    refine (Int.natAbs_add_le _ _).trans_eq ?_
    simp only [Int.natAbs_mul,Int.natAbs_neg,Int.natAbs_one,one_mul]
  have hi : ((x*y).im).natAbs≤x.re.natAbs*y.im.natAbs+x.im.natAbs*y.re.natAbs := by
    change (x.re*y.im+x.im*y.re).natAbs≤_
    exact (Int.natAbs_add_le _ _).trans_eq (by simp only [Int.natAbs_mul])
  exact (add_le_add hr hi).trans_eq (by unfold gaussianIntegerMagnitude; ring)

theorem gaussianIntegerMagnitude_sum_le {ι : Type*} (s : Finset ι) (f : ι → GaussianInt) :
    gaussianIntegerMagnitude (∑ i ∈ s, f i)≤∑ i ∈ s, gaussianIntegerMagnitude (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (gaussianIntegerMagnitude_add_le _ _).trans (Nat.add_le_add (Nat.le_refl _) ih)

theorem gaussianNeumannAction_magnitude {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι GaussianInt) (B : Matrix ι κ GaussianInt) (d k K L : ℕ)
    (hQ : ∀ i j, gaussianIntegerMagnitude (Q i j)≤K)
    (hB : ∀ i j, gaussianIntegerMagnitude (B i j)≤L) :
    ∀ i j, gaussianIntegerMagnitude ((gaussianNeumannAction Q B d k).1 i j)≤
      L*(1+d+Fintype.card ι*K)^k := by
  let c := 1+d+Fintype.card ι*K
  induction k with
  | zero => simp [gaussianNeumannAction]
  | succ k ih =>
    intro i j
    let S := (gaussianNeumannAction Q B d k).1
    have hD : d^k≤c^k := Nat.pow_le_pow_left (by unfold c; omega) k
    change gaussianIntegerMagnitude
      (((((gaussianNeumannAction Q B d k).2 : ℕ) : GaussianInt) • B+Q*S) i j)≤L*c^(k+1)
    rw [gaussianNeumannAction_den,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
    have hSum : gaussianIntegerMagnitude (∑ l, Q i l*S l j)≤Fintype.card ι*(K*(L*c^k)) := by
      refine (gaussianIntegerMagnitude_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _ : ι, K*(L*c^k) := Finset.sum_le_sum (fun l _ =>
          (gaussianIntegerMagnitude_mul_le _ _).trans (Nat.mul_le_mul (hQ i l) (ih l j)))
        _ = _ := by simp
    have hFirst : gaussianIntegerMagnitude ((↑(d^k) : GaussianInt)*B i j)≤c^k*L := by
      exact (gaussianIntegerMagnitude_mul_le _ _).trans (by
        rw [gaussianIntegerMagnitude_natCast]
        exact Nat.mul_le_mul hD (hB i j))
    refine (gaussianIntegerMagnitude_add_le _ _).trans ((Nat.add_le_add hFirst hSum).trans ?_)
    rw [pow_succ]
    calc
      _ = L*c^k*(1+Fintype.card ι*K) := by ring
      _ ≤ L*c^k*c := Nat.mul_le_mul_left _ (show 1+Fintype.card ι*K≤c by dsimp only [c]; omega)
      _ = _ := Nat.mul_assoc ..

/-- Binary encodings of the Gaussian integer numerator and shared denominator use O(pk) bits. -/
theorem gaussianNeumannAction_operand_bits {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (Q : Matrix ι ι GaussianInt) (B : Matrix ι κ GaussianInt) (d p k : ℕ)
    (hd : d≤2^p) (hN : Fintype.card ι≤2^p)
    (hQ : ∀ i j, gaussianIntegerMagnitude (Q i j)≤2^p)
    (hB : ∀ i j, gaussianIntegerMagnitude (B i j)≤2^p) :
    (gaussianNeumannAction Q B d k).2≤2^(p*k) ∧
      ∀ i j, gaussianIntegerMagnitude ((gaussianNeumannAction Q B d k).1 i j)≤2^(p+(2*p+2)*k) := by
  constructor
  · rw [gaussianNeumannAction_den,pow_mul]
    exact Nat.pow_le_pow_left hd _
  · intro i j
    rw [pow_add,pow_mul]
    refine (gaussianNeumannAction_magnitude Q B d k (2^p) (2^p) hQ hB i j).trans ?_
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    have hP : 1≤(2:ℕ)^p := Nat.one_le_two_pow
    have hPP : 2^p≤(2:ℕ)^(2*p) := Nat.pow_le_pow_right (by decide) (by omega)
    have hProd : Fintype.card ι*2^p≤(2:ℕ)^(2*p) := by
      rw [two_mul,pow_add]
      exact Nat.mul_le_mul_right _ hN
    rw [pow_add]
    omega

theorem responseSparseNeumannAction_operand_bits (bits b : ℕ) {n : ℕ}
    (B : Matrix (Fin 65472) (Fin n) GaussianInt) (p k : ℕ)
    (hd : b*2^bits≤2^p) (hp : 16≤p)
    (hQ : ∀ i j, gaussianIntegerMagnitude (responseNeumannNumerator bits b i j)≤2^p)
    (hB : ∀ i j, gaussianIntegerMagnitude (B i j)≤2^p) :
    (responseSparseNeumannAction bits b B k).2≤2^(p*k) ∧
      ∀ i j, gaussianIntegerMagnitude ((responseSparseNeumannAction bits b B k).1 i j)≤2^(p+(2*p+2)*k) := by
  rw [responseSparseNeumannAction_exact]
  apply gaussianNeumannAction_operand_bits _ _ _ _ _ hd _ hQ hB
  simp only [Fintype.card_fin]
  exact (by decide : 65472≤(2:ℕ)^16).trans (Nat.pow_le_pow_right (by decide) hp)

end QMA1D
