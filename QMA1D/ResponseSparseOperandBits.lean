import QMA1D.RationalCorePackedBits
import QMA1D.GaussianNeumannRationalBits
import QMA1D.ResponseSparseRationalGram
import QMA1D.RationalTotalBits

/-! Integer operand and reduced coefficient bounds for the sparse response Gram calculation. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768

private theorem responseSourceBasisPacking_bits (W : Matrix (Fin 8) (Fin 2) GaussianRat) (p : ℕ)
    (hW : ∀ i j, GaussianRatFitsBits p (W i j)) :
    let D := responseSourceBasisDenominator W
    D≤2^(32*p) ∧ ∀ i j, gaussianIntegerMagnitude (responseSourceBasisNumerator W i j)≤2^(33*p+1) := by
  intro D
  have hD : D≤2^(32*p) := by
    change (∏ i : Fin 8, ∏ j : Fin 2, (W i j).re.den*(W i j).im.den)≤_
    calc
      _ ≤ ∏ _ : Fin 8, ∏ _ : Fin 2, (2^p)*(2^p) := Finset.prod_le_prod' fun i _ =>
        Finset.prod_le_prod' fun j _ => Nat.mul_le_mul (hW i j).1.2.le (hW i j).2.2.le
      _ = _ := by
        simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_add,← pow_mul]
        congr 1
        ring
  refine ⟨hD,fun i j => ?_⟩
  have hC {q : ℚ} (hq : RatFitsBits p q) : (responseClearRatDenominator D q).natAbs≤2^(33*p) := by
    unfold responseClearRatDenominator
    rw [Int.natAbs_mul,Int.natAbs_natCast,show 33*p=p+32*p by omega,pow_add]
    exact Nat.mul_le_mul hq.1.le ((Nat.div_le_self _ _).trans hD)
  simp only [responseSourceBasisNumerator,eagerFiniteMatrix_apply,Matrix.of_apply]
  change (responseClearRatDenominator D (W i j).re).natAbs+(responseClearRatDenominator D (W i j).im).natAbs≤_
  rw [pow_succ',two_mul]
  exact Nat.add_le_add (hC (hW i j).1) (hC (hW i j).2)

private theorem responseIntegerSource_bits (W : Matrix (Fin 8) (Fin 2) GaussianInt) (p : ℕ)
    (hW : ∀ i j, gaussianIntegerMagnitude (W i j)≤2^p) (i : Fin 65472) (j : Fin 24) :
    gaussianIntegerMagnitude (responseIntegerSourceFromBasis W i j)≤2^(2*p) := by
  simp only [responseIntegerSourceFromBasis,eagerFiniteMatrix_apply,Matrix.of_apply]
  split
  · rw [two_mul,pow_add]
    exact (gaussianIntegerMagnitude_mul_le _ _).trans (Nat.mul_le_mul (hW _ _) (hW _ _))
  · simp

private theorem responseRationalSource_bits (W : Matrix (Fin 8) (Fin 2) GaussianRat) (p : ℕ)
    (hW : ∀ i j, GaussianRatFitsBits p (W i j)) (i : Fin 65472) (j : Fin 24) :
    GaussianRatFitsBits (4*p+1) (responseRationalSourceFromBasis W i j) := by
  unfold responseRationalSourceFromBasis
  dsimp only
  split
  · exact ((hW _ _).mul (hW _ _)).mono (by omega)
  · exact GaussianRatFitsBits.zero.mono (by omega)

theorem responseNeumannNumerator_bits (b : ℕ) : ∃ c : ℕ, ∀ bits,
    b*2^bits≤2^(bits+c) ∧ 65472≤2^(bits+c) ∧
      ∀ i j, gaussianIntegerMagnitude (responseNeumannNumerator bits b i j)≤2^(bits+c) := by
  obtain ⟨a,hA⟩ := gaussianIntegerMagnitude_le_two_pow responseIntegerStencil
  let K := b+31+2^a+65536
  let c := K.log2+1
  refine ⟨c,fun bits => ?_⟩
  let d := (2 : ℕ)^bits
  have hK : K≤2^c := Nat.lt_log2_self.le
  have hB : b≤K := (Nat.le_add_right b 31).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have hN : 65472≤K := (by decide : 65472≤65536).trans (Nat.le_add_left _ _)
  have hD : 1≤d := one_le_pow₀ (by decide)
  rw [pow_add]
  refine ⟨(Nat.mul_comm b d ▸ Nat.mul_le_mul_left d (hB.trans hK)),
    hN.trans ((Nat.le_mul_of_pos_left K (by omega)).trans (Nat.mul_le_mul_left d hK)),?_⟩
  intro i j
  let e : ℤ := b*(d : ℤ)-(15*(d : ℤ)-2*coreBisectionIndex bits)
  have hIdx : (coreBisectionIndex bits).natAbs≤8*d := by
    have h := (coreBisectionIndex_magnitude bits).le
    rw [pow_add] at h
    change _≤d*8 at h
    omega
  have hE : e.natAbs≤(b+31)*d := by
    have h₁ := Int.natAbs_sub_le ((b : ℤ)*(d : ℤ)) (15*(d : ℤ)-2*coreBisectionIndex bits)
    have h₂ := Int.natAbs_sub_le (15*(d : ℤ)) (2*coreBisectionIndex bits)
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at h₁ h₂
    change e.natAbs≤b*d+(15*(d : ℤ)-2*coreBisectionIndex bits).natAbs at h₁
    change (15*(d : ℤ)-2*coreBisectionIndex bits).natAbs≤15*d+2*(coreBisectionIndex bits).natAbs at h₂
    rw [Nat.add_mul]
    exact h₁.trans (Nat.add_le_add_left (h₂.trans (by omega)) _)
  have hI : gaussianIntegerMagnitude ((1 : Matrix (Fin 65472) (Fin 65472) GaussianInt) i j)≤1 := by
    rw [Matrix.one_apply]
    split <;> decide
  have h₁ : gaussianIntegerMagnitude ((e : GaussianInt)*((1 : Matrix (Fin 65472) (Fin 65472) GaussianInt) i j))≤(b+31)*d := by
    apply (gaussianIntegerMagnitude_mul_le _ _).trans
    rw [show gaussianIntegerMagnitude (e : GaussianInt)=e.natAbs by simp [gaussianIntegerMagnitude]]
    exact (Nat.mul_le_mul hE hI).trans_eq (mul_one _)
  have h₂ : gaussianIntegerMagnitude ((d : GaussianInt)*responseIntegerStencil i j)≤d*2^a := by
    apply (gaussianIntegerMagnitude_mul_le _ _).trans
    rw [gaussianIntegerMagnitude_natCast]
    exact Nat.mul_le_mul_left d (hA i j)
  change gaussianIntegerMagnitude ((e : GaussianInt)*((1 : Matrix (Fin 65472) (Fin 65472) GaussianInt) i j)-
    (d : GaussianInt)*responseIntegerStencil i j)≤d*2^c
  rw [sub_eq_add_neg]
  have h := gaussianIntegerMagnitude_add_le ((e : GaussianInt)*((1 : Matrix (Fin 65472) (Fin 65472) GaussianInt) i j))
    (-((d : GaussianInt)*responseIntegerStencil i j))
  have hNeg (z : GaussianInt) : gaussianIntegerMagnitude (-z)=gaussianIntegerMagnitude z := by simp [gaussianIntegerMagnitude]
  rw [hNeg] at h
  refine h.trans ((Nat.add_le_add h₁ h₂).trans ?_)
  calc
    _ = d*(b+31+2^a) := by ring
    _ ≤ d*2^c := Nat.mul_le_mul_left d ((Nat.le_add_right _ _).trans hK)

def responseSparseGramBitBound (b c q p : ℕ) : ℕ :=
  let bits := p+13
  let w := responseCoreBasisBitBound c bits
  let a := max (bits+q) (2*(33*w+1))
  let steps := responseInverseSteps b bits
  let s := 1+(b.log2+1)+2*(32*w+1)+1
  let x := s+2*a+3+(3*a+2)*steps
  let v := 4*w+1
  1+65472*(2*(v+x)+2)

attribute [local irreducible] responseRationalSourceFromBasis responseSparseRationalInverseAction responseCoreBasisBitBound

theorem responseSparseRationalGram_bits (b : ℕ) (hb : 0<b) : ∃ c q : ℕ, ∀ p i j,
    GaussianRatFitsBits (responseSparseGramBitBound b c q p) (responseSparseRationalGram b p i j) := by
  obtain ⟨c,hW⟩ := responseRationalCoreBasis_bits
  obtain ⟨q,hQ⟩ := responseNeumannNumerator_bits b
  refine ⟨c,q,fun p i j => ?_⟩
  let bits := p+13
  let w := responseCoreBasisBitBound c bits
  let W := eagerFiniteMatrix (responseRationalCoreBasis bits)
  let D := responseSourceBasisDenominator W
  let B := responseIntegerSourceFromBasis (responseSourceBasisNumerator W)
  let V := eagerFiniteMatrix (responseRationalSourceFromBasis W)
  let a := max (bits+q) (2*(33*w+1))
  let steps := responseInverseSteps b bits
  let s := 1+(b.log2+1)+2*(32*w+1)+1
  let x := s+2*a+3+(3*a+2)*steps
  let v := 4*w+1
  let X := responseSparseRationalInverseAction bits b B steps (1/((b : ℚ)*(D : ℚ)^2))
  have hW' : ∀ i j, GaussianRatFitsBits w (W i j) := by
    intro i j
    simp only [W,eagerFiniteMatrix_apply]
    exact hW bits i j
  obtain ⟨hD,hM⟩ := responseSourceBasisPacking_bits W w hW'
  obtain ⟨hDen,hDim,hCoeff⟩ := hQ bits
  have hA (i j) : gaussianIntegerMagnitude (B i j)≤2^a :=
    (responseIntegerSource_bits _ _ hM i j).trans (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have hMax : 2^(bits+q)≤(2 : ℕ)^a := Nat.pow_le_pow_right (by decide) (le_max_left _ _)
  have hbW : RatFitsBits (b.log2+1) (b : ℚ) := ratFitsBits_natCast b Nat.lt_log2_self (by omega)
  have hDW : RatFitsBits (32*w+1) (D : ℚ) :=
    ratFitsBits_natCast D (hD.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))) (by omega)
  have hS : RatFitsBits s (1/((b : ℚ)*(D : ℚ)^2)) := by
    have h := ratFitsBits_div_total (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ))
      (ratFitsBits_mul hbW (ratFitsBits_pow hDW 2))
    exact ratFitsBits_mono (by unfold s; omega) h
  have hX (i j) : GaussianRatFitsBits x (X i j) := by
    change GaussianRatFitsBits x (responseSparseRationalInverseAction bits b B steps (1/((b : ℚ)*(D : ℚ)^2)) i j)
    rw [responseSparseRationalInverseAction_exact]
    have hd₀ : 0<b*2^bits := Nat.mul_pos hb (Nat.pow_pos (by decide))
    exact gaussianNeumannRational_bits _ _ _ _ a s _ hS hd₀
      (hDen.trans hMax) (hDim.trans hMax) (fun i j => (hCoeff i j).trans hMax) hA i j
  have hV (i j) : GaussianRatFitsBits v (V i j) := by
    simp only [V,eagerFiniteMatrix_apply]
    exact responseRationalSource_bits W w hW' i j
  have hVstar (i : Fin 24) (j : Fin 65472) : GaussianRatFitsBits v ((Vᴴ) i j) := by
    rw [Matrix.conjTranspose_apply]
    exact (hV j i).star
  change GaussianRatFitsBits _ (eagerFiniteMatrix (Vᴴ*X) i j)
  rw [eagerFiniteMatrix_apply]
  change GaussianRatFitsBits (1+65472*(2*(v+x)+2)) ((Vᴴ*X) i j)
  have h : GaussianRatFitsBits (1+Fintype.card (Fin 65472)*(2*(v+x)+2)) ((Vᴴ*X) i j) :=
    GaussianRatFitsBits.matrix_mul (p := v) (q := x) hVstar hX i j
  simpa only [Fintype.card_fin] using h

end QMA1D
