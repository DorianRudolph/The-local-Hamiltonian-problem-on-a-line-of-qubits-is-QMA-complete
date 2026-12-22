import QMA1D.BinaryResponseStencil
import QMA1D.BinaryResponseSource

/-! Charged rescaling and decoding of the response inverse action. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryResponseFactorExpression (bits : ℕ) (d : List Bool) : BinaryRationalExpression :=
  (word (binaryTwoPower bits)).div ((word (binaryIntegerRat ⟨false,d⟩)).pow 2)

def binaryResponseFactorWidth (bits w : ℕ) : ℕ := 8*(bits+w+3)

theorem binaryResponseFactorExpression_spec (bits w : ℕ) (d : List Bool) (hd : d.length≤w) :
    let R := (binaryResponseFactorExpression bits d).run
    R.1.Canonical ∧ R.1.value=(2 : ℚ)^bits/(binaryValueLE d : ℚ)^2 ∧
      RatFitsBits (binaryResponseFactorWidth bits w) R.1.value ∧ R.2≤8*stepBudget (binaryResponseFactorWidth bits w) := by
  intro R
  let e := binaryResponseFactorExpression bits d
  let W := bits+w+2
  have hP : RatFitsBits W (binaryTwoPower bits).value := by
    rw [binaryTwoPower_exact,show (2 : ℚ)^bits=(((2 : ℕ)^bits : ℕ) : ℚ) by norm_cast]
    exact ratFitsBits_natCast _ (Nat.pow_lt_pow_right (by decide) (by dsimp only [W]; omega)) (by dsimp only [W]; omega)
  have hI : (binaryIntegerRat ⟨false,d⟩).Canonical ∧ RatFitsBits W (binaryIntegerRat ⟨false,d⟩).value :=
    ⟨binaryIntegerRat_canonical _,ratFitsBits_mono (by dsimp only [W]; omega) (binaryIntegerRat_bits _ w hd)⟩
  have hL : e.literalsBounded W := ⟨⟨binaryTwoPower_canonical _,hP⟩,
    pow_bounded _ 2 W (by dsimp only [W]; omega) hI⟩
  obtain ⟨hc,he⟩ := e.run_exact W hL
  have hS : e.size=8 := rfl
  have hC := e.run_cost W (8*(W+1)) hL (by rw [hS])
  have hF := e.value_bits W hL
  rw [hS] at hC hF
  have hV : e.value=(2 : ℚ)^bits/(binaryValueLE d : ℚ)^2 := by
    simp [e,binaryResponseFactorExpression,binaryTwoPower_exact,BinaryInteger.value]
  exact ⟨hc,he.trans hV,he.symm ▸ hF,hC⟩

def binaryDecodedResponseInverse (bits b : ℕ) {n : ℕ} (B : Matrix (Fin 65472) (Fin n) BinaryGaussianInteger)
    (k : ℕ) (d : List Bool) : Matrix (Fin 65472) (Fin n) BinaryGaussianRat × ℕ :=
  let A := binaryPreparedResponseAction bits b B k
  let F := (binaryResponseFactorExpression bits d).run
  let X := binaryPackedMatrixRational F.1 A.1
  (X.1,A.2+F.2+X.2+d.length+2)

def binaryDecodedResponseInverseWidth (b c e bits w v k : ℕ) : ℕ :=
  binaryResponseFactorWidth bits v+2*binaryPreparedResponseWidth b c e bits w k+2

def binaryDecodedResponseInverseBudget (n b c e bits w v k : ℕ) : ℕ :=
  let W := binaryPreparedResponseWidth b c e bits w k
  let V := binaryResponseFactorWidth bits v
  binaryPreparedResponseBudget n b c e bits w k+8*stepBudget V+binaryPackedMatrixRationalBudget 65472 n W V+v+2

theorem binaryDecodedResponseInverse_spec (b : ℕ) (hb : 0<b) : ∃ c e : ℕ,
    ∀ {n : ℕ} (bits w v k : ℕ) (B : Matrix (Fin 65472) (Fin n) BinaryGaussianInteger) (d : List Bool),
    (∀ i j, (B i j).fits w) → d.length≤v →
    let R := binaryDecodedResponseInverse bits b B k d
    R.1.map BinaryGaussianRat.value=responseSparseRationalInverseAction bits b (B.map BinaryGaussianInteger.value) k
        (1/((b : ℚ)*(binaryValueLE d : ℚ)^2)) ∧
      (∀ i j, (R.1 i j).fits (binaryDecodedResponseInverseWidth b c e bits w v k)) ∧
      R.2≤binaryDecodedResponseInverseBudget n b c e bits w v k := by
  obtain ⟨c,e,hA⟩ := binaryPreparedResponseAction_spec b
  refine ⟨c,e,?_⟩
  intro n bits w v k B d hB hd R
  let A := binaryPreparedResponseAction bits b B k
  let F := (binaryResponseFactorExpression bits d).run
  let X := binaryPackedMatrixRational F.1 A.1
  let W := binaryPreparedResponseWidth b c e bits w k
  let V := binaryResponseFactorWidth bits v
  obtain ⟨hAe,hAw,hAd,hAC⟩ := hA bits w k B hB
  obtain ⟨hFc,hFe,hFw,hFC⟩ := binaryResponseFactorExpression_spec bits v d hd
  have hX := (binaryPackedMatrixRational_exact F.1 A.1 hFc).2
  have hXf (i : Fin 65472) (j : Fin n) : (X.1 i j).fits (V+2*W+2) :=
    binaryPackedMatrixRational_bits F.1 A.1 W V ⟨hFc,hFw⟩ hAd hAw i j
  have hXC := binaryPackedMatrixRational_cost F.1 A.1 W V ⟨hFc,hFw⟩ hAd hAw
  change X.1.map BinaryGaussianRat.value=_ ∧ (∀ i j, (X.1 i j).fits _) ∧ A.2+F.2+X.2+d.length+2≤_
  refine ⟨?_,hXf,?_⟩
  · rw [hX,show F.1.value=_ from hFe,responseSparseRationalInverseAction_exact,gaussianNeumannRational]
    have hNum := congrArg Prod.fst hAe
    have hDen := congrArg Prod.snd hAe
    change A.1.num.map BinaryGaussianInteger.value=_ at hNum
    change binaryValueLE A.1.den=_ at hDen
    rw [hNum,hDen,responseSparseNeumannAction_exact]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    have hE : (2 : ℚ)^bits/(binaryValueLE d : ℚ)^2=(1/((b : ℚ)*(binaryValueLE d : ℚ)^2))*((b : ℚ)*2^bits) := by
      have hB : (b : ℚ)≠0 := by exact_mod_cast hb.ne'
      by_cases hD : (binaryValueLE d : ℚ)=0
      · simp [hD]
      · field_simp [hB,hD]
    rw [hE]
  · change A.2≤_ at hAC
    change F.2≤8*stepBudget V at hFC
    change X.2≤binaryPackedMatrixRationalBudget 65472 n W V at hXC
    change _≤binaryPreparedResponseBudget n b c e bits w k+8*stepBudget V+binaryPackedMatrixRationalBudget 65472 n W V+v+2
    omega

end QMA1D
