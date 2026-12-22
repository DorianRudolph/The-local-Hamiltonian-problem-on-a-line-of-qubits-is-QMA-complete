import QMA1D.BinaryGaussianPacking
import QMA1D.RationalLeastSquaresPacked

/-! Charged least-squares iteration on the packed Gaussian-rational inputs. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000

private def binaryPackingRatio (a b : List Bool) : BinaryRationalExpression :=
  (word (binaryIntegerRat ⟨false,a⟩)).div (word (binaryIntegerRat ⟨false,b⟩))

private theorem binaryPackingRatio_spec (a b : List Bool) (w : ℕ) (ha : a.length≤w) (hb : b.length≤w) :
    let R := (binaryPackingRatio a b).run
    R.1.Canonical ∧ R.1.value=(binaryValueLE a : ℚ)/binaryValueLE b ∧
      RatFitsBits (4*(w+2)) R.1.value ∧ R.2≤4*stepBudget (4*(w+2)) := by
  intro R
  let E := binaryPackingRatio a b
  have h : E.literalsBounded (w+1) := ⟨⟨binaryIntegerRat_canonical _,binaryIntegerRat_bits _ w ha⟩,
    binaryIntegerRat_canonical _,binaryIntegerRat_bits _ w hb⟩
  obtain ⟨hc,he⟩ := E.run_exact (w+1) h
  have hV : E.value=(binaryValueLE a : ℚ)/binaryValueLE b := by simp [E,binaryPackingRatio,BinaryInteger.value]
  have hWidth : RatFitsBits (4*(w+2)) E.run.1.value := by rw [he]; exact E.value_bits (w+1) h
  exact ⟨hc,he.trans hV,hWidth,E.run_cost (w+1) (4*(w+2)) h le_rfl⟩

def binaryLeastSquaresIterate {n : ℕ} (T B : Matrix (Fin n) (Fin n) BinaryGaussianRat) (k : ℕ) :
    Matrix (Fin n) (Fin n) BinaryGaussianRat × ℕ :=
  let Q := binaryPackGaussianMatrix T
  let C := binaryPackGaussianMatrix B
  let N := binaryNeumannLoop Q.1.num C.1.num Q.1.den k
  let F := (binaryPackingRatio Q.1.den C.1.den).run
  let R := binaryPackedMatrixRational F.1 N.1
  (R.1,Q.2+C.2+N.2+F.2+R.2+1)

theorem binaryLeastSquaresIterate_exact {n : ℕ} (T B : Matrix (Fin n) (Fin n) BinaryGaussianRat) (k : ℕ)
    (hT : ∀ i j, (T i j).re.Canonical ∧ (T i j).im.Canonical) (hB : ∀ i j, (B i j).re.Canonical ∧ (B i j).im.Canonical) :
    let R := (binaryLeastSquaresIterate T B k).1
    (∀ i j, (R i j).re.Canonical ∧ (R i j).im.Canonical) ∧
      R.map BinaryGaussianRat.value=finiteLeastSquaresIterate (T.map BinaryGaussianRat.value) (B.map BinaryGaussianRat.value) k := by
  intro R
  let Q := (binaryPackGaussianMatrix T).1
  let C := (binaryPackGaussianMatrix B).1
  let N := (binaryNeumannLoop Q.num C.num Q.den k).1
  let F := (binaryPackingRatio Q.den C.den).run
  obtain ⟨hQ,hD⟩ := binaryPackGaussianMatrix_exact T hT
  obtain ⟨hC,hCden⟩ := binaryPackGaussianMatrix_exact B hB
  change Q.num.map BinaryGaussianInteger.value=_ at hQ
  change C.num.map BinaryGaussianInteger.value=_ at hC
  change binaryValueLE Q.den=_ at hD
  change binaryValueLE C.den=_ at hCden
  have hN := binaryNeumannLoop_exact Q.num C.num Q.den k
  rw [hQ,hC,hD] at hN
  obtain ⟨hF,hFe,_,_⟩ := binaryPackingRatio_spec Q.den C.den (Q.den.length+C.den.length) (Nat.le_add_right ..) (Nat.le_add_left ..)
  obtain ⟨hCan,hExact⟩ := binaryPackedMatrixRational_exact F.1 N hF
  refine ⟨hCan,?_⟩
  change (binaryPackedMatrixRational F.1 N).1.map BinaryGaussianRat.value=_
  rw [hExact,← finiteLeastSquaresIteratePacked_eq,finiteLeastSquaresIteratePacked,gaussianNeumannRational]
  change F.1.value=_ at hFe
  rw [hFe,hD,hCden]
  have hL := congrArg Prod.fst hN
  have hR := congrArg Prod.snd hN
  change N.num.map BinaryGaussianInteger.value=_ at hL
  change binaryValueLE N.den=_ at hR
  rw [hL,hR]
  simp only [one_div,div_eq_mul_inv]
  congr 3
  ring

def binaryLeastSquaresIterateBudget (n w k : ℕ) : ℕ :=
  let V := binaryPackGaussianWidth n w
  let p := 3*V+n+1
  let W := binaryNeumannLoopWidth p k
  let U := 4*(V+2)
  2*binaryPackGaussianBudget n w+(n*n+1+k*(binaryNeumannStepBudget n n W+1))+4*stepBudget U+
    binaryPackedMatrixRationalBudget n n W U+1

theorem binaryLeastSquaresIterate_cost {n : ℕ} (T B : Matrix (Fin n) (Fin n) BinaryGaussianRat) (k w : ℕ)
    (hT : ∀ i j, (T i j).fits w) (hB : ∀ i j, (B i j).fits w) :
    (binaryLeastSquaresIterate T B k).2≤binaryLeastSquaresIterateBudget n w k := by
  let Q := binaryPackGaussianMatrix T
  let C := binaryPackGaussianMatrix B
  let N := binaryNeumannLoop Q.1.num C.1.num Q.1.den k
  let F := (binaryPackingRatio Q.1.den C.1.den).run
  let V := binaryPackGaussianWidth n w
  let p := 3*V+n+1
  let W := binaryNeumannLoopWidth p k
  let U := 4*(V+2)
  obtain ⟨hQden,hQ,hQCost⟩ := binaryPackGaussianMatrix_resources T w hT
  obtain ⟨hCden,hC,hCCost⟩ := binaryPackGaussianMatrix_resources B w hB
  have hp : 3*V+1≤p := by dsimp only [p]; omega
  have hVp : V≤p := (by omega : V≤3*V+1).trans hp
  have hd : binaryValueLE Q.1.den≤2^p := (binaryValueLE_lt_radix _).le.trans (Nat.pow_le_pow_right (by decide) (hQden.trans hVp))
  have hn : n≤2^p := (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [p]; omega))
  have hBin {z : BinaryGaussianInteger} (h : z.fits (3*V)) : z.fits p ∧ gaussianIntegerMagnitude z.value≤2^p :=
    ⟨⟨h.1.trans (by omega),h.2.trans (by omega)⟩,(z.magnitude_le_of_fits _ h).trans (Nat.pow_le_pow_right (by decide) hp)⟩
  have hQp (i j : Fin n) := hBin (hQ i j)
  have hCp (i j : Fin n) := hBin (hC i j)
  have hNC := binaryNeumannLoop_cost Q.1.num C.1.num Q.1.den p k (hQden.trans hVp) hd hn hQp hCp
  obtain ⟨hN,hNden⟩ := binaryNeumannLoop_canonical_width Q.1.num C.1.num Q.1.den p k hd hn
    (fun i j => (hQp i j).2) (fun i j => (hCp i j).2)
  obtain ⟨hF,_,hFbits,hFcost⟩ := binaryPackingRatio_spec Q.1.den C.1.den V hQden hCden
  have hRC := binaryPackedMatrixRational_cost F.1 N.1 W U ⟨hF,hFbits⟩ hNden hN
  change Q.2+C.2+N.2+F.2+(binaryPackedMatrixRational F.1 N.1).2+1≤_
  change _≤2*binaryPackGaussianBudget n w+(n*n+1+k*(binaryNeumannStepBudget n n W+1))+4*stepBudget U+
    binaryPackedMatrixRationalBudget n n W U+1
  change N.2≤n*n+1+k*(binaryNeumannStepBudget n n W+1) at hNC
  change F.2≤4*stepBudget U at hFcost
  change Q.2≤_ at hQCost
  change C.2≤_ at hCCost
  omega

end QMA1D
