import QMA1D.BinaryGaussianEncoding
import QMA1D.BinaryNeumannLoop
import QMA1D.ResponseSparseOperandBits

/-! The exact packed response recurrence has a charged binary implementation. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def binaryResponseNeumann (bits b : ℕ) {n : ℕ} (B : Matrix (Fin 65472) (Fin n) GaussianInt) (k : ℕ) :
    BinaryNeumannState 65472 n × ℕ :=
  binaryNeumannLoop ((responseNeumannNumerator bits b).map binaryEncodeGaussianInteger)
    (B.map binaryEncodeGaussianInteger) (binaryEncodeNatural (b*2^bits)) k

theorem binaryResponseNeumann_exact (bits b : ℕ) {n : ℕ} (B : Matrix (Fin 65472) (Fin n) GaussianInt) (k : ℕ) :
    let R := (binaryResponseNeumann bits b B k).1
    (R.num.map BinaryGaussianInteger.value,binaryValueLE R.den)=responseSparseNeumannAction bits b B k := by
  rw [responseSparseNeumannAction_exact]
  simpa only [binaryResponseNeumann,binaryEncodeGaussianMatrix_value,binaryEncodeNatural_value] using
    binaryNeumannLoop_exact ((responseNeumannNumerator bits b).map binaryEncodeGaussianInteger)
      (B.map binaryEncodeGaussianInteger) (binaryEncodeNatural (b*2^bits)) k

theorem binaryResponseNeumann_cost (b : ℕ) : ∃ c : ℕ, ∀ {n : ℕ} (bits v k : ℕ) (B : Matrix (Fin 65472) (Fin n) GaussianInt)
    (_hB : ∀ i j, gaussianIntegerMagnitude (B i j)≤2^v),
    let p := max (bits+c) v+1
    let W := binaryNeumannLoopWidth p k
    (binaryResponseNeumann bits b B k).2≤65472*n+1+k*(binaryNeumannStepBudget 65472 n W+1) := by
  obtain ⟨c,hC⟩ := responseNeumannNumerator_bits b
  refine ⟨c,?_⟩
  intro n bits v k B hB p W
  let d := b*2^bits
  let Q := responseNeumannNumerator bits b
  obtain ⟨hDen,hN,hQ⟩ := hC bits
  have hP₁ : bits+c<p := by dsimp only [p]; have := le_max_left (bits+c) v; omega
  have hP₂ : v<p := by dsimp only [p]; have := le_max_right (bits+c) v; omega
  have hPower (k : ℕ) (hk : k<p) : 2^k<2^p := Nat.pow_lt_pow_right (by decide : 1<(2 : ℕ)) hk
  have hQ' (i j : Fin 65472) : ((Q.map binaryEncodeGaussianInteger) i j).fits p ∧
      gaussianIntegerMagnitude ((Q.map binaryEncodeGaussianInteger) i j).value≤2^p := by
    have h := (hQ i j).trans_lt (hPower _ hP₁)
    exact ⟨binaryEncodeGaussianInteger_fits _ p h,by simpa only [Matrix.map_apply,binaryEncodeGaussianInteger_value] using h.le⟩
  have hB' (i : Fin 65472) (j : Fin n) : ((B.map binaryEncodeGaussianInteger) i j).fits p ∧
      gaussianIntegerMagnitude ((B.map binaryEncodeGaussianInteger) i j).value≤2^p := by
    have h := (hB i j).trans_lt (hPower _ hP₂)
    exact ⟨binaryEncodeGaussianInteger_fits _ p h,by simpa only [Matrix.map_apply,binaryEncodeGaussianInteger_value] using h.le⟩
  have hD : d<2^p := hDen.trans_lt (hPower _ hP₁)
  have hd : binaryValueLE (binaryEncodeNatural d)≤2^p := by simpa only [binaryEncodeNatural_value] using hD.le
  exact binaryNeumannLoop_cost _ _ _ p k (binaryEncodeNatural_fits d p hD) hd (hN.trans (hPower _ hP₁).le) hQ' hB'

end QMA1D
