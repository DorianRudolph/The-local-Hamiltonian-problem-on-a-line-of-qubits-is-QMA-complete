import QMA1D.BinaryCoreBisection
import QMA1D.BinaryGaussianEncoding
import QMA1D.BinaryGaussianPowerAction
import QMA1D.BinaryPackedRationalOutput
import QMA1D.RationalCorePackedBits

/-! Charged construction and application of the packed core filter. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def binaryCorePowerWord (p : ℕ) : List Bool := List.replicate p false ++ [true]

@[simp] theorem binaryCorePowerWord_value (p : ℕ) : binaryValueLE (binaryCorePowerWord p)=2^p := binaryTwoPower_word_value p

@[simp] theorem binaryCorePowerWord_length (p : ℕ) : (binaryCorePowerWord p).length=p+1 := by simp [binaryCorePowerWord]

def binaryIntegerDiagonal {n : ℕ} (a : BinaryInteger) : Matrix (Fin n) (Fin n) BinaryGaussianInteger :=
  Matrix.of fun i j => if i=j then ⟨a,⟨false,[]⟩⟩ else ⟨⟨false,[]⟩,⟨false,[]⟩⟩

theorem binaryIntegerDiagonal_exact {n : ℕ} (a : BinaryInteger) :
    (binaryIntegerDiagonal (n := n) a).map BinaryGaussianInteger.value=(a.value : GaussianInt) • 1 := by
  ext i j : 1
  simp only [binaryIntegerDiagonal,Matrix.map_apply,Matrix.of_apply,Matrix.smul_apply,Matrix.one_apply]
  split_ifs with h
  · rw [smul_eq_mul,mul_one,Zsqrtd.intCast_val]
    rfl
  · rw [smul_zero]
    rfl

theorem binaryIntegerDiagonal_bits {n w : ℕ} (a : BinaryInteger) (ha : a.magnitude.length≤w) (i j : Fin n) :
    (binaryIntegerDiagonal a i j).fits w := by
  simp only [binaryIntegerDiagonal,Matrix.of_apply]
  split_ifs
  · exact ⟨ha,Nat.zero_le _⟩
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩

def binaryCoreFilterMatrix (p : ℕ) : Matrix (Fin 8) (Fin 8) BinaryGaussianInteger × ℕ :=
  let t := binaryCoreBisectionIndex p
  let d : BinaryInteger := ⟨false,binaryCorePowerWord (p+9)⟩
  let a := d.add t.1.numerator
  let C := binaryGaussianMatrixScale (binaryCorePowerWord p) (eagerFiniteMatrix (responseCoreMatrixNum.map binaryEncodeGaussianInteger))
  let R := binaryGaussianMatrixSub (binaryIntegerDiagonal a.1) C.1
  (R.1,t.2+a.2+C.2+R.2+2*p+75)

def binaryCoreFilterMatrixBudget (w p : ℕ) : ℕ :=
  binaryCoreBisectionBudget p+(24*w+8)+64*(4*(2+w*(24*w+8))+144*w+21)+64*(50*(3*w+1)+25)+2*p+75

theorem binaryCoreFilterMatrix_spec : ∃ c : ℕ, ∀ p,
    let R := binaryCoreFilterMatrix p
    R.1.map BinaryGaussianInteger.value=responseCoreDyadicFilterNumerator p ∧
      (∀ i j, (R.1 i j).fits (3*(p+c+10)+2)) ∧ R.2≤binaryCoreFilterMatrixBudget (p+c+10) p := by
  obtain ⟨c,hC⟩ := gaussianIntegerMagnitude_le_two_pow responseCoreMatrixNum
  refine ⟨c,?_⟩
  intro p R
  let t := binaryCoreBisectionIndex p
  let d : BinaryInteger := ⟨false,binaryCorePowerWord (p+9)⟩
  let a := d.add t.1.numerator
  let F := eagerFiniteMatrix (responseCoreMatrixNum.map binaryEncodeGaussianInteger)
  let C := binaryGaussianMatrixScale (binaryCorePowerWord p) F
  let W := p+c+10
  obtain ⟨ht,hTV,hTC⟩ := binaryCoreBisectionIndex_spec p
  have hVal := BinaryRational.numerator_value_of_intCast ht (coreBisectionIndex p) hTV
  have hNV : t.1.numerator.value=coreBisectionIndex p := hVal
  have hTfit : t.1.numerator.magnitude.length≤W := by
    have h : RatFitsBits (p+3) t.1.value := by
      rw [show t.1.value=_ from hTV]
      exact ratFitsBits_intCast _ (coreBisectionIndex_magnitude p) (by omega)
    exact (BinaryRational.fits_of_canonical ht h).1.trans (by dsimp only [W]; omega)
  have hDfit : d.magnitude.length≤W := by simp [d,W]
  obtain ⟨hAf,hAC⟩ := d.add_size_cost t.1.numerator W hDfit hTfit
  have hF (i j : Fin 8) : (F i j).fits W := by
    simp only [F,eagerFiniteMatrix_apply,Matrix.map_apply]
    exact binaryEncodeGaussianInteger_fits _ W ((hC i j).trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp only [W]; omega)))
  obtain ⟨hCf,hCC⟩ := binaryGaussianMatrixScale_size_cost (binaryCorePowerWord p) F W (by simp [W]; omega) hF
  have hA (i j : Fin 8) : (binaryIntegerDiagonal a.1 i j).fits (3*W+1) := by
    exact binaryIntegerDiagonal_bits a.1 (hAf.trans (by omega)) i j
  obtain ⟨hFout,hRC⟩ := binaryGaussianMatrixSub_size_cost (binaryIntegerDiagonal a.1) C.1 (3*W+1) hA hCf
  refine ⟨?_,hFout,?_⟩
  · change (binaryGaussianMatrixSub (binaryIntegerDiagonal a.1) C.1).1.map BinaryGaussianInteger.value=_
    rw [binaryGaussianMatrixSub_exact,binaryIntegerDiagonal_exact,
      show C.1.map BinaryGaussianInteger.value=(binaryValueLE (binaryCorePowerWord p) : GaussianInt) • F.map BinaryGaussianInteger.value from
        binaryGaussianMatrixScale_exact _ _,binaryCorePowerWord_value,show a.1.value=d.value+t.1.numerator.value from BinaryInteger.add_exact ..,
      hNV,show d.value=(responseCoreDyadicFilterDenominator p : ℤ) by
        simp [d,BinaryInteger.value,responseCoreDyadicFilterDenominator],
      show F.map BinaryGaussianInteger.value=responseCoreMatrixNum by rw [show F=_ from eagerFiniteMatrix_eq _,binaryEncodeGaussianMatrix_value],
      responseCoreDyadicFilterNumerator,Int.cast_add,Int.cast_natCast,add_smul]
    abel
  · change t.2≤_ at hTC
    change a.2≤_ at hAC
    change C.2≤_ at hCC
    change t.2+a.2+C.2+(binaryGaussianMatrixSub (binaryIntegerDiagonal a.1) C.1).2+2*p+75≤_
    change _≤binaryCoreBisectionBudget p+(24*W+8)+64*(4*(2+W*(24*W+8))+144*W+21)+64*(50*(3*W+1)+25)+2*p+75
    omega

def binaryProjectedCore (p k : ℕ) : Matrix (Fin 8) (Fin 2) BinaryGaussianRat × ℕ :=
  let F := binaryCoreFilterMatrix p
  let B := eagerFiniteMatrix (responseCalibrationBasisNum.map binaryEncodeGaussianInteger)
  let Q := binaryGaussianPowerAction F.1 B k
  let d := (p+9)*k+256
  let R := binaryPackedMatrixRational (binaryEncodeRational 1) ⟨Q.1,binaryCorePowerWord d⟩
  (R.1,F.2+Q.2+R.2+d+17)

def binaryProjectedCoreBudget (c s p k : ℕ) : ℕ :=
  let W := p+c+10
  let b := 3*W+s+4
  let d := (p+9)*k+256
  let V := binaryPowerActionWidth b k+d+1
  binaryCoreFilterMatrixBudget W p+(1+k*binaryGaussianPowerActionStepBudget 8 2 V)+
    binaryPackedMatrixRationalBudget 8 2 V 1+d+17

theorem binaryProjectedCore_spec : ∃ c s : ℕ, ∀ p k,
    let R := binaryProjectedCore p k
    R.1.map BinaryGaussianRat.value=responseProjectedCalibrationDyadic p k ∧
      (∀ i j, (R.1 i j).re.Canonical ∧ (R.1 i j).im.Canonical) ∧ R.2≤binaryProjectedCoreBudget c s p k := by
  obtain ⟨c,hC⟩ := binaryCoreFilterMatrix_spec
  obtain ⟨s,hS⟩ := gaussianIntegerMagnitude_le_two_pow responseCalibrationBasisNum
  refine ⟨c,s,?_⟩
  intro p k Out
  let F := binaryCoreFilterMatrix p
  let B := eagerFiniteMatrix (responseCalibrationBasisNum.map binaryEncodeGaussianInteger)
  let Q := binaryGaussianPowerAction F.1 B k
  let d := (p+9)*k+256
  let Z : BinaryNeumannState 8 2 := ⟨Q.1,binaryCorePowerWord d⟩
  let R := binaryPackedMatrixRational (binaryEncodeRational 1) Z
  let W := p+c+10
  let b := 3*W+s+4
  let V := binaryPowerActionWidth b k+d+1
  obtain ⟨hF,hFits,hCost⟩ := hC p
  have hB : B.map BinaryGaussianInteger.value=responseCalibrationBasisNum := by
    rw [show B=_ from eagerFiniteMatrix_eq _,binaryEncodeGaussianMatrix_value]
  have h₈ : 8≤2^b := by
    change (2:ℕ)^3≤_
    exact Nat.pow_le_pow_right (by decide) (by dsimp only [b]; omega)
  have hFB (i j : Fin 8) : (F.1 i j).fits b ∧ gaussianIntegerMagnitude (F.1 i j).value≤2^b := by
    obtain ⟨hr,hi⟩ := hFits i j
    have h := (F.1 i j).magnitude_le_of_fits (3*W+2) (hFits i j)
    exact ⟨⟨hr.trans (by dsimp only [b,W] at *; omega),hi.trans (by dsimp only [b,W] at *; omega)⟩,
      h.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [b]; omega))⟩
  have hBB (i : Fin 8) (j : Fin 2) : (B i j).fits b ∧ gaussianIntegerMagnitude (B i j).value≤2^b := by
    simp only [B,eagerFiniteMatrix_apply,Matrix.map_apply,binaryEncodeGaussianInteger_value]
    have h : s<b := by dsimp only [b]; omega
    exact ⟨binaryEncodeGaussianInteger_fits _ _ ((hS i j).trans_lt (Nat.pow_lt_pow_right (by decide) h)),
      (hS i j).trans (Nat.pow_le_pow_right (by decide) h.le)⟩
  have hVW : binaryPowerActionWidth b k≤V := by dsimp only [V]; omega
  have hQC := binaryGaussianPowerAction_cost F.1 B b k V h₈ hFB hBB hVW
  have hQF (i : Fin 8) (j : Fin 2) : (Z.num i j).fits V := by
    obtain ⟨hr,hi⟩ := binaryGaussianPowerAction_bits F.1 B b k h₈ (fun i j => (hFB i j).2) hBB i j
    exact ⟨hr.trans hVW,hi.trans hVW⟩
  have hQ := binaryGaussianPowerAction_exact F.1 B k
  change F.1.map BinaryGaussianInteger.value=_ at hF
  rw [hF,hB] at hQ
  have h1 : (binaryEncodeRational 1).Canonical ∧ RatFitsBits 1 (binaryEncodeRational 1).value := by
    exact ⟨binaryEncodeRational_canonical _,by rw [binaryEncodeRational_exact]; unfold RatFitsBits; decide⟩
  obtain ⟨hCan,hExact⟩ := binaryPackedMatrixRational_exact (binaryEncodeRational 1) Z h1.1
  have hRC := binaryPackedMatrixRational_cost (binaryEncodeRational 1) Z V 1 h1
    (by change (binaryCorePowerWord d).length≤V; rw [binaryCorePowerWord_length]; dsimp only [V]; omega) hQF
  change R.1.map BinaryGaussianRat.value=_ ∧ (∀ i j, (R.1 i j).re.Canonical ∧ (R.1 i j).im.Canonical) ∧
    F.2+Q.2+R.2+d+17≤_
  refine ⟨?_,hCan,?_⟩
  · rw [show R.1.map BinaryGaussianRat.value=_ from hExact,← responseProjectedCalibrationDyadicPacked_eq,
      responseProjectedCalibrationDyadicPacked,gaussianRationalOfPacked,
      show Z.num.map BinaryGaussianInteger.value=_ from hQ,binaryEncodeRational_exact]
    have hDen : binaryValueLE Z.den=(responseCoreDyadicFilterDenominator p)^k*2^256 := by
      simp only [Z,binaryCorePowerWord_value,responseCoreDyadicFilterDenominator,d,pow_add,pow_mul]
    rw [hDen]
  · change F.2≤binaryCoreFilterMatrixBudget W p at hCost
    change Q.2≤1+k*binaryGaussianPowerActionStepBudget 8 2 V at hQC
    change R.2≤binaryPackedMatrixRationalBudget 8 2 V 1 at hRC
    change _≤binaryCoreFilterMatrixBudget W p+(1+k*binaryGaussianPowerActionStepBudget 8 2 V)+
      binaryPackedMatrixRationalBudget 8 2 V 1+d+17
    omega

end QMA1D
