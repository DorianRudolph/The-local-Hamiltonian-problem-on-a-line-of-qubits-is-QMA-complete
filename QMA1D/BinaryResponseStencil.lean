import QMA1D.BinaryCoreFilter
import QMA1D.BinaryResponseNeumann

/-! Charged construction of the integer matrix and denominator of the response recurrence. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

attribute [local irreducible] binaryGaussianMatrixScale binaryGaussianMatrixSub responseIntegerStencil

def binaryResponseDiagonal (bits b : ℕ) : BinaryInteger × ℕ :=
  let t := binaryCoreBisectionIndex bits
  let d : BinaryInteger := ⟨false,binaryCorePowerWord bits⟩
  let x := (binaryEncodeInteger ((b : ℤ)-15)).multiply d
  let y := t.1.numerator.add t.1.numerator
  let a := x.1.add y.1
  (a.1,t.2+x.2+y.2+a.2+bits+4)

def binaryResponseDiagonalBudget (w bits : ℕ) : ℕ :=
  binaryCoreBisectionBudget bits+(2+w*(24*w+8))+(24*w+8)+(24*(3*w)+8)+bits+4

theorem binaryResponseDiagonal_spec (b : ℕ) : ∃ c : ℕ, ∀ bits,
    let R := binaryResponseDiagonal bits b
    R.1.value=(b : ℤ)*(2 : ℤ)^bits-(15*(2 : ℤ)^bits-2*coreBisectionIndex bits) ∧
      R.1.magnitude.length≤3*(bits+c+3)+1 ∧ R.2≤binaryResponseDiagonalBudget (bits+c+3) bits := by
  obtain ⟨c,hc⟩ := gaussianIntegerMagnitude_le_two_pow (fun (_ : Fin 1) (_ : Fin 1) => (((b : ℤ)-15) : GaussianInt))
  refine ⟨c+1,?_⟩
  intro bits R
  let W := bits+(c+1)+3
  let t := binaryCoreBisectionIndex bits
  let d : BinaryInteger := ⟨false,binaryCorePowerWord bits⟩
  let c₀ : ℤ := (b : ℤ)-15
  let x := (binaryEncodeInteger c₀).multiply d
  let y := t.1.numerator.add t.1.numerator
  let a := x.1.add y.1
  obtain ⟨hCan,hExact,hCost⟩ := binaryCoreBisectionIndex_spec bits
  have ht := BinaryRational.numerator_value_of_intCast hCan _ hExact
  have htf : t.1.numerator.magnitude.length≤W := by
    have h : RatFitsBits (bits+3) t.1.value := by
      rw [show t.1.value=_ from hExact]
      exact ratFitsBits_intCast _ (coreBisectionIndex_magnitude bits) (by omega)
    exact (BinaryRational.fits_of_canonical hCan h).1.trans (by dsimp only [W]; omega)
  have hcf : (binaryEncodeInteger c₀).magnitude.length≤W := by
    have hm : c₀.natAbs≤2^c := by
      have h := hc 0 0
      change gaussianIntegerMagnitude (c₀ : GaussianInt)≤2^c at h
      simpa only [gaussianIntegerMagnitude,Zsqrtd.re_intCast,Zsqrtd.im_intCast,Int.natAbs_zero,add_zero] using h
    exact binaryEncodeNatural_fits _ _ (hm.trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp only [W]; omega)))
  have hdf : d.magnitude.length≤W := by simp [d,W]; omega
  obtain ⟨hxf,hxc⟩ := BinaryInteger.multiply_size_cost (binaryEncodeInteger c₀) d W hcf hdf
  obtain ⟨hyf,hyc⟩ := BinaryInteger.add_size_cost t.1.numerator t.1.numerator W htf htf
  obtain ⟨haf,hac⟩ := BinaryInteger.add_size_cost x.1 y.1 (3*W) hxf (hyf.trans (by dsimp only [W]; omega))
  refine ⟨?_,haf,?_⟩
  · change a.1.value=_
    rw [show a.1.value=x.1.value+y.1.value from BinaryInteger.add_exact ..,
      show x.1.value=(binaryEncodeInteger c₀).value*d.value from BinaryInteger.multiply_exact ..,
      show y.1.value=t.1.numerator.value+t.1.numerator.value from BinaryInteger.add_exact ..,
      show t.1.numerator.value=_ from ht,binaryEncodeInteger_value,
      show d.value=(2 : ℤ)^bits by simp [d,BinaryInteger.value]]
    unfold c₀
    ring
  · change t.2≤_ at hCost
    change x.2≤_ at hxc
    change y.2≤_ at hyc
    change a.2≤_ at hac
    change t.2+x.2+y.2+a.2+bits+4≤_
    change _≤binaryCoreBisectionBudget bits+(2+W*(24*W+8))+(24*W+8)+(24*(3*W)+8)+bits+4
    omega

def binaryResponseStencil (bits b : ℕ) : Matrix (Fin 65472) (Fin 65472) BinaryGaussianInteger × ℕ :=
  let a := binaryResponseDiagonal bits b
  let S := eagerFiniteMatrix (responseIntegerStencil.map binaryEncodeGaussianInteger)
  let P := binaryGaussianMatrixScale (binaryCorePowerWord bits) S
  let R := binaryGaussianMatrixSub (binaryIntegerDiagonal a.1) P.1
  (R.1,a.2+P.2+R.2+bits+65472*65472+1)

def binaryResponseStencilBudget (c d bits : ℕ) : ℕ :=
  let w := bits+c+d+4
  binaryResponseDiagonalBudget (bits+c+3) bits+
    65472*65472*(4*(2+w*(24*w+8))+144*w+21)+65472*65472*(50*(3*w+1)+25)+bits+65472*65472+1

theorem binaryResponseStencil_spec (b : ℕ) : ∃ c d : ℕ, ∀ bits,
    let R := binaryResponseStencil bits b
    R.1.map BinaryGaussianInteger.value=responseNeumannNumerator bits b ∧
      (∀ i j, (R.1 i j).fits (3*(bits+c+d+4)+2)) ∧ R.2≤binaryResponseStencilBudget c d bits := by
  obtain ⟨c,hC⟩ := binaryResponseDiagonal_spec b
  obtain ⟨d,hD⟩ := gaussianIntegerMagnitude_le_two_pow responseIntegerStencil
  refine ⟨c,d,?_⟩
  intro bits R
  let a := binaryResponseDiagonal bits b
  let S := eagerFiniteMatrix (responseIntegerStencil.map binaryEncodeGaussianInteger)
  let P := binaryGaussianMatrixScale (binaryCorePowerWord bits) S
  let W := bits+c+d+4
  obtain ⟨hA,hAf,hAC⟩ := hC bits
  have hS (i j : Fin 65472) : (S i j).fits W := by
    simp only [S,eagerFiniteMatrix_apply,Matrix.map_apply]
    exact binaryEncodeGaussianInteger_fits _ _ ((hD i j).trans_lt (Nat.pow_lt_pow_right (by decide) (by dsimp only [W]; omega)))
  obtain ⟨hPf,hPC⟩ := binaryGaussianMatrixScale_size_cost (binaryCorePowerWord bits) S W (by simp [W]; omega) hS
  have hA' (i j : Fin 65472) : (binaryIntegerDiagonal a.1 i j).fits (3*W+1) :=
    binaryIntegerDiagonal_bits a.1 (hAf.trans (by dsimp only [W]; omega)) i j
  obtain ⟨hR,hRC⟩ := binaryGaussianMatrixSub_size_cost (binaryIntegerDiagonal a.1) P.1 (3*W+1) hA' hPf
  simp only [R,binaryResponseStencil]
  refine ⟨?_,fun i j => ?_,?_⟩
  · change (binaryGaussianMatrixSub (binaryIntegerDiagonal a.1) P.1).1.map BinaryGaussianInteger.value=_
    rw [binaryGaussianMatrixSub_exact,binaryIntegerDiagonal_exact,
      show P.1.map BinaryGaussianInteger.value=_ from binaryGaussianMatrixScale_exact (binaryCorePowerWord bits) S,
      show S.map BinaryGaussianInteger.value=responseIntegerStencil by rw [show S=_ from eagerFiniteMatrix_eq _,binaryEncodeGaussianMatrix_value],
      binaryCorePowerWord_value,show a.1.value=_ from hA,responseNeumannNumerator]
    push_cast
    rfl
  · have hh := hR i j
    change ((binaryGaussianMatrixSub (binaryIntegerDiagonal a.1) P.1).1 i j).fits (3*W+1+1) at hh
    exact hh
  · change a.2≤_ at hAC
    change P.2≤_ at hPC
    change a.2+P.2+(binaryGaussianMatrixSub (binaryIntegerDiagonal a.1) P.1).2+bits+65472*65472+1≤_
    unfold binaryResponseStencilBudget
    dsimp only [W] at *
    omega

def binaryResponseDenominator (bits b : ℕ) : List Bool := List.replicate bits false++binaryEncodeNatural b

@[simp] theorem binaryResponseDenominator_value (bits b : ℕ) :
    binaryValueLE (binaryResponseDenominator bits b)=b*2^bits := by
  induction bits with
  | zero => simp [binaryResponseDenominator]
  | succ bits ih =>
    simp only [binaryResponseDenominator,List.replicate_succ,List.cons_append,binaryValueLE,Bool.toNat_false,zero_add]
    rw [show binaryValueLE (List.replicate bits false ++ binaryEncodeNatural b)=_ from ih,pow_succ]
    ring

theorem binaryResponseDenominator_length (bits b : ℕ) : (binaryResponseDenominator bits b).length≤bits+b.log2+1 := by
  have h := binaryEncodeNatural_fits b (b.log2+1) Nat.lt_log2_self
  simp only [binaryResponseDenominator,List.length_append,List.length_replicate]
  omega

def binaryPreparedResponseAction (bits b : ℕ) {n : ℕ} (B : Matrix (Fin 65472) (Fin n) BinaryGaussianInteger) (k : ℕ) :
    BinaryNeumannState 65472 n × ℕ :=
  let A := binaryResponseStencil bits b
  let R := binaryNeumannLoop A.1 B (binaryResponseDenominator bits b) k
  (R.1,A.2+R.2+bits+b.log2+2)

def binaryPreparedResponseWidth (b c d bits w k : ℕ) : ℕ :=
  binaryNeumannLoopWidth (3*(bits+c+d+4)+w+b.log2+17) k

def binaryPreparedResponseBudget (n b c d bits w k : ℕ) : ℕ :=
  let W := binaryPreparedResponseWidth b c d bits w k
  binaryResponseStencilBudget c d bits+(65472*n+1+k*(binaryNeumannStepBudget 65472 n W+1))+bits+b.log2+2

theorem binaryPreparedResponseAction_spec (b : ℕ) : ∃ c d : ℕ, ∀ {n : ℕ} (bits w k : ℕ)
    (B : Matrix (Fin 65472) (Fin n) BinaryGaussianInteger), (∀ i j, (B i j).fits w) →
    let R := binaryPreparedResponseAction bits b B k
    let W := binaryPreparedResponseWidth b c d bits w k
    (R.1.num.map BinaryGaussianInteger.value,binaryValueLE R.1.den)=responseSparseNeumannAction bits b (B.map BinaryGaussianInteger.value) k ∧
      (∀ i j, (R.1.num i j).fits W) ∧ R.1.den.length≤W ∧ R.2≤binaryPreparedResponseBudget n b c d bits w k := by
  obtain ⟨c,d,hA⟩ := binaryResponseStencil_spec b
  refine ⟨c,d,?_⟩
  intro n bits w k B hB R W
  let A := binaryResponseStencil bits b
  let Q := binaryNeumannLoop A.1 B (binaryResponseDenominator bits b) k
  let p := 3*(bits+c+d+4)+w+b.log2+17
  obtain ⟨hAe,hAf,hAC⟩ := hA bits
  have hD : (binaryResponseDenominator bits b).length≤p :=
    (binaryResponseDenominator_length bits b).trans (by dsimp only [p]; omega)
  have hD' : binaryValueLE (binaryResponseDenominator bits b)≤2^p :=
    (binaryValueLE_lt_radix _).le.trans (Nat.pow_le_pow_right (by decide) hD)
  have hn : 65472≤2^p := (show 65472≤(2:ℕ)^16 by decide).trans (Nat.pow_le_pow_right (by decide) (by dsimp only [p]; omega))
  have hFit {x : BinaryGaussianInteger} {v : ℕ} (hv : v+1≤p) (h : x.fits v) : x.fits p ∧ gaussianIntegerMagnitude x.value≤2^p :=
    ⟨⟨h.1.trans (by omega),h.2.trans (by omega)⟩,(x.magnitude_le_of_fits _ h).trans (Nat.pow_le_pow_right (by decide) hv)⟩
  have hAQ (i j : Fin 65472) : (A.1 i j).fits p ∧ gaussianIntegerMagnitude (A.1 i j).value≤2^p :=
    hFit (by dsimp only [p]; omega) (hAf i j)
  have hBQ (i : Fin 65472) (j : Fin n) : (B i j).fits p ∧ gaussianIntegerMagnitude (B i j).value≤2^p :=
    hFit (by dsimp only [p]; omega) (hB i j)
  have hQC := binaryNeumannLoop_cost A.1 B (binaryResponseDenominator bits b) p k hD hD' hn hAQ hBQ
  obtain ⟨hQB,hQD⟩ := binaryNeumannLoop_canonical_width A.1 B (binaryResponseDenominator bits b) p k hD' hn
    (fun i j => (hAQ i j).2) (fun i j => (hBQ i j).2)
  have hQ := binaryNeumannLoop_exact A.1 B (binaryResponseDenominator bits b) k
  change A.1.map BinaryGaussianInteger.value=_ at hAe
  rw [hAe,binaryResponseDenominator_value,← responseSparseNeumannAction_exact] at hQ
  refine ⟨hQ,hQB,hQD,?_⟩
  change A.2≤_ at hAC
  change Q.2≤65472*n+1+k*(binaryNeumannStepBudget 65472 n W+1) at hQC
  change A.2+Q.2+bits+b.log2+2≤_
  change _≤binaryResponseStencilBudget c d bits+(65472*n+1+k*(binaryNeumannStepBudget 65472 n W+1))+bits+b.log2+2
  omega

end QMA1D
