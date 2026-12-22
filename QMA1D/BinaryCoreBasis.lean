import QMA1D.BinaryCoreFilter
import QMA1D.BinaryGramNewton
import QMA1D.BinaryGaussianRatMatrixOps

/-! Charged construction of the normalized, phase-calibrated core basis. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def binaryResponseCoreBasis (p : ℕ) : Matrix (Fin 8) (Fin 2) BinaryGaussianRat × ℕ :=
  let k := (p+4).log2+1
  let r := p+4*k+10
  let l := 256*(r+1)
  let P := binaryProjectedCore (r+l+2) l
  let G := binaryGaussianRatMatrixMultiply (binaryGaussianRatMatrixStar P.1) P.1
  let X := binaryGramInverseSqrt G.1 k
  let Q := binaryGaussianRatMatrixMultiply P.1 X.1
  (Q.1,P.2+G.2+X.2+Q.2+30)

def binaryResponseCoreBasisBudget (a b c p : ℕ) : ℕ :=
  let k := (p+4).log2+1
  let r := p+4*k+10
  let l := 256*(r+1)
  let d := r+l+2
  let w := c+3*(d+c)*l
  let g := 73*(w+1)
  let W := w+binaryGramInverseSqrtWidth 2 g (p+4) 1
  binaryProjectedCoreBudget a b d l+(4*(binaryGaussianRatMatrixEntryBudget 8 w+1)+1)+
    binaryGramInverseSqrtBudget 2 g (p+4) 1+(16*(binaryGaussianRatMatrixEntryBudget 2 W+1)+1)+30

theorem binaryResponseCoreBasis_spec : ∃ a b c : ℕ, ∀ p,
    let R := binaryResponseCoreBasis p
    R.1.map BinaryGaussianRat.value=responseRationalCoreBasis p ∧
      (∀ i j, (R.1 i j).re.Canonical ∧ (R.1 i j).im.Canonical) ∧ R.2≤binaryResponseCoreBasisBudget a b c p := by
  obtain ⟨a,b,hP⟩ := binaryProjectedCore_spec
  obtain ⟨c,hPFits⟩ := responseProjectedCalibrationDyadic_bits
  refine ⟨a,b,c,?_⟩
  intro p R
  let k := (p+4).log2+1
  let r := p+4*k+10
  let l := 256*(r+1)
  let d := r+l+2
  let w := c+3*(d+c)*l
  let g := 73*(w+1)
  let W := w+binaryGramInverseSqrtWidth 2 g (p+4) 1
  let P := binaryProjectedCore d l
  let G := binaryGaussianRatMatrixMultiply (binaryGaussianRatMatrixStar P.1) P.1
  let X := binaryGramInverseSqrt G.1 k
  let Q := binaryGaussianRatMatrixMultiply P.1 X.1
  obtain ⟨hPV,hPc,hPC⟩ := hP d l
  have hPf (i : Fin 8) (j : Fin 2) : (P.1 i j).fits w := by
    have h := hPFits d l i j
    have hEq := congrArg (fun A : Matrix (Fin 8) (Fin 2) GaussianRat => A i j) hPV
    change (P.1 i j).value=_ at hEq
    rw [← hEq] at h
    exact BinaryGaussianRat.fits_of_value (hPc i j) h
  have hw : 0<w := ratFitsBits_pos (hPf 0 0).1.2
  obtain ⟨hGf,hGV,hGC⟩ := binaryGaussianRatMatrixMultiply_spec (binaryGaussianRatMatrixStar P.1) P.1 w hw
    (binaryGaussianRatMatrixStar_bits P.1 hPf) hPf
  have hXV := (binaryGramInverseSqrt_exact G.1 k (fun i j => ⟨(hGf i j).1.1,(hGf i j).2.1⟩)).2
  have hXf (i j : Fin 2) : (X.1 i j).fits W := BinaryGaussianRat.fits_mono
    (binaryGramInverseSqrt_bits G.1 g (p+4) 1 hGf i j) (Nat.le_add_left ..)
  have hXC := binaryGramInverseSqrt_cost G.1 g (p+4) 1 hGf
  have hW : w≤W := Nat.le_add_right ..
  obtain ⟨hQf,hQV,hQC⟩ := binaryGaussianRatMatrixMultiply_spec P.1 X.1 W (hw.trans_le hW)
    (fun i j => BinaryGaussianRat.fits_mono (hPf i j) hW) hXf
  change Q.1.map BinaryGaussianRat.value=_ ∧ (∀ i j, (Q.1 i j).re.Canonical ∧ (Q.1 i j).im.Canonical) ∧ P.2+G.2+X.2+Q.2+30≤_
  refine ⟨?_,fun i j => ⟨(hQf i j).1.1,(hQf i j).2.1⟩,?_⟩
  · change Q.1.map BinaryGaussianRat.value=_ at hQV
    change X.1.map BinaryGaussianRat.value=_ at hXV
    change G.1.map BinaryGaussianRat.value=_ at hGV
    change P.1.map BinaryGaussianRat.value=_ at hPV
    rw [hQV,hXV,hGV,binaryGaussianRatMatrixStar_exact,hPV,responseRationalCoreBasis]
    simp only [eagerFiniteMatrix_eq,responseProjectedCalibrationApprox,k,r,l,d]
  · change P.2≤binaryProjectedCoreBudget a b d l at hPC
    change G.2≤4*(binaryGaussianRatMatrixEntryBudget 8 w+1)+1 at hGC
    change X.2≤binaryGramInverseSqrtBudget 2 g (p+4) 1 at hXC
    change Q.2≤16*(binaryGaussianRatMatrixEntryBudget 2 W+1)+1 at hQC
    change _≤binaryProjectedCoreBudget a b d l+(4*(binaryGaussianRatMatrixEntryBudget 8 w+1)+1)+
      binaryGramInverseSqrtBudget 2 g (p+4) 1+(16*(binaryGaussianRatMatrixEntryBudget 2 W+1)+1)+30
    omega

end QMA1D
