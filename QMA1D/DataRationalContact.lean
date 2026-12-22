import QMA1D.Step1_DataBlock
import QMA1D.RationalSquareRoot
import QMA1D.GaussianRational
import QMA1D.BondTensorBasis

/-! Compute the eight-dimensional data contact to any prescribed precision. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000

private def dataContactLower (i j : Fin 8) : ℤ :=
  if i.val+1=j.val then 8-(j.val : ℤ) else 0

private def dataContactUpper (i j : Fin 8) : ℤ :=
  if i.val=j.val+1 then (j.val : ℤ)+1 else 0

def dataContactOffDiagonalCoefficient (i j : Fin 8) : ℚ :=
  (8*(dataContactLower i j : ℚ)+2*(dataContactUpper i j : ℚ))/28

def dataContactDickeRatio (i j : Fin 8) : ℚ := (Nat.choose 7 i.val : ℚ)/(Nat.choose 7 j.val : ℚ)

def dataRationalContact (p : ℕ) : Matrix (Fin 8) (Fin 8) GaussianRat :=
  Matrix.of fun i j =>
    ⟨(if i=j then 2 else 0)+dataContactOffDiagonalCoefficient i j*rationalSqrtDyadic (dataContactDickeRatio i j) p,
      if i=j then 1 else 0⟩

private theorem dataContact_entry (i j : Fin 8) :
    contactA i j = (if i=j then (2+Complex.I : ℂ) else 0) +
      (((dataContactOffDiagonalCoefficient i j : ℝ)*Real.sqrt (dataContactDickeRatio i j : ℝ) : ℝ) : ℂ) := by
  let a := Real.sqrt (Nat.choose 7 i.val : ℝ)
  let b := Real.sqrt (Nat.choose 7 j.val : ℝ)
  let l := dataContactLower i j
  let u := dataContactUpper i j
  have hRatio : Real.sqrt (dataContactDickeRatio i j : ℝ)=a/b := by
    rw [dataContactDickeRatio,Rat.cast_div,Rat.cast_natCast,Rat.cast_natCast,Real.sqrt_div (by positivity)]
  rw [contactA,Matrix.add_apply,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,hRatio]
  change (2+Complex.I)*(1 : Matrix (Fin 8) (Fin 8) ℂ) i j +
    (5/4)*(((a : ℂ)/(b : ℂ))*((l+u : ℤ) : ℂ)/7) +
    ((3/4)*Complex.I)*(((a : ℂ)/(b : ℂ))*Complex.I*((u-l : ℤ) : ℂ)/7) = _
  simp only [Matrix.one_apply,mul_ite,mul_one,mul_zero]
  rw [Complex.ofReal_mul,Complex.ofReal_div,dataContactOffDiagonalCoefficient]
  push_cast
  change _ = (if i=j then (2+Complex.I : ℂ) else 0)+
    (8*(l : ℂ)+2*(u : ℂ))/28*((a : ℂ)/(b : ℂ))
  have hI := Complex.I_mul_I
  linear_combination ((3/28 : ℂ)*((a : ℂ)/(b : ℂ))*((u : ℂ)-(l : ℂ))) * hI

theorem dataRationalContact_error (p : ℕ) :
    ‖(dataRationalContact p).map gaussianRatComplex-contactA‖ ≤ 192*(1/(2 : ℝ)^p) := by
  have hCoeff : ∀ i j : Fin 8, |dataContactOffDiagonalCoefficient i j| ≤ 3 := by decide +kernel
  rw [← operatorNorm_eq_l2]
  refine (operatorNorm_le_card_mul_entry_bound _ (B := 3*(1/(2 : ℝ)^p)) ?_).trans_eq ?_
  · intro i j
    let c : ℝ := dataContactOffDiagonalCoefficient i j
    let q := dataContactDickeRatio i j
    have hVal : ((dataRationalContact p).map gaussianRatComplex-contactA) i j =
        ((c*((rationalSqrtDyadic q p : ℝ)-Real.sqrt (q : ℝ)) : ℝ) : ℂ) := by
      simp only [Matrix.sub_apply,Matrix.map_apply,dataContact_entry,dataRationalContact,Matrix.of_apply]
      apply Complex.ext <;> by_cases he : i=j <;>
        simp [he,gaussianRatComplex_re,gaussianRatComplex_im,c,q,Complex.mul_re,Complex.mul_im] <;> ring
    rw [hVal,Complex.norm_real,Real.norm_eq_abs,abs_mul]
    exact mul_le_mul (by dsimp only [c]; exact_mod_cast hCoeff i j)
      (rationalSqrtDyadic_error (by dsimp [q,dataContactDickeRatio]; positivity) p).le (abs_nonneg _) (by norm_num)
  · norm_num; ring

end QMA1D
