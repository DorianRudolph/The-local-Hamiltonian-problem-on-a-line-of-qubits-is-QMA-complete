import QMA1D.TwoLevelAxisAlignment
import QMA1D.LogicalPauliRotation

/-! Extract the longitudinal rotation directly from a nonscalar Hermitian doublet. -/

namespace QMA1D

open Matrix

noncomputable section

def twoLevelScalar (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ((A 0 0).re+(A 1 1).re)/2
def twoLevelX (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (A 0 1).re
def twoLevelY (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := -(A 0 1).im
def twoLevelZ (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ((A 0 0).re-(A 1 1).re)/2

theorem twoLevelCoordinates_decomposition (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) :
    A=(twoLevelScalar A : ℂ) • 1+twoLevelPauliMatrix (twoLevelX A) (twoLevelY A) (twoLevelZ A) := by
  have hd₀ : (A 0 0).im=0 := by
    have h := congrArg Complex.im (hA.apply 0 0)
    simp only [Complex.star_def,Complex.conj_im] at h
    linarith
  have hd₁ : (A 1 1).im=0 := by
    have h := congrArg Complex.im (hA.apply 1 1)
    simp only [Complex.star_def,Complex.conj_im] at h
    linarith
  have hl := hA.apply 1 0
  simp only [Complex.star_def] at hl
  ext i j : 1
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [twoLevelScalar,twoLevelPauliMatrix,twoLevelX,twoLevelY,twoLevelZ,Matrix.one_apply,
      Complex.mul_re,Complex.mul_im,hd₀,hd₁,← hl] <;> ring

def twoLevelRotation (A : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  twoLevelAxisBasis (decide (0≤twoLevelZ A)) (twoLevelX A) (twoLevelY A) (twoLevelZ A)

def twoLevelSplitting (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  twoLevelAxisLength (twoLevelX A) (twoLevelY A) (twoLevelZ A)

theorem twoLevelRotation_decomposition (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian)
    (hn : ∀ a : ℂ, A≠a • 1) :
    0<twoLevelSplitting A ∧ (twoLevelRotation A)ᴴ*twoLevelRotation A=1 ∧
    A=(twoLevelScalar A : ℂ) • 1+(twoLevelSplitting A : ℂ) • rotatedLogicalPauli (twoLevelRotation A) .Z := by
  let x := twoLevelX A
  let y := twoLevelY A
  let z := twoLevelZ A
  let U := twoLevelRotation A
  let r := twoLevelSplitting A
  have hN : 0<x^2+y^2+z^2 := by
    by_contra! h
    have hx : x=0 := by nlinarith only [h,sq_nonneg y,sq_nonneg z]
    have hy : y=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg z]
    have hz : z=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg y]
    apply hn (twoLevelScalar A : ℂ)
    calc
      _ = (twoLevelScalar A : ℂ) • 1+twoLevelPauliMatrix x y z := twoLevelCoordinates_decomposition A hA
      _ = _ := by
        rw [hx,hy,hz]
        have hzero : twoLevelPauliMatrix 0 0 0=0 := by
          ext i j : 1
          fin_cases i <;> fin_cases j <;> simp [twoLevelPauliMatrix]
        rw [hzero,add_zero]
  let b := decide (0≤z)
  have hB : if b then 0≤z else z≤0 := by
    by_cases h : 0≤z
    · simp [b,h]
    · simp [b,h,le_of_not_ge h]
  obtain ⟨hU,hD⟩ := twoLevelAxisBasis_diagonalizes x y z hN b hB
  have hR : 0<r := Real.sqrt_pos.mpr hN
  refine ⟨hR,hU,?_⟩
  have hIso : U*Uᴴ=1 := mul_eq_one_comm.mp hU
  have hh : U*(Uᴴ*twoLevelPauliMatrix x y z*U)*Uᴴ=twoLevelPauliMatrix x y z := by
    calc
      _ = (U*Uᴴ)*twoLevelPauliMatrix x y z*(U*Uᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hIso,Matrix.one_mul,Matrix.mul_one]
  change Uᴴ*twoLevelPauliMatrix x y z*U=Matrix.diagonal ![(r : ℂ),-(r : ℂ)] at hD
  have hDiag : Matrix.diagonal ![(r : ℂ),-(r : ℂ)]=(r : ℂ) • pauliZ := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [pauliZ]
  rw [hD,hDiag,Matrix.mul_smul,Matrix.smul_mul] at hh
  exact (twoLevelCoordinates_decomposition A hA).trans (congrArg (((twoLevelScalar A : ℂ) • 1) + ·) hh.symm)

end
end QMA1D
