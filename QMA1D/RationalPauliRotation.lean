import QMA1D.RationalCoreAxis
import QMA1D.ReferenceRotatedXYZ

/-! Compute the Pauli coordinate matrix of the common logical rotation. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def rationalPauliRotation (U : Matrix (Fin 2) (Fin 2) GaussianRat) (a b : PauliAxis) : ℚ :=
  (gaussianRatPauli a*(U*gaussianRatPauli b*Uᴴ)).trace.re/2

noncomputable section

private theorem gaussianRationalMatrixMul_converges {m n o : ℕ}
    {A : ℕ → Matrix (Fin m) (Fin n) GaussianRat} {B : ℕ → Matrix (Fin n) (Fin o) GaussianRat}
    {X : Matrix (Fin m) (Fin n) ℂ} {Y : Matrix (Fin n) (Fin o) ℂ}
    (hA : ∀ i j, GaussianRationalConvergence (fun p => A p i j) (X i j))
    (hB : ∀ i j, GaussianRationalConvergence (fun p => B p i j) (Y i j)) (i j) :
    GaussianRationalConvergence (fun p => (A p*B p) i j) ((X*Y) i j) := by
  simp only [Matrix.mul_apply]
  exact GaussianRationalConvergence.sum Finset.univ fun k _ => (hA i k).mul (hB k j)

theorem rationalPauliRotation_converges {U : ℕ → Matrix (Fin 2) (Fin 2) GaussianRat}
    {V : Matrix (Fin 2) (Fin 2) ℂ}
    (hU : ∀ i j, GaussianRationalConvergence (fun p => U p i j) (V i j)) (a b : PauliAxis) :
    RationalConvergence (fun p => rationalPauliRotation (U p) a b) (logicalPauliRotation V a b) := by
  have hP (k : PauliAxis) (i j : Fin 2) :
      GaussianRationalConvergence (fun _ => gaussianRatPauli k i j) (pauliMat k i j) := by
    rw [← gaussianRatPauli_exact k,Matrix.map_apply]
    exact GaussianRationalConvergence.constant _
  have hT (i j : Fin 2) : GaussianRationalConvergence (fun p => (U p)ᴴ i j) (Vᴴ i j) := (hU j i).star
  have hR := gaussianRationalMatrixMul_converges (gaussianRationalMatrixMul_converges hU (hP b)) hT
  have hD := gaussianRationalMatrixMul_converges (hP a) hR
  have hSum := GaussianRationalConvergence.sum (ι := Fin 2) Finset.univ (fun i _ => hD i i)
  have hHalf : RationalConvergence (fun _ => (2 : ℚ)⁻¹) (2 : ℝ)⁻¹ := by
    simpa only [Rat.cast_inv,Rat.cast_ofNat] using RationalConvergence.constant ((2 : ℚ)⁻¹)
  have hF (A : Matrix (Fin 2) (Fin 2) ℂ) : (A.trace/2).re=A.trace.re/2 := by
    rw [Complex.div_ofNat_re]
  change RationalConvergence (fun p => (gaussianRatPauli a*(U p*gaussianRatPauli b*(U p)ᴴ)).trace.re/2)
    (((pauliMat a*(V*pauliMat b*Vᴴ)).trace/2).re)
  rw [hF]
  simp only [div_eq_mul_inv]
  exact hSum.1.mul hHalf

end
end QMA1D
