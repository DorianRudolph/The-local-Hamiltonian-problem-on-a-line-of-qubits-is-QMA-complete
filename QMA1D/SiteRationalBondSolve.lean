import QMA1D.SiteRationalEffectError
import QMA1D.FiniteRationalMatrixSolve

/-! Solve each Part I lookup table using two fixed-size occupation bases. -/

namespace QMA1D

open Matrix
open scoped Kronecker

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def siteMatrixEntryIndex : (Fin 8 × Fin 8) ≃ Fin 64 := finProdFinEquiv

def siteMomentBasisMatrix {R : Type*} (A : Fin 64 → Matrix (Fin 8) (Fin 8) R) :
    Matrix (Fin 64) (Fin 64) R :=
  Matrix.of fun i k =>
    let p := siteMatrixEntryIndex.symm i
    A k p.1 p.2

def siteBondEntryReshape {R : Type*} (H : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) R) :
    Matrix (Fin 64) (Fin 64) R :=
  Matrix.of fun i j =>
    let p := siteMatrixEntryIndex.symm i
    let q := siteMatrixEntryIndex.symm j
    H (p.1,q.1) (p.2,q.2)

def siteRationalMoments (port : SitePort) (t : ℚ) (p q : ℕ) :
    Fin 64 → Matrix (Fin 8) (Fin 8) GaussianRat :=
  siteRationalScaledEffect port (dataRationalContact q) t ((p+1).log2+1)

def siteRationalScaledTable (p q : SitePort) (t s μ : ℚ) (bits contactBits steps : ℕ)
    (H : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) GaussianRat) :
    Matrix (Fin 64) (Fin 64) GaussianRat :=
  let L := siteMomentBasisMatrix (siteRationalMoments p t bits contactBits)
  let R := siteMomentBasisMatrix (siteRationalMoments q s bits contactBits)
  finiteLeastSquaresInverse L μ steps * siteBondEntryReshape H * (finiteLeastSquaresInverse R μ steps)ᵀ

def siteRationalBondTable (p q : SitePort) (t s μ : ℚ) (bits contactBits steps : ℕ)
    (H : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) GaussianRat) : Fin 64 × Fin 64 → ℚ :=
  let U := siteRationalScaledTable p q t s μ bits contactBits steps H
  fun k => (U k.1 k.2).re * (auxSiteOccupationWeightRat t k.1)⁻¹ * (auxSiteOccupationWeightRat s k.2)⁻¹

theorem siteBondEntryReshape_mul {R : Type*} [CommRing R]
    (A B : Fin 64 → Matrix (Fin 8) (Fin 8) R) (u : Matrix (Fin 64) (Fin 64) R) :
    siteBondEntryReshape (∑ k : Fin 64, ∑ l : Fin 64, u k l • (A k ⊗ₖ B l)) =
      siteMomentBasisMatrix A*u*(siteMomentBasisMatrix B)ᵀ := by
  ext i j : 1
  simp only [siteBondEntryReshape,siteMomentBasisMatrix,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,
    Matrix.sum_apply,Matrix.smul_apply,Matrix.kronecker_apply,smul_eq_mul]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem siteBondEntryReshape_injective {R : Type*} :
    Function.Injective (siteBondEntryReshape (R := R)) := by
  intro A B h
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  have hh := congrFun (congrFun h (siteMatrixEntryIndex (i,j))) (siteMatrixEntryIndex (k,l))
  simpa only [siteBondEntryReshape,Matrix.of_apply,Equiv.symm_apply_apply] using hh

noncomputable section

theorem siteExactScaledEffect_is_port (p : SitePort) (t : ℂ) (k : Fin 64) :
    siteExactScaledEffect p contactA t k=p.scaledEffect t k := by
  cases p <;> rfl

theorem siteRationalBondScale_exact (t : ℚ) (k : Fin 64) (ht : t≠0) :
    (((auxSiteOccupationWeightRat t k)⁻¹ : ℚ) : ℝ)=SitePort.scale (t : ℂ) k := by
  rw [Rat.cast_inv,auxSiteOccupationWeightRat_exact,centralAmplitude_normSq,inv_div,SitePort.scale]

end
end QMA1D
