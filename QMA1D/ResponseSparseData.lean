import QMA1D.Basic
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-! Exact coefficients of the response input. The local certificate entries are
grouped by support, divided by their common denominator, and listed from left to right. -/

namespace QMA1D

open Matrix

def responsePauliIndex : PauliAxis → Fin 3
  | .X => 0
  | .Y => 1
  | .Z => 2

/-- Unrotated one-site coefficients, in X, Y, Z order. -/
def responseRawFieldCoeff : Fin 16 → Fin 3 → ℤ :=
  ![![1, 1, 1],
    ![0, 0, 0],
    ![-1, -1, 0],
    ![0, 0, -1],
    ![1, 0, -1],
    ![-1, 0, 1],
    ![-1, 1, 0],
    ![1, -1, 0],
    ![0, -1, 1],
    ![0, 1, -1],
    ![1, 0, -1],
    ![-1, 0, 1],
    ![-1, 0, 0],
    ![0, 1, 1],
    ![0, 0, 0],
    ![-1, -1, -1]]

/-- Unrotated nearest-neighbor coefficients, in X, Y, Z order. -/
def responseRawBondCoeff : Fin 15 → Fin 3 → ℤ :=
  ![![1, 1, -1],
    ![1, 1, -1],
    ![0, 0, -1],
    ![-1, -1, -1],
    ![-1, 0, -1],
    ![-1, -1, -1],
    ![-1, -1, 0],
    ![-1, -1, -1],
    ![0, -1, -1],
    ![-1, -1, -1],
    ![-1, 0, -1],
    ![-1, -1, -1],
    ![1, 0, 0],
    ![1, 1, -1],
    ![1, 1, -1]]

/-- The sums of the certificate one-site blocks, with the scalar omitted. -/
def responseCertificateField : Fin 16 → Matrix (Fin 2) (Fin 2) GaussianInt :=
  ![!![1, ⟨1, -1⟩; ⟨1, 1⟩, -1],
    !![0, 0; 0, 0],
    !![0, ⟨-1, 1⟩; ⟨-1, -1⟩, 0],
    !![-1, 0; 0, 1],
    !![-1, 1; 1, 1],
    !![-1, 1; 1, 1],
    !![-1, ⟨0, 1⟩; ⟨0, -1⟩, 1],
    !![-1, ⟨0, -1⟩; ⟨0, 1⟩, 1],
    !![-1, 1; 1, 1],
    !![-1, ⟨0, -1⟩; ⟨0, 1⟩, 1],
    !![-1, 1; 1, 1],
    !![-1, 1; 1, 1],
    !![-1, 0; 0, 1],
    !![1, ⟨0, -1⟩; ⟨0, 1⟩, -1],
    !![0, 0; 0, 0],
    !![-1, ⟨-1, 1⟩; ⟨-1, -1⟩, 1]]

/-- The sums of the certificate bond blocks, with the left bit most significant. -/
def responseCertificateBond : Fin 15 → Matrix (Fin 4) (Fin 4) GaussianInt :=
  ![!![-1, 0, 0, 0; 0, 1, 2, 0; 0, 2, 1, 0; 0, 0, 0, -1],
    !![-1, 0, 0, 0; 0, 1, 2, 0; 0, 2, 1, 0; 0, 0, 0, -1],
    !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, -1],
    !![-1, 0, 0, 0; 0, 1, -2, 0; 0, -2, 1, 0; 0, 0, 0, -1],
    !![0, -1, -1, 0; -1, 0, 0, 1; -1, 0, 0, 1; 0, 1, 1, 0],
    !![-1, 0, 0, 0; 0, 1, -2, 0; 0, -2, 1, 0; 0, 0, 0, -1],
    !![0, ⟨0, 1⟩, ⟨0, -1⟩, 0; ⟨0, -1⟩, 0, 0, ⟨0, 1⟩; ⟨0, 1⟩, 0, 0, ⟨0, -1⟩; 0, ⟨0, -1⟩, ⟨0, 1⟩, 0],
    !![-1, 0, 0, 0; 0, 1, -2, 0; 0, -2, 1, 0; 0, 0, 0, -1],
    !![0, ⟨0, 1⟩, -1, 0; ⟨0, -1⟩, 0, 0, 1; -1, 0, 0, ⟨0, -1⟩; 0, 1, ⟨0, 1⟩, 0],
    !![-1, 0, 0, 0; 0, 1, -2, 0; 0, -2, 1, 0; 0, 0, 0, -1],
    !![0, -1, -1, 0; -1, 0, 0, 1; -1, 0, 0, 1; 0, 1, 1, 0],
    !![-1, 0, 0, 0; 0, 1, -2, 0; 0, -2, 1, 0; 0, 0, 0, -1],
    !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, -1, 0],
    !![-1, 0, 0, 0; 0, 1, 2, 0; 0, 2, 1, 0; 0, 0, 0, -1],
    !![-1, 0, 0, 0; 0, 1, 2, 0; 0, 2, 1, 0; 0, 0, 0, -1]]

/-- The exact scalar shift numerator at denominator (2^256). -/
def responseCertificateShiftNum : ℤ := 2703110834588230437200864960375969894635821091108420100472418778247853669490518

end QMA1D
