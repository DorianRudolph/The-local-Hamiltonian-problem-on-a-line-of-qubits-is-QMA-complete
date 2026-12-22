import QMA1D.ResponseStencilMultiply
import QMA1D.ResponseBitUpdate

/-! The integer stencil skips zero coefficients and replaces bits arithmetically. -/

namespace QMA1D

open Matrix

private def responseFastFieldNeighbor (i : Fin 65472) (q : Fin 16) (t : Fin 2) :
    Option (Fin 65472) :=
  responseCertificateReducedRow (responseReplaceBit (responseCertificateFullRow i) q t)

private def responseFastBondNeighbor (i : Fin 65472) (q : Fin 15) (t : Fin 2 × Fin 2) :
    Option (Fin 65472) :=
  responseCertificateReducedRow (responseReplaceBit (n := 16)
    (responseReplaceBit (n := 16) (responseCertificateFullRow i) (bondLeft q) t.1) (bondRight q) t.2)

private theorem responseFastFieldNeighbor_eq (i : Fin 65472) (q : Fin 16) (t : Fin 2) :
    responseFastFieldNeighbor i q t = responseFieldNeighbor i q t := by
  rw [responseFastFieldNeighbor, responseReplaceBit_correct]
  rfl

private theorem responseFastBondNeighbor_eq (i : Fin 65472) (q : Fin 15) (t : Fin 2 × Fin 2) :
    responseFastBondNeighbor i q t = responseBondNeighbor i q t := by
  simp only [responseFastBondNeighbor, responseReplaceBit_correct, Equiv.symm_apply_apply]
  rfl

private def responseWeightedNeighbor {α : Type*} (a : GaussianInt)
    (column : Unit → Option α) (f : α → GaussianInt) : GaussianInt :=
  if a = 0 then 0 else a * responseNeighborValue f (column ())

private theorem responseWeightedNeighbor_eq {α : Type*} (a : GaussianInt)
    (column : Unit → Option α) (f : α → GaussianInt) :
    responseWeightedNeighbor a column f = a * responseNeighborValue f (column ()) := by
  by_cases h : a = 0 <;> simp [responseWeightedNeighbor, h]

/-- An executable sparse product using bit replacement and skipping zero local entries. -/
def responseFastStencilMultiply {n : Type*} (X : Matrix (Fin 65472) n GaussianInt) :
    Matrix (Fin 65472) n GaussianInt :=
  fun i j =>
    (∑ b : Fin 15, ∑ t : Fin 2 × Fin 2,
      responseWeightedNeighbor
        (responseCertificateBondPair b (responseRowBits i (bondLeft b), responseRowBits i (bondRight b)) t)
        (fun _ => responseFastBondNeighbor i b t) (fun k => X k j)) +
    ∑ q : Fin 16, ∑ t : Fin 2,
      responseWeightedNeighbor (responseCertificateField q (responseRowBits i q) t)
        (fun _ => responseFastFieldNeighbor i q t) (fun k => X k j)

theorem responseFastStencilMultiply_eq {n : Type*} (X : Matrix (Fin 65472) n GaussianInt) :
    responseFastStencilMultiply X = responseIntegerStencil * X := by
  rw [responseStencilMultiply_eq]
  apply Matrix.ext
  intro i j
  simp only [responseFastStencilMultiply, responseStencilMultiply, responseWeightedNeighbor_eq,
    responseFastBondNeighbor_eq, responseFastFieldNeighbor_eq]

end QMA1D
