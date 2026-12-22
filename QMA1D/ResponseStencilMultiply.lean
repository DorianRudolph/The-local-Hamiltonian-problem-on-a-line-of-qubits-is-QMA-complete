import QMA1D.ResponseStencil

/-! A sparse computation of the action of the local response stencil. -/

namespace QMA1D

open Matrix

def responseNeighborValue {α : Type*} (f : α → GaussianInt) (column : Option α) : GaussianInt :=
  match column with
  | none => 0
  | some j => f j

/-- Apply the integer stencil by examining only the candidate columns at each support. -/
def responseStencilMultiply {n : Type*} (X : Matrix (Fin 65472) n GaussianInt) :
    Matrix (Fin 65472) n GaussianInt :=
  fun i j =>
    (∑ b : Fin 15, ∑ t : Fin 2 × Fin 2,
      responseCertificateBondPair b (responseRowBits i (bondLeft b), responseRowBits i (bondRight b)) t *
        responseNeighborValue (fun k => X k j) (responseBondNeighbor i b t)) +
    ∑ q : Fin 16, ∑ t : Fin 2, responseCertificateField q (responseRowBits i q) t *
      responseNeighborValue (fun k => X k j) (responseFieldNeighbor i q t)

private theorem response_sum_local_columns {m s t : Type*} [Fintype m] [DecidableEq m]
    [Fintype s] [Fintype t]
    (C : s → t → Option m) (A : s → t → GaussianInt) (x : m → GaussianInt) :
    (∑ k, (∑ q, ∑ b, if C q b = some k then A q b else 0) * x k) =
    ∑ q, ∑ b, A q b * responseNeighborValue x (C q b) := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  cases h : C q b with
  | none => simp [h, responseNeighborValue]
  | some j =>
    simp only [h, Option.some.injEq, responseNeighborValue, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

theorem responseStencilMultiply_eq {n : Type*} (X : Matrix (Fin 65472) n GaussianInt) :
    responseIntegerStencil * X = responseStencilMultiply X := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, responseIntegerStencil, responseStencilMultiply, add_mul, Finset.sum_add_distrib]
  rw [response_sum_local_columns, response_sum_local_columns]

end QMA1D
