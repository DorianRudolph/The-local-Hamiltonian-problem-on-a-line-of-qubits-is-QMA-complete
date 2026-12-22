import QMA1D.ResponsePackedArithmetic

/-! A multiplication of two radix words gives all coefficients of their outer product. -/

namespace QMA1D

open Matrix

/-- Pack the coefficients of a Gaussian-integer array, in row-major order. -/
def responsePackMatrix {m n : ℕ} (r : ℕ) (A : Matrix (Fin m) (Fin n) GaussianInt) :
    GaussianInt :=
  ∑ k : Fin (m * n),
    A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 * ↑((2 * r)^k.val)

theorem responsePackMatrix_add {m n : ℕ} (r : ℕ) (A B : Matrix (Fin m) (Fin n) GaussianInt) :
    responsePackMatrix r (A + B) = responsePackMatrix r A + responsePackMatrix r B := by
  simp only [responsePackMatrix, Matrix.add_apply, add_mul, Finset.sum_add_distrib]

theorem responsePackMatrix_sub {m n : ℕ} (r : ℕ) (A B : Matrix (Fin m) (Fin n) GaussianInt) :
    responsePackMatrix r (A - B) = responsePackMatrix r A - responsePackMatrix r B := by
  simp only [responsePackMatrix, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem responsePackMatrix_smul {m n : ℕ} (r : ℕ) (c : GaussianInt)
    (A : Matrix (Fin m) (Fin n) GaussianInt) :
    responsePackMatrix r (c • A) = c * responsePackMatrix r A := by
  simp only [responsePackMatrix, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- The factor on the left spaces its digits by the number of columns. -/
def responsePackedOuter {m n : ℕ} (r : ℕ) (u : Fin m → GaussianInt) (v : Fin n → GaussianInt) :
    GaussianInt :=
  (∑ i, u i * ↑((2 * r)^(n * i.val))) * ∑ j, v j * ↑((2 * r)^j.val)

theorem responsePackMatrix_outer {m n : ℕ} (r : ℕ)
    (u : Fin m → GaussianInt) (v : Fin n → GaussianInt) :
    responsePackMatrix r (fun i j => u i * v j) = responsePackedOuter r u v := by
  classical
  unfold responsePackMatrix responsePackedOuter
  rw [Fintype.sum_equiv finProdFinEquiv.symm _ (fun x =>
    u x.1 * v x.2 * (↑((2 * r) ^ (finProdFinEquiv x).val) : GaussianInt)) (by
      intro k
      rw [Equiv.apply_symm_apply])]
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [finProdFinEquiv_apply_val, pow_add, Nat.cast_mul]
  ring

/-- Recover any matrix entry when the signed components are in the chosen radix range. -/
theorem responsePackMatrix_digit {m n : ℕ} (r : ℕ)
    (A : Matrix (Fin m) (Fin n) GaussianInt)
    (hr : ∀ i j, -(r : ℤ) ≤ (A i j).re ∧ (A i j).re < (r : ℤ))
    (hi : ∀ i j, -(r : ℤ) ≤ (A i j).im ∧ (A i j).im < (r : ℤ))
    (i : Fin m) (j : Fin n) :
    ⟨responseSignedUnpack r (responsePackMatrix r A).re (finProdFinEquiv (i, j)),
      responseSignedUnpack r (responsePackMatrix r A).im (finProdFinEquiv (i, j))⟩ = A i j := by
  let row : Matrix Unit (Fin (m * n)) GaussianInt :=
    Matrix.of fun _ k => A (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  have he : responsePackMatrix r A = responsePackColumns r row () () := rfl
  rw [he, responsePackColumns_re, responsePackColumns_im,
    responseSignedUnpack_pack r (fun k => (row () k).re)
      (fun k => hr (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2),
    responseSignedUnpack_pack r (fun k => (row () k).im)
      (fun k => hi (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2)]
  change (⟨(A (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
    (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2).re,
    (A (finProdFinEquiv.symm (finProdFinEquiv (i, j))).1
      (finProdFinEquiv.symm (finProdFinEquiv (i, j))).2).im⟩ : GaussianInt) = A i j
  rw [Equiv.symm_apply_apply]

end QMA1D
