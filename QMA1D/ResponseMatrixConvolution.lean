import QMA1D.ResponsePackedOuter

/-! A packed block product exposes every entry of a matrix product at a fixed stride. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 600000

def responseConvolutionCoeff {α : Type*} [AddCommMonoid α] [Mul α] {n : ℕ}
    (x y : Fin n → α) (k : Fin (n + n)) : α :=
  ∑ r, ∑ s, if r.val + s.val = k.val then x r * y s else 0

/-- Evaluate the convolution at any ring element. -/
theorem responseConvolution_eval {α : Type*} [CommRing α] {n : ℕ}
    (base : α) (x y : Fin n → α) :
    (∑ k, responseConvolutionCoeff x y k * base^k.val) =
      (∑ r, x r * base^r.val) * (∑ s, y s * base^s.val) := by
  unfold responseConvolutionCoeff
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  let k₀ : Fin (n + n) := ⟨r.val + s.val, by have := r.isLt; have := s.isLt; omega⟩
  have h (k : Fin (n + n)) : r.val + s.val = k.val ↔ k = k₀ := by
    change k₀.val = k.val ↔ k = k₀
    rw [← Fin.val_inj]
    exact eq_comm
  simp_rw [h, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
  change x r * y s * base^(r.val + s.val) = _
  rw [pow_add]
  ring

/-- The central coefficient with the second vector reversed is the inner product without
conjugation. -/
theorem responseConvolution_center {α : Type*} [AddCommMonoid α] [Mul α] {n : ℕ}
    (hn : 0 < n) (x y : Fin n → α) :
    responseConvolutionCoeff x (fun r => y r.rev) ⟨n - 1, by omega⟩ = ∑ r, x r * y r := by
  unfold responseConvolutionCoeff
  refine Finset.sum_congr rfl fun r _ => ?_
  have h (s : Fin n) : r.val + s.val = n - 1 ↔ s = r.rev := by
    rw [← Fin.val_inj]
    change _ ↔ s.val = n - (r.val + 1)
    have := r.isLt
    omega
  change (∑ s : Fin n, if r.val + s.val = n - 1 then x r * y s.rev else 0) = _
  simp_rw [h]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _), Fin.rev_rev]

/-- Store the convolution for entry `(i,j)` in its own run of `2n` consecutive digits. -/
def responseMatrixConvolution {m n p : ℕ}
    (X : Matrix (Fin m) (Fin n) GaussianInt) (Y : Matrix (Fin n) (Fin p) GaussianInt)
    (t : Fin ((m * p) * (n + n))) : GaussianInt :=
  let loc := (finProdFinEquiv : Fin (m * p) × Fin (n + n) ≃ _).symm t
  let ij := (finProdFinEquiv : Fin m × Fin p ≃ _).symm loc.1
  responseConvolutionCoeff (X ij.1) (fun r => Y r.rev ij.2) loc.2

/-- The center of a run is the requested matrix entry. -/
theorem responseMatrixConvolution_center {m n p : ℕ} (hn : 0 < n)
    (X : Matrix (Fin m) (Fin n) GaussianInt) (Y : Matrix (Fin n) (Fin p) GaussianInt)
    (i : Fin m) (j : Fin p) :
    responseMatrixConvolution X Y (finProdFinEquiv (finProdFinEquiv (i, j), ⟨n - 1, by omega⟩)) =
      (X * Y) i j := by
  unfold responseMatrixConvolution
  simp only [Equiv.symm_apply_apply]
  exact responseConvolution_center (α := GaussianInt) hn (X i) (fun t : Fin n => Y t j)

/-- Pack rows of the two factors, with spacings chosen so their product contains
all the output dot products. -/
def responseMatrixConvolutionProduct {m n p : ℕ} (r sep : ℕ)
    (X : Matrix (Fin m) (Fin n) GaussianInt) (Y : Matrix (Fin n) (Fin p) GaussianInt) : GaussianInt :=
  responsePackedOuter sep
    (fun i => ∑ s : Fin n, X i s * (↑((2 * r)^s.val) : GaussianInt))
    (fun j => ∑ s : Fin n, Y s.rev j * (↑((2 * r)^s.val) : GaussianInt))

/-- The two factor words multiply to the row-major word of the spaced convolutions. -/
theorem responseMatrixConvolutionProduct_eq {m n p : ℕ} (r sep : ℕ) (hSep : 2 * sep = (2 * r)^(n + n))
    (X : Matrix (Fin m) (Fin n) GaussianInt) (Y : Matrix (Fin n) (Fin p) GaussianInt) :
    responseMatrixConvolutionProduct r sep X Y =
      ∑ t, responseMatrixConvolution X Y t * (↑((2 * r)^t.val) : GaussianInt) := by
  unfold responseMatrixConvolutionProduct
  rw [← responsePackMatrix_outer]
  unfold responsePackMatrix
  have hConv (i : Fin m) (j : Fin p) :
      (∑ s : Fin n, X i s * (↑((2 * r)^s.val) : GaussianInt)) *
          (∑ s : Fin n, Y s.rev j * (↑((2 * r)^s.val) : GaussianInt)) =
        ∑ t : Fin (n + n), responseConvolutionCoeff (X i) (fun s => Y s.rev j) t *
          (↑((2 * r)^t.val) : GaussianInt) := by
    symm
    simpa only [Nat.cast_pow] using responseConvolution_eval (↑(2 * r : ℕ) : GaussianInt) (X i)
      (fun s => Y s.rev j)
  let e : Fin (m * p) × Fin (n + n) ≃ Fin ((m * p) * (n + n)) := finProdFinEquiv
  rw [← Equiv.sum_comp e (fun t => responseMatrixConvolution X Y t * (↑((2 * r)^t.val) : GaussianInt)),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  let ij := (finProdFinEquiv : Fin m × Fin p ≃ Fin (m * p)).symm k
  change ((∑ s : Fin n, X ij.1 s * (↑((2 * r)^s.val) : GaussianInt)) *
    (∑ s : Fin n, Y s.rev ij.2 * (↑((2 * r)^s.val) : GaussianInt))) * ↑((2 * sep)^k.val) =
      ∑ t : Fin (n + n), responseMatrixConvolution X Y (e (k, t)) *
        (↑((2 * r)^(e (k, t)).val) : GaussianInt)
  rw [hConv ij.1 ij.2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  let c : GaussianInt := responseConvolutionCoeff (X ij.1) (fun s : Fin n => Y s.rev ij.2) t
  have hc : responseMatrixConvolution X Y (e (k, t)) = c := by
    simp only [responseMatrixConvolution, e, Equiv.symm_apply_apply, c, ij]
  have hw : (2 * r)^t.val * (2 * sep)^k.val = (2 * r)^(e (k, t)).val := by
    change (2 * r)^t.val * (2 * sep)^k.val = (2 * r)^(t.val + (n+n)*k.val)
    rw [hSep, ← pow_mul, pow_add]
  rw [hc]
  change c * (↑((2 * r)^t.val) : GaussianInt) * ↑((2 * sep)^k.val) =
    c * (↑((2 * r)^(e (k, t)).val) : GaussianInt)
  rw [mul_assoc, ← Nat.cast_mul, hw]

end QMA1D
