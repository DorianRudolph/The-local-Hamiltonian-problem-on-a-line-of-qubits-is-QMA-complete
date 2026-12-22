import QMA1D.ResponseFastStencil

/-! Exact signed-digit packing for checking all the columns of a sparse action together. -/

namespace QMA1D

open Matrix

/-- Pack signed digits in radix (2 r), with column zero at the least significant digit. -/
def responseSignedPack (r : ℕ) {n : ℕ} (x : Fin n → ℤ) : ℤ :=
  ∑ j, x j * (2 * (r : ℤ)) ^ j.val

/-- Turn each signed digit into a nonnegative digit by adding r. -/
def responsePackingBias (r n : ℕ) : ℤ :=
  ∑ j : Fin n, (r : ℤ) * (2 * (r : ℤ)) ^ j.val

/-- Extract a signed digit after applying the packing bias. -/
def responseSignedUnpack (r : ℕ) {n : ℕ} (z : ℤ) (j : Fin n) : ℤ :=
  ((z + responsePackingBias r n) / (2 * (r : ℤ)) ^ j.val) % (2 * (r : ℤ)) - (r : ℤ)

theorem responseSignedUnpack_pack (r : ℕ) {n : ℕ} (x : Fin n → ℤ)
    (hx : ∀ j, -(r : ℤ) ≤ x j ∧ x j < (r : ℤ)) (j : Fin n) :
    responseSignedUnpack r (responseSignedPack r x) j = x j := by
  let d : Fin n → Fin (2 * r) := fun k => ⟨(x k + (r : ℤ)).toNat, by
    have hh := hx k
    omega⟩
  let p := finFunctionFinEquiv d
  have hp : (p.val : ℤ) = responseSignedPack r x + responsePackingBias r n := by
    dsimp only [p]
    rw [finFunctionFinEquiv_apply, responseSignedPack, responsePackingBias,
      ← Finset.sum_add_distrib]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpos : 0 ≤ x k + (r : ℤ) := by have := (hx k).1; omega
    change (((x k + (r : ℤ)).toNat * (2 * r) ^ k.val : ℕ) : ℤ) = _
    push_cast
    rw [Int.toNat_of_nonneg hpos]
    ring
  have hd : (p.val / (2 * r)^j.val % (2 * r) : ℕ) = (d j).val := by
    change ((finFunctionFinEquiv.symm p j : Fin (2 * r)) : ℕ) = (d j).val
    rw [show finFunctionFinEquiv.symm p = d from finFunctionFinEquiv.symm_apply_apply d]
  have hd' : ((p.val : ℤ) / (2 * (r : ℤ)) ^ j.val) % (2 * (r : ℤ)) =
      x j + (r : ℤ) := by
    have h := congrArg (fun a : ℕ => (a : ℤ)) hd
    change (((p.val / (2 * r)^j.val) % (2 * r) : ℕ) : ℤ) =
      ((x j + (r : ℤ)).toNat : ℤ) at h
    have hpos : 0 ≤ x j + (r : ℤ) := by have := (hx j).1; omega
    simpa only [Int.natCast_mod, Int.natCast_div, Int.natCast_pow, Int.natCast_mul,
      Int.cast_ofNat_Int, Int.toNat_of_nonneg hpos] using h
  rw [responseSignedUnpack, ← hp, hd']
  omega

/-- A column of radix powers packs all columns by a matrix multiplication. -/
def responsePackPowers (r n : ℕ) : Matrix (Fin n) Unit GaussianInt :=
  fun j _ => (((2 * r : ℕ)^j.val : ℕ) : GaussianInt)

/-- Pack every row of a Gaussian-integer matrix using the same signed radix. -/
def responsePackColumns {m : Type*} {n : ℕ} (r : ℕ) (X : Matrix m (Fin n) GaussianInt) :
    Matrix m Unit GaussianInt :=
  X * responsePackPowers r n

theorem responseFastStencilMultiply_pack (r : ℕ) {n : ℕ}
    (X : Matrix (Fin 65472) (Fin n) GaussianInt) :
    responseFastStencilMultiply (responsePackColumns r X) =
      responsePackColumns r (responseFastStencilMultiply X) := by
  simp only [responseFastStencilMultiply_eq, responsePackColumns, Matrix.mul_assoc]

private def responseGaussianReAdd : GaussianInt →+ ℤ where
  toFun := Zsqrtd.re
  map_zero' := Zsqrtd.re_zero
  map_add' := Zsqrtd.re_add

private def responseGaussianImAdd : GaussianInt →+ ℤ where
  toFun := Zsqrtd.im
  map_zero' := Zsqrtd.im_zero
  map_add' := Zsqrtd.im_add

theorem responsePackColumns_re {m : Type*} {n : ℕ} (r : ℕ)
    (X : Matrix m (Fin n) GaussianInt) (i : m) :
    (responsePackColumns r X i ()).re = responseSignedPack r (fun j => (X i j).re) := by
  change responseGaussianReAdd (∑ j, X i j * responsePackPowers r n j ()) = _
  rw [map_sum]
  simp only [responseGaussianReAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, responsePackPowers,
    responseSignedPack, Zsqrtd.re_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, mul_zero,
    add_zero, Int.natCast_pow, Int.natCast_mul, Int.cast_ofNat_Int]

theorem responsePackColumns_im {m : Type*} {n : ℕ} (r : ℕ)
    (X : Matrix m (Fin n) GaussianInt) (i : m) :
    (responsePackColumns r X i ()).im = responseSignedPack r (fun j => (X i j).im) := by
  change responseGaussianImAdd (∑ j, X i j * responsePackPowers r n j ()) = _
  rw [map_sum]
  simp only [responseGaussianImAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk, responsePackPowers,
    responseSignedPack, Zsqrtd.im_mul, Zsqrtd.re_natCast, Zsqrtd.im_natCast, mul_zero,
    zero_add, Int.natCast_pow, Int.natCast_mul, Int.cast_ofNat_Int]

/-- Recover any entry from one packed sparse product when both integer components fit its radix. -/
theorem responseFastStencilMultiply_unpack (r : ℕ) {n : ℕ}
    (X : Matrix (Fin 65472) (Fin n) GaussianInt) (i : Fin 65472) (j : Fin n)
    (hr : ∀ k, -(r : ℤ) ≤ (responseFastStencilMultiply X i k).re ∧
        (responseFastStencilMultiply X i k).re < (r : ℤ))
    (hi : ∀ k, -(r : ℤ) ≤ (responseFastStencilMultiply X i k).im ∧
        (responseFastStencilMultiply X i k).im < (r : ℤ)) :
    ⟨responseSignedUnpack r (responseFastStencilMultiply (responsePackColumns r X) i ()).re j,
      responseSignedUnpack r (responseFastStencilMultiply (responsePackColumns r X) i ()).im j⟩ =
      responseFastStencilMultiply X i j := by
  rw [responseFastStencilMultiply_pack, responsePackColumns_re, responsePackColumns_im,
    responseSignedUnpack_pack _ _ hr, responseSignedUnpack_pack _ _ hi]

end QMA1D
