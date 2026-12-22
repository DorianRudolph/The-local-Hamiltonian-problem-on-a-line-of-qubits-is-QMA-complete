import QMA1D.ResponsePhysicalWindows

/-! The two-component radix word of the physical stencil action. -/

namespace QMA1D

open Matrix

def responseFullWindowStencil (f : ℕ → GaussianInt) (row : ℕ) : GaussianInt :=
  (∑ b : Fin 15, responseWindowAction (responseBondRun b) (responseCertificateBond b) f row) +
  ∑ q : Fin 16, responseWindowAction (responseFieldRun q) (responseCertificateField q) f row

theorem responseFullWindowStencil_congr {f g : ℕ → GaussianInt}
    (h : ∀ r < 65536, f r = g r) {row : ℕ} (hRow : row < 65536) :
    responseFullWindowStencil f row = responseFullWindowStencil g row := by
  unfold responseFullWindowStencil
  congr 1
  · refine Finset.sum_congr rfl fun b _ => ?_
    unfold responseWindowAction
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [h _ (responseWindowNeighbor_lt (power := b.val)
      (by unfold responseBondRun; positivity) t.isLt
      (by rw [responseBondWindow_rows]; exact hRow) |>.trans_eq (responseBondWindow_rows b))]
  · refine Finset.sum_congr rfl fun q _ => ?_
    unfold responseWindowAction
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [h _ (responseWindowNeighbor_lt (power := q.val)
      (by unfold responseFieldRun; positivity) t.isLt
      (by rw [responseFieldWindow_rows]; exact hRow) |>.trans_eq (responseFieldWindow_rows q))]

def responsePackedPhysicalStencil (width : ℕ) (x : ResponseBiasedWords) : GaussianInt :=
  (∑ b : Fin 15, responsePackedWindowAction width (responseBondRun b) b.val x
    (responseCertificateBond b)) +
  ∑ q : Fin 16, responsePackedWindowAction width (responseFieldRun q) q.val x
    (responseCertificateField q)

private theorem responsePackRows_length {m n width : ℕ} (h : m = n) (f : ℕ → GaussianInt) :
    responsePackRows width (fun r : Fin m => f r.val) =
      responsePackRows width (fun r : Fin n => f r.val) := by
  subst n
  rfl

theorem responsePackedPhysicalStencil_eq (width : ℕ) (x : ResponseBiasedWords) :
    responsePackedPhysicalStencil width x =
      responsePackRows width
        (fun r : Fin 65536 => responseFullWindowStencil (x.row (width + 1)) r.val) := by
  have hb (b : Fin 15) := responsePackedWindowAction_eq width (responseBondRun b) b.val
    (by unfold responseBondRun; positivity) x (responseCertificateBond b)
  have hf (q : Fin 16) := responsePackedWindowAction_eq width (responseFieldRun q) q.val
    (by unfold responseFieldRun; positivity) x (responseCertificateField q)
  unfold responsePackedPhysicalStencil
  simp_rw [hb, hf, responsePackRows_length (responseBondWindow_rows _),
    responsePackRows_length (responseFieldWindow_rows _), responsePackRows_sum]
  simp only [responsePackRows_eq_sum, responseFullWindowStencil, add_mul, Finset.sum_add_distrib]

/-- At retained rows the exact packed computation represents the original sparse integer action. -/
theorem responsePackedPhysicalStencil_retained (width : ℕ) (x : ResponseBiasedWords)
    (X : Fin 65472 → GaussianInt) (h : ∀ r < 65536, x.row (width + 1) r = responseLiftWitness X r)
    (i : Fin 65472) (hiRe : ∀ r : Fin 65536,
      -(2 : ℤ)^width ≤ (responseFullWindowStencil (x.row (width + 1)) r.val).re ∧
        (responseFullWindowStencil (x.row (width + 1)) r.val).re < (2 : ℤ)^width)
    (hiIm : ∀ r : Fin 65536,
      -(2 : ℤ)^width ≤ (responseFullWindowStencil (x.row (width + 1)) r.val).im ∧
        (responseFullWindowStencil (x.row (width + 1)) r.val).im < (2 : ℤ)^width) :
    let a := responsePackedPhysicalStencil width x
    let r := responseCertificateFullRow i
    ⟨responseSignedUnpack (2^width) a.re r, responseSignedUnpack (2^width) a.im r⟩ =
      responseFastStencilMultiply (Matrix.of (fun k (_ : Unit) => X k)) i () := by
  simp only [responsePackedPhysicalStencil_eq, responsePackRows, responsePackColumns_re,
    responsePackColumns_im, Matrix.of_apply]
  have hRe (r : Fin 65536) : -(↑(2 ^ width) : ℤ) ≤
      (responseFullWindowStencil (x.row (width + 1)) r.val).re ∧
        (responseFullWindowStencil (x.row (width + 1)) r.val).re < (↑(2 ^ width) : ℤ) := by
    exact_mod_cast hiRe r
  have hIm (r : Fin 65536) : -(↑(2 ^ width) : ℤ) ≤
      (responseFullWindowStencil (x.row (width + 1)) r.val).im ∧
        (responseFullWindowStencil (x.row (width + 1)) r.val).im < (↑(2 ^ width) : ℤ) := by
    exact_mod_cast hiIm r
  rw [responseSignedUnpack_pack _ _ hRe, responseSignedUnpack_pack _ _ hIm]
  change responseFullWindowStencil (x.row (width + 1)) (responseCertificateFullRow i).val = _
  rw [responseFullWindowStencil_congr h (responseCertificateFullRow i).isLt,
    responseFastStencilMultiply_eq, responseStencilMultiply_eq, responseStencilMultiply_windows]
  rfl

end QMA1D
