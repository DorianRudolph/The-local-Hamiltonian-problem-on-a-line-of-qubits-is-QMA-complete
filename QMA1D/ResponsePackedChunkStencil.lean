import QMA1D.ResponseChunkSlices
import QMA1D.ResponsePackedPhysicalStencil

/-! Compute the physical stencil on one short chunk of output rows. -/

namespace QMA1D

open Matrix

def responseBiasedChunkRow (width power : ℕ) (readChunk : ℕ → ResponseBiasedWords) (r : ℕ) :
    GaussianInt :=
  (readChunk (r / 2^power)).row width (r % 2^power)

private def responseRouteBiasedChunk (width power run patterns src dst base : ℕ)
    (readChunk : ℕ → ResponseBiasedWords) : ResponseBiasedWords :=
  ⟨responseChunkWindowWord width power run patterns src dst base (fun c => (readChunk c).re),
    responseChunkWindowWord width power run patterns src dst base (fun c => (readChunk c).im),
    responseChunkWindowWord width power run patterns src dst base (fun c => (readChunk c).reBias),
    responseChunkWindowWord width power run patterns src dst base (fun c => (readChunk c).imBias)⟩

private theorem responseRouteBiasedChunk_lane (width power run patterns src dst base : ℕ)
    (readChunk : ℕ → ResponseBiasedWords) (k : ℕ) (hk : k < 2^power) :
    (responseRouteBiasedChunk width power run patterns src dst base readChunk).row width k =
      if (base + k) / run % patterns = dst then
        responseBiasedChunkRow width power readChunk (responseWindowNeighbor run patterns (base + k) src)
      else 0 := by
  simp only [responseRouteBiasedChunk, ResponseBiasedWords.row,
    responseChunkWindowWord_lane _ _ _ _ _ _ _ _ _ hk]
  split
  · rfl
  · simp only [Nat.cast_zero, sub_self]
    rfl

/-- Each local operation only reads short slices from the input word chunks. -/
def responsePackedChunkWindow {patterns : ℕ} (width power run base : ℕ)
    (readChunk : ℕ → ResponseBiasedWords) (a : Matrix (Fin patterns) (Fin patterns) GaussianInt) :
    GaussianInt :=
  ∑ dst : Fin patterns, ∑ src : Fin patterns,
    if a dst src = 0 then 0 else
      a dst src * (responseRouteBiasedChunk (width + 1) power run patterns src.val dst.val base
        readChunk).packed (width + 1) (2^power)

theorem responsePackedChunkWindow_eq {patterns : ℕ} [NeZero patterns] (width power run base : ℕ)
    (readChunk : ℕ → ResponseBiasedWords) (a : Matrix (Fin patterns) (Fin patterns) GaussianInt) :
    responsePackedChunkWindow width power run base readChunk a =
      responsePackRows width (fun r : Fin (2^power) =>
        responseWindowAction run a (responseBiasedChunkRow (width + 1) power readChunk) (base + r.val)) := by
  have hZero (c y : GaussianInt) : (if c = 0 then 0 else c * y) = c * y := by
    split <;> simp [*]
  simp only [responsePackedChunkWindow, hZero]
  simp only [ResponseBiasedWords.packed_eq, responsePackRows_mul, responsePackRows_sum]
  congr 1
  funext r
  let d : Fin patterns := ⟨(base + r.val) / run % patterns, Nat.mod_lt _ (NeZero.pos _)⟩
  simp only [responseRouteBiasedChunk_lane _ _ _ _ _ _ _ _ _ r.isLt, responseWindowAction]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hTerm (t : Fin patterns) :
      a t s * (if (base + r.val) / run % patterns = t.val
        then responseBiasedChunkRow (width + 1) power readChunk
          (responseWindowNeighbor run patterns (base + r.val) s.val) else 0) =
        if t = d then a d s * responseBiasedChunkRow (width + 1) power readChunk
          (responseWindowNeighbor run patterns (base + r.val) s.val) else 0 := by
    by_cases h : t = d
    · subst t
      simp [d]
    · have h' : (base + r.val) / run % patterns ≠ t.val := fun he => h (Fin.ext he.symm)
      simp [h, h']
  simp_rw [hTerm]
  simp [d]

/-- Apply the exact field and bond stencil to `2^power` rows beginning at `base`. -/
def responsePackedChunkPhysicalStencil (width power base : ℕ)
    (readChunk : ℕ → ResponseBiasedWords) : GaussianInt :=
  (∑ b : Fin 15, responsePackedChunkWindow width power (responseBondRun b) base readChunk
    (responseCertificateBond b)) +
  ∑ q : Fin 16, responsePackedChunkWindow width power (responseFieldRun q) base readChunk
    (responseCertificateField q)

theorem responsePackedChunkPhysicalStencil_eq (width power base : ℕ)
    (readChunk : ℕ → ResponseBiasedWords) :
    responsePackedChunkPhysicalStencil width power base readChunk =
      responsePackRows width (fun r : Fin (2^power) =>
        responseFullWindowStencil (responseBiasedChunkRow (width + 1) power readChunk) (base + r.val)) := by
  unfold responsePackedChunkPhysicalStencil
  simp_rw [responsePackedChunkWindow_eq, responsePackRows_sum]
  simp only [responseFullWindowStencil, responsePackRows_eq_sum, add_mul, Finset.sum_add_distrib]

end QMA1D
