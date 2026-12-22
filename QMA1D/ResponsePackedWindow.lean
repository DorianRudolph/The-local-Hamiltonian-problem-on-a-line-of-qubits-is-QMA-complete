import QMA1D.ResponseWindowStencil

/-! Perform a local Gaussian-integer matrix action on every packed row at once. -/

namespace QMA1D

open Matrix

structure ResponseBiasedWords where
  re : ℕ
  im : ℕ
  reBias : ℕ
  imBias : ℕ

namespace ResponseBiasedWords

/-- The signed value of the specified row, after subtracting the bias words. -/
def row (x : ResponseBiasedWords) (width r : ℕ) : GaussianInt :=
  ⟨(responseWordLane width x.re r : ℤ) - responseWordLane width x.reBias r,
    (responseWordLane width x.im r : ℤ) - responseWordLane width x.imBias r⟩

def route (x : ResponseBiasedWords) (width run patterns power src dst : ℕ) :
    ResponseBiasedWords :=
  ⟨responseRouteWindow width run patterns power src dst x.re,
    responseRouteWindow width run patterns power src dst x.im,
    responseRouteWindow width run patterns power src dst x.reBias,
    responseRouteWindow width run patterns power src dst x.imBias⟩

theorem row_route (x : ResponseBiasedWords) (width run patterns power src dst r : ℕ)
    (hRun : 0 < run) (hSrc : src < patterns) (hDst : dst < patterns)
    (hr : r < patterns * run * 2^power) :
    (x.route width run patterns power src dst).row width r =
      if r / run % patterns = dst then x.row width (responseWindowNeighbor run patterns r src)
      else 0 := by
  simp only [row, route, responseRouteWindow_lane _ _ _ _ _ _ _ _ hRun hSrc hDst hr]
  split
  · rfl
  · simp only [Nat.cast_zero, sub_self]
    rfl

def packed (x : ResponseBiasedWords) (width n : ℕ) : GaussianInt :=
  responsePackedGaussianWord width n x.re x.im x.reBias x.imBias

end ResponseBiasedWords

/-- Radix packing viewed as a linear functional on a vector of rows. -/
def responsePackRows {n : ℕ} (width : ℕ) (f : Fin n → GaussianInt) : GaussianInt :=
  responsePackColumns (2^width) (Matrix.of (fun _ : Unit => f)) () ()

theorem responsePackRows_eq_sum {n : ℕ} (width : ℕ) (f : Fin n → GaussianInt) :
    responsePackRows width f = ∑ r, f r * responsePackPowers (2^width) n r () := rfl

theorem responsePackRows_sum {ι : Type*} [Fintype ι] {n : ℕ} (width : ℕ)
    (f : ι → Fin n → GaussianInt) :
    (∑ i, responsePackRows width (f i)) = responsePackRows width (fun r => ∑ i, f i r) := by
  simp only [responsePackRows_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem responsePackRows_mul {n : ℕ} (width : ℕ) (a : GaussianInt) (f : Fin n → GaussianInt) :
    a * responsePackRows width f = responsePackRows width (fun r => a * f r) := by
  simp only [responsePackRows_eq_sum, Finset.mul_sum, mul_assoc]

theorem ResponseBiasedWords.packed_eq (x : ResponseBiasedWords) (width n : ℕ) :
    x.packed (width + 1) n = responsePackRows width (fun r : Fin n => x.row (width + 1) r.val) :=
  responsePackedGaussianWord_eq_pack width n x.re x.im x.reBias x.imBias

def responseWindowAction {patterns : ℕ} [NeZero patterns] (run : ℕ)
    (a : Matrix (Fin patterns) (Fin patterns) GaussianInt) (f : ℕ → GaussianInt)
    (r : ℕ) : GaussianInt :=
  let dst : Fin patterns := ⟨r / run % patterns, Nat.mod_lt _ (NeZero.pos _)⟩
  ∑ src, a dst src * f (responseWindowNeighbor run patterns r src.val)

/-- The sparse stencil is a weighted sum of whole-word permutations. -/
def responsePackedWindowAction {patterns : ℕ} (width run power : ℕ)
    (x : ResponseBiasedWords) (a : Matrix (Fin patterns) (Fin patterns) GaussianInt) :
    GaussianInt :=
  ∑ dst : Fin patterns, ∑ src : Fin patterns,
    if a dst src = 0 then 0 else
      a dst src * (x.route (width + 1) run patterns power src.val dst.val).packed
        (width + 1) (patterns * run * 2^power)

theorem responsePackedWindowAction_eq {patterns : ℕ} [NeZero patterns] (width run power : ℕ)
    (hRun : 0 < run) (x : ResponseBiasedWords) (a : Matrix (Fin patterns) (Fin patterns) GaussianInt) :
    responsePackedWindowAction width run power x a =
      responsePackRows width
        (fun r : Fin (patterns * run * 2^power) => responseWindowAction run a (x.row (width + 1)) r.val) := by
  have hZero (c y : GaussianInt) : (if c = 0 then 0 else c * y) = c * y := by
    split <;> simp [*]
  simp only [responsePackedWindowAction, hZero]
  simp only [ResponseBiasedWords.packed_eq, responsePackRows_mul, responsePackRows_sum]
  congr 1
  funext r
  let d : Fin patterns := ⟨r.val / run % patterns, Nat.mod_lt _ (NeZero.pos _)⟩
  simp only [ResponseBiasedWords.row_route _ _ _ _ _ _ _ _ hRun (Fin.isLt _) (Fin.isLt _) r.isLt,
    responseWindowAction]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hTerm (t : Fin patterns) :
      a t s * (if r.val / run % patterns = t.val
        then x.row (width + 1) (responseWindowNeighbor run patterns r.val s.val) else 0) =
        if t = d then a d s * x.row (width + 1) (responseWindowNeighbor run patterns r.val s.val)
        else 0 := by
    by_cases h : t = d
    · subst t
      simp [d]
    · have h' : r.val / run % patterns ≠ t.val := fun he => h (Fin.ext he.symm)
      simp [h, h']
  simp_rw [hTerm]
  simp [d]

end QMA1D
