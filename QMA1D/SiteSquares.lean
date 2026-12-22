import QMA1D.SiteCode

/-! The physical bare squares retain the terminal rows excluded from the site code. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

variable {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The terminal row of the occupation shift is zero, so the terminal boundary
row is the data contact applied to the highest occupation. -/
def siteTerminalRows (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    Matrix κ (Fin (m + 1) × κ) ℂ :=
  (siteBoundary f t A).submatrix (fun i => (Fin.last m, i)) id

omit [Fintype κ] in
theorem siteTerminalRows_apply (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (i j : κ) (s : Fin (m + 1)) :
    siteTerminalRows f t A i (s, j) = if s = Fin.last m then t * A i j else 0 := by
  change (if s.val = m + 1 then f m else 0) * (1 : Matrix κ κ ℂ) i j +
    t * ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) (Fin.last m) s * A i j) = _
  have h : s.val ≠ m + 1 := Nat.ne_of_lt s.isLt
  by_cases hs : s = Fin.last m
  · simp [Matrix.one_apply, hs]
  · simp [Matrix.one_apply, h, hs, Ne.symm hs]

theorem siteTerminalRows_mulVec (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (ψ : Fin (m + 1) × κ → ℂ) :
    (siteTerminalRows f t A).mulVec ψ = t • A.mulVec (fun i => ψ (Fin.last m, i)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, siteTerminalRows_apply, Pi.smul_apply,
    smul_eq_mul]
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp only [ite_true, mul_assoc, Finset.mul_sum]
  · intro s _ hs
    simp [hs]
  · simp

/-- Bare square on one data contact, including every occupation row. -/
def siteSquareOne (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    Matrix (Fin (m + 1) × κ) (Fin (m + 1) × κ) ℂ :=
  (siteBoundary f t A)ᴴ * siteBoundary f t A

/-- The terminal contribution is itself a square. -/
def siteTerminalOne (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    Matrix (Fin (m + 1) × κ) (Fin (m + 1) × κ) ℂ :=
  (siteTerminalRows f t A)ᴴ * siteTerminalRows f t A

theorem siteSquareOne_split (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    siteSquareOne (m := m) f t A = siteComparisonOne f t A + siteTerminalOne f t A := by
  ext i j
  simp only [siteSquareOne, siteComparisonOne, siteTerminalOne, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Fin.sum_univ_castSucc (fun r : Fin (m + 1) => ∑ k : κ,
    star (siteBoundary f t A (r, k) i) * siteBoundary f t A (r, k) j)]
  rfl

theorem siteTerminalOne_eq (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    siteTerminalOne (m := m) f t A =
      Matrix.diagonal (fun r : Fin (m + 1) => if r = Fin.last m then 1 else 0) ⊗ₖ
        ((Complex.normSq t : ℂ) • (Aᴴ * A)) := by
  ext ⟨r, i⟩ ⟨s, j⟩
  simp only [siteTerminalOne, Matrix.mul_apply, Matrix.conjTranspose_apply, siteTerminalRows_apply,
    Matrix.kronecker_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul]
  by_cases hr : r = Fin.last m
  · subst r
    by_cases hs : s = Fin.last m
    · subst s
      simp only [ite_true, one_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Complex.normSq_eq_conj_mul_self, Complex.star_def, map_mul]
      ring
    · simp [hs, Ne.symm hs]
  · simp [hr]

/-- Sum of a one-port term acting once on each of the two occupation coordinates. -/
def siteTwoPortSum (B : Matrix (Fin (m + 1) × κ) (Fin (m + 1) × κ) ℂ) :
    Matrix (Fin (m + 1) × (Fin (m + 1) × κ)) (Fin (m + 1) × (Fin (m + 1) × κ)) ℂ :=
  let R := (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ⊗ₖ B
  R.submatrix siteSwap siteSwap + R

private theorem siteTwoPortSum_add
    (B C : Matrix (Fin (m + 1) × κ) (Fin (m + 1) × κ) ℂ) :
    siteTwoPortSum (B + C) = siteTwoPortSum B + siteTwoPortSum C := by
  simp only [siteTwoPortSum, Matrix.kronecker_add, Matrix.submatrix_add, Pi.add_apply]
  abel

theorem siteComparisonTwo_eq_port_sum (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    siteComparisonTwo (m := m) f t A = siteTwoPortSum (siteComparisonOne f t A) := by
  rw [siteComparisonTwo_eq_sum]
  unfold siteRowsTwoLeft
  rw [Matrix.conjTranspose_submatrix]
  let R := siteRowsTwoRight (m := m) f t A
  have hsub : Rᴴ.submatrix siteSwap id * R.submatrix id siteSwap = (Rᴴ * R).submatrix siteSwap siteSwap :=
    Matrix.submatrix_mul_equiv Rᴴ R siteSwap (Equiv.refl _) siteSwap
  rw [show (siteRowsTwoRight (m := m) f t A) = R from rfl, hsub]
  unfold R
  unfold siteRowsTwoRight siteComparisonOne siteTwoPortSum
  rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.mul_one]

/-- The bare square on each of the two ports. -/
def siteSquareTwo (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    Matrix (Fin (m + 1) × (Fin (m + 1) × κ)) (Fin (m + 1) × (Fin (m + 1) × κ)) ℂ :=
  siteTwoPortSum (siteSquareOne f t A)

theorem siteSquareTwo_split (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    siteSquareTwo (m := m) f t A =
      siteComparisonTwo f t A + siteTwoPortSum (siteTerminalOne f t A) := by
  rw [siteSquareTwo, siteSquareOne_split, siteTwoPortSum_add, ← siteComparisonTwo_eq_port_sum]

end
end QMA1D
