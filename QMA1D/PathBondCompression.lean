import QMA1D.PathBonds
import QMA1D.PartialSiteCompression

/-! The two partial site encodings on each parity-oriented edge. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

abbrev PathPartialIndex {n : ℕ} (j : Fin n) :=
  partialSiteIndex (pathSitePort j).Index (Fin 8) (pathSiteIsOdd j)

def pathFirstEncoding {n : ℕ} (t s : ℝ) (j : Fin n) :
    Matrix (pathSitePort j).Index (PathPartialIndex j) ℂ :=
  partialSiteFirst (pathSiteEncoding t s j) (pathSiteIsOdd j)

def pathSecondEncoding {n : ℕ} (t s : ℝ) (j : Fin n) :
    Matrix (PathPartialIndex j) (Fin 8) ℂ :=
  partialSiteSecond (pathSiteEncoding t s j) (pathSiteIsOdd j)

theorem pathFirstEncoding_isometry {n : ℕ} (t s : ℝ) (j : Fin n) :
    (pathFirstEncoding t s j)ᴴ * pathFirstEncoding t s j = 1 :=
  partialSiteFirst_isometry _ ((pathSitePort j).encoding_isometry _) _

theorem pathSecondEncoding_isometry {n : ℕ} (t s : ℝ) (j : Fin n) :
    (pathSecondEncoding t s j)ᴴ * pathSecondEncoding t s j = 1 :=
  partialSiteSecond_isometry _ ((pathSitePort j).encoding_isometry _) _

private def selectedIndexEquiv (α β : Type) (b : Bool) (h : b = true) :
    β ≃ partialSiteIndex α β b := Equiv.cast (by subst b; rfl)

private def unselectedIndexEquiv (α β : Type) (b : Bool) (h : b = false) :
    α ≃ partialSiteIndex α β b := Equiv.cast (by subst b; rfl)

private theorem first_selected {α β : Type} [DecidableEq α] (W : Matrix α β ℂ) (b : Bool)
    (h : b = true) : partialSiteFirst W b =
      Matrix.reindex (Equiv.refl _) (selectedIndexEquiv α β b h) W := by subst b; rfl

private theorem first_unselected {α α' β : Type} [DecidableEq α] [DecidableEq α']
    (W : Matrix α β ℂ) (b : Bool) (h : b = false) (e : α' ≃ α) :
    partialSiteFirst W b =
      Matrix.reindex e (e.trans (unselectedIndexEquiv α β b h)) (1 : Matrix α' α' ℂ) := by
  subst b
  change (1 : Matrix α α ℂ) = Matrix.reindex e e (1 : Matrix α' α' ℂ)
  simp

private theorem second_selected {α β : Type} [DecidableEq β] (W : Matrix α β ℂ) (b : Bool)
    (h : b = true) : partialSiteSecond W b =
      Matrix.reindex (selectedIndexEquiv α β b h) (Equiv.refl _) (1 : Matrix β β ℂ) := by
  subst b
  rfl

private theorem second_unselected {α β : Type} [DecidableEq β]
    (W : Matrix α β ℂ) (b : Bool) (h : b = false) : partialSiteSecond W b =
      Matrix.reindex (unselectedIndexEquiv α β b h) (Equiv.refl _) W := by subst b; rfl

private def pathHalfOddEquiv {n : ℕ} (e : Fin (n - 1)) :
    Fin 8 ≃ PathPartialIndex (pathBondOdd e) :=
  selectedIndexEquiv _ _ _ (pathBondOdd_isOdd e)

private def pathHalfEvenEquiv {n : ℕ} (e : Fin (n - 1)) :
    (pathEvenPort e).Index ≃ PathPartialIndex (pathBondEven e) :=
  (pathSidePortEquiv _ _).trans (unselectedIndexEquiv _ _ _ (pathBondEven_isEven e))

def pathHalfPortEquiv {n : ℕ} (e : Fin (n - 1)) :
    Fin 8 × (pathEvenPort e).Index ≃ PathPartialIndex (pathBondOdd e) × PathPartialIndex (pathBondEven e) :=
  (pathHalfOddEquiv e).prodCongr (pathHalfEvenEquiv e)

private theorem pathFirstEncoding_odd {n : ℕ} (e : Fin (n - 1)) (t s : ℝ) :
    pathFirstEncoding t s (pathBondOdd e) =
      Matrix.reindex (pathSidePortEquiv _ (pathSiteIsOdd (bondLeft e))) (pathHalfOddEquiv e)
        ((pathOddPort e).encoding t) := by
  unfold pathFirstEncoding
  rw [first_selected _ _ (pathBondOdd_isOdd e)]
  have h : pathSiteEncoding t s (pathBondOdd e) = (pathSitePort (pathBondOdd e)).encoding t := by
    simp [pathSiteEncoding, pathSiteDrive, pathBondOdd_isOdd]
  rw [h, ← pathSidePort_encoding (pathBondOdd e) (pathSiteIsOdd (bondLeft e))]
  rfl

private theorem pathFirstEncoding_even {n : ℕ} (e : Fin (n - 1)) (t s : ℝ) :
    pathFirstEncoding t s (pathBondEven e) =
      Matrix.reindex (pathSidePortEquiv _ (!pathSiteIsOdd (bondLeft e))) (pathHalfEvenEquiv e)
        (1 : Matrix (pathEvenPort e).Index (pathEvenPort e).Index ℂ) :=
  first_unselected _ _ (pathBondEven_isEven e) _

theorem pathFirstEncoding_pair {n : ℕ} (e : Fin (n - 1)) (t s : ℝ) :
    pathFirstEncoding t s (pathBondOdd e) ⊗ₖ pathFirstEncoding t s (pathBondEven e) =
      Matrix.reindex (pathBondPortEquiv e) (pathHalfPortEquiv e)
        ((pathOddPort e).encoding t ⊗ₖ (1 : Matrix (pathEvenPort e).Index (pathEvenPort e).Index ℂ)) := by
  rw [pathFirstEncoding_odd, pathFirstEncoding_even, Matrix.kroneckerMap_reindex]
  rfl

theorem pathSecondEncoding_pair {n : ℕ} (e : Fin (n - 1)) (t s : ℝ) :
    pathSecondEncoding t s (pathBondOdd e) ⊗ₖ pathSecondEncoding t s (pathBondEven e) =
      Matrix.reindex (pathHalfPortEquiv e) ((Equiv.refl (Fin 8)).prodCongr (Equiv.refl (Fin 8)))
        ((1 : Matrix (Fin 8) (Fin 8) ℂ) ⊗ₖ (pathEvenPort e).encoding s) := by
  have ho : pathSecondEncoding t s (pathBondOdd e) =
      Matrix.reindex (pathHalfOddEquiv e) (Equiv.refl _) (1 : Matrix (Fin 8) (Fin 8) ℂ) :=
    second_selected _ _ (pathBondOdd_isOdd e)
  have he : pathSecondEncoding t s (pathBondEven e) =
      Matrix.reindex (pathHalfEvenEquiv e) (Equiv.refl _) ((pathEvenPort e).encoding s) := by
    unfold pathSecondEncoding
    rw [second_unselected _ _ (pathBondEven_isEven e)]
    have h : pathSiteEncoding t s (pathBondEven e) = (pathSitePort (pathBondEven e)).encoding s := by
      simp [pathSiteEncoding, pathSiteDrive, pathBondEven_isEven]
    rw [h, ← pathSidePort_encoding (pathBondEven e) (!pathSiteIsOdd (bondLeft e))]
    rfl
  rw [ho, he, Matrix.kroneckerMap_reindex]
  rfl

def pathBondHalfLookup {n : ℕ} (e : Fin (n - 1)) (t : ℝ) (g : Fin 64 × Fin 64 → ℝ) :
    Matrix (PathPartialIndex (pathBondOdd e) × PathPartialIndex (pathBondEven e))
      (PathPartialIndex (pathBondOdd e) × PathPartialIndex (pathBondEven e)) ℂ :=
  Matrix.reindex (pathHalfPortEquiv e) (pathHalfPortEquiv e) (siteBondHalf (pathOddPort e) (pathEvenPort e) t g)

/-- Compressing the odd sites sends each lifted table to its first site compression. -/
theorem pathBondOperator_first_compression {n : ℕ} (g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ) (t s : ℝ) :
    matrixPullback (siteTensor (pathFirstEncoding t s)) (pathBondOperator g) =
      ∑ e, liftSitePair (pathBondOdd e) (pathBondEven e) (pathBondOdd_ne_even e) (pathBondHalfLookup e t (g e)) := by
  rw [pathBondOperator, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [liftSitePair_compression _ _ _ _ _ (pathFirstEncoding_isometry t s), pathFirstEncoding_pair,
    pathBondLookup, matrixPullback_reindex]
  rfl

end
end QMA1D
