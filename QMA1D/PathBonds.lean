import QMA1D.SitePair
import QMA1D.SiteBondBounds

/-! The local bond tables in the coordinates of the open AI-12 site path. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

/-- In the paper's one-based numbering the first site is odd. -/
def pathSiteIsOdd {n : ℕ} (j : Fin n) : Bool := decide (j.val % 2 = 0)

theorem pathSiteIsOdd_right {n : ℕ} (e : Fin (n - 1)) :
    pathSiteIsOdd (bondRight e) = !pathSiteIsOdd (bondLeft e) := by
  by_cases h : e.val % 2 = 0
  · have hr : (e.val + 1) % 2 ≠ 0 := by omega
    simp [pathSiteIsOdd, bondLeft, bondRight, h, hr]
  · have hr : (e.val + 1) % 2 = 0 := by omega
    simp [pathSiteIsOdd, bondLeft, bondRight, h, hr]

abbrev pathBondOdd {n : ℕ} (e : Fin (n - 1)) : Fin n :=
  if pathSiteIsOdd (bondLeft e) then bondLeft e else bondRight e

abbrev pathBondEven {n : ℕ} (e : Fin (n - 1)) : Fin n :=
  if pathSiteIsOdd (bondLeft e) then bondRight e else bondLeft e

theorem pathBondOdd_isOdd {n : ℕ} (e : Fin (n - 1)) : pathSiteIsOdd (pathBondOdd e) = true := by
  cases h : pathSiteIsOdd (bondLeft e) <;> simp [pathBondOdd, h, pathSiteIsOdd_right]

theorem pathBondEven_isEven {n : ℕ} (e : Fin (n - 1)) : pathSiteIsOdd (pathBondEven e) = false := by
  cases h : pathSiteIsOdd (bondLeft e) <;> simp [pathBondEven, h, pathSiteIsOdd_right]

theorem pathBondOdd_ne_even {n : ℕ} (e : Fin (n - 1)) : pathBondOdd e ≠ pathBondEven e := by
  intro h
  have ho := pathBondOdd_isOdd e
  rw [h, pathBondEven_isEven] at ho
  contradiction

private def sidePort (endpoint rightSide : Bool) : SitePort :=
  if endpoint then .single else if rightSide then .second else .first

/-- The first coordinate is the left auxiliary and the second coordinate is the right auxiliary. -/
def pathSidePort {n : ℕ} (j : Fin n) (rightSide : Bool) : SitePort :=
  sidePort (decide (j.val = 0 ∨ j.val + 1 = n)) rightSide

def pathSitePort {n : ℕ} (j : Fin n) : SitePort := pathSidePort j false

abbrev PathSiteConfig (n : ℕ) := ∀ j : Fin n, (pathSitePort j).Index

theorem pathSitePort_endpoint {n : ℕ} (j : Fin n) (h : j.val = 0 ∨ j.val + 1 = n) :
    pathSitePort j = .single := by
  unfold pathSitePort pathSidePort
  rw [show decide (j.val = 0 ∨ j.val + 1 = n) = true from decide_eq_true h]
  rfl

theorem pathSitePort_interior {n : ℕ} (j : Fin n) (h : ¬ (j.val = 0 ∨ j.val + 1 = n)) :
    pathSitePort j = .first := by
  unfold pathSitePort pathSidePort
  rw [show decide (j.val = 0 ∨ j.val + 1 = n) = false from decide_eq_false h]
  rfl

/-- Logical data coordinate of a site inside its parent code. -/
def SitePort.coordinateData : (p : SitePort) → p.Index → Fin 8
  | .single, x => x.2
  | .first, x | .second, x => x.2.2

/-- At an endpoint both selectors return its only attached auxiliary. -/
def SitePort.coordinateAux : (p : SitePort) → Bool → p.Index → Fin 64
  | .single, _, x => x.1
  | .first, b, x | .second, b, x => if b then x.2.1 else x.1

private theorem sidePort_index_eq (endpoint rightSide : Bool) :
    (sidePort endpoint rightSide).Index = (sidePort endpoint false).Index := by
  cases endpoint <;> cases rightSide <;> rfl

def pathSidePortEquiv {n : ℕ} (j : Fin n) (rightSide : Bool) :
    (pathSidePort j rightSide).Index ≃ (pathSitePort j).Index :=
  Equiv.cast (sidePort_index_eq _ _)

private theorem sidePort_label_coordinate (endpoint rightSide : Bool)
    (x : (sidePort endpoint false).Index) :
    (sidePort endpoint rightSide).label ((Equiv.cast (sidePort_index_eq endpoint rightSide)).symm x) =
      (sidePort endpoint false).coordinateAux rightSide x := by
  cases endpoint <;> cases rightSide <;> rfl

theorem pathSidePort_label_coordinate {n : ℕ} (j : Fin n) (rightSide : Bool)
    (x : (pathSitePort j).Index) :
    (pathSidePort j rightSide).label ((pathSidePortEquiv j rightSide).symm x) =
      (pathSitePort j).coordinateAux rightSide x :=
  sidePort_label_coordinate _ rightSide x

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
private theorem sidePort_encoding (endpoint rightSide : Bool) (t : ℂ) :
    Matrix.reindex (Equiv.cast (sidePort_index_eq endpoint rightSide)) (Equiv.refl _)
      ((sidePort endpoint rightSide).encoding t) = (sidePort endpoint false).encoding t := by
  cases endpoint <;> cases rightSide <;> rfl

theorem pathSidePort_encoding {n : ℕ} (j : Fin n) (rightSide : Bool) (t : ℂ) :
    Matrix.reindex (pathSidePortEquiv j rightSide) (Equiv.refl _) ((pathSidePort j rightSide).encoding t) =
      (pathSitePort j).encoding t := sidePort_encoding _ rightSide t

abbrev pathOddPort {n : ℕ} (e : Fin (n - 1)) : SitePort :=
  pathSidePort (pathBondOdd e) (pathSiteIsOdd (bondLeft e))

abbrev pathEvenPort {n : ℕ} (e : Fin (n - 1)) : SitePort :=
  pathSidePort (pathBondEven e) (!pathSiteIsOdd (bondLeft e))

def pathBondPortEquiv {n : ℕ} (e : Fin (n - 1)) :
    (pathOddPort e).Index × (pathEvenPort e).Index ≃
      (pathSitePort (pathBondOdd e)).Index × (pathSitePort (pathBondEven e)).Index :=
  (pathSidePortEquiv (pathBondOdd e) (pathSiteIsOdd (bondLeft e))).prodCongr
    (pathSidePortEquiv (pathBondEven e) (!pathSiteIsOdd (bondLeft e)))

def pathSiteDrive {n : ℕ} (t s : ℝ) (j : Fin n) : ℝ :=
  if pathSiteIsOdd j then t else s

def pathSiteEncoding {n : ℕ} (t s : ℝ) (j : Fin n) :
    Matrix (pathSitePort j).Index (Fin 8) ℂ :=
  (pathSitePort j).encoding (pathSiteDrive t s j)

theorem pathSiteEncoding_isometry {n : ℕ} (t s : ℝ) (j : Fin n) :
    (pathSiteEncoding t s j)ᴴ * pathSiteEncoding t s j = 1 :=
  (pathSitePort j).encoding_isometry _

/-- The input interaction with the odd endpoint first. -/
def pathBondTarget (inp : HNNInput) (e : Fin (inp.n - 1)) :
    Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ :=
  let A : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ :=
    Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (inp.bond e)
  if pathSiteIsOdd (bondLeft e) then A
  else Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) A

theorem pathBondTarget_isHermitian (inp : HNNInput) (e : Fin (inp.n - 1)) :
    (pathBondTarget inp e).IsHermitian := by
  unfold pathBondTarget
  split
  · exact (inp.bond_herm e).reindex _
  · exact ((inp.bond_herm e).reindex _).reindex _

theorem pathBondTarget_norm_le (inp : HNNInput) (e : Fin (inp.n - 1)) :
    opNorm (pathBondTarget inp e) ≤ 1 := by
  unfold pathBondTarget
  split <;> simpa only [operatorNorm_reindex] using inp.bond_norm e

set_option maxHeartbeats 600000 in
theorem liftSitePair_pathBondTarget (inp : HNNInput) (e : Fin (inp.n - 1)) :
    liftSitePair (ι := fun _ => Fin 8) (pathBondOdd e) (pathBondEven e) (pathBondOdd_ne_even e)
      (pathBondTarget inp e) =
    embedBond e (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (inp.bond e)) := by
  have hne : bondLeft e ≠ bondRight e := by
    intro h
    have hv := congrArg Fin.val h
    simp only [bondLeft, bondRight] at hv
    omega
  let A : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ :=
    Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (inp.bond e)
  have hl := liftSitePair_embedBond e hne A
  have hr := (liftSitePair_swap (ι := fun _ => Fin 8) _ _ hne A).trans hl
  ext x y
  have hl' := congrFun (congrFun hl x) y
  have hr' := congrFun (congrFun hr x) y
  rw [liftSitePair_apply] at hl' hr' ⊢
  cases h : pathSiteIsOdd (bondLeft e)
  · simpa only [pathBondOdd, pathBondEven, pathBondTarget, h, Bool.false_eq_true, ite_false, A] using hr'
  · simpa only [pathBondOdd, pathBondEven, pathBondTarget, h, ite_true, A] using hl'

def pathBondLookup {n : ℕ} (e : Fin (n - 1)) (g : Fin 64 × Fin 64 → ℝ) :
    Matrix ((pathSitePort (pathBondOdd e)).Index × (pathSitePort (pathBondEven e)).Index)
      ((pathSitePort (pathBondOdd e)).Index × (pathSitePort (pathBondEven e)).Index) ℂ :=
  Matrix.reindex (pathBondPortEquiv e) (pathBondPortEquiv e)
    (siteBondLookup (pathOddPort e) (pathEvenPort e) g)

def pathBondOperator {n : ℕ} (g : Fin (n - 1) → Fin 64 × Fin 64 → ℝ) :
    Matrix (∀ j : Fin n, (pathSitePort j).Index) (∀ j : Fin n, (pathSitePort j).Index) ℂ :=
  ∑ e, liftSitePair (pathBondOdd e) (pathBondEven e) (pathBondOdd_ne_even e) (pathBondLookup e (g e))

theorem pathBondEncoding_pair {n : ℕ} (e : Fin (n - 1)) (t s : ℝ) :
    pathSiteEncoding t s (pathBondOdd e) ⊗ₖ pathSiteEncoding t s (pathBondEven e) =
      Matrix.reindex (pathBondPortEquiv e) ((Equiv.refl (Fin 8)).prodCongr (Equiv.refl (Fin 8)))
        ((pathOddPort e).encoding t ⊗ₖ (pathEvenPort e).encoding s) := by
  unfold pathBondPortEquiv
  rw [← Matrix.kroneckerMap_reindex, pathSidePort_encoding, pathSidePort_encoding]
  simp [pathSiteEncoding, pathSiteDrive, pathBondOdd_isOdd, pathBondEven_isEven]

theorem pathBondOperator_compression (inp : HNNInput) (t s : ℝ)
    (g : Fin (inp.n - 1) → Fin 64 × Fin 64 → ℝ)
    (hg : ∀ e, matrixPullback ((pathOddPort e).encoding t ⊗ₖ (pathEvenPort e).encoding s)
      (siteBondLookup (pathOddPort e) (pathEvenPort e) (g e)) = pathBondTarget inp e) :
    Matrix.reindex (spinBasis 8 inp.n) (spinBasis 8 inp.n)
      (matrixPullback (siteTensor (pathSiteEncoding t s)) (pathBondOperator g)) = inp.totalHamiltonian := by
  unfold pathBondOperator HNNInput.totalHamiltonian
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [liftSitePair_compression _ _ _ _ (pathSiteEncoding t s) (pathSiteEncoding_isometry t s)]
  rw [pathBondEncoding_pair, pathBondLookup, matrixPullback_reindex, hg]
  exact liftSitePair_pathBondTarget inp e

/-- Every open-path input has bond tables with exact joint compression and a uniform coefficient bound. -/
theorem exists_path_bond_tables_local :
    ∃ (C t₀ : ℝ), 0 < C ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ (inp : HNNInput) (t s : ℝ),
      0 < t → t ≤ t₀ → 0 < s → s ≤ t₀ →
      ∃ g : Fin (inp.n - 1) → Fin 64 × Fin 64 → ℝ,
        (∀ e, matrixPullback ((pathOddPort e).encoding t ⊗ₖ (pathEvenPort e).encoding s)
          (siteBondLookup (pathOddPort e) (pathEvenPort e) (g e))=pathBondTarget inp e) ∧
        (∀ e a, |g e a| ≤ C / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) ∧
        Matrix.reindex (spinBasis 8 inp.n) (spinBasis 8 inp.n)
          (matrixPullback (siteTensor (pathSiteEncoding t s)) (pathBondOperator g)) = inp.totalHamiltonian := by
  obtain ⟨C, t₀, hC, h₀, h₁, ht⟩ := auxSite_bond_table
  refine ⟨C, t₀, hC, h₀, h₁, fun inp t s htpos hts hspos hss => ?_⟩
  choose g hcomp hbound using fun e =>
    ht (pathOddPort e) (pathEvenPort e) t s htpos hts hspos hss (pathBondTarget inp e)
      (pathBondTarget_isHermitian inp e)
  refine ⟨g,hcomp,fun e a => (hbound e a).trans ?_,pathBondOperator_compression inp t s g hcomp⟩
  apply div_le_div_of_nonneg_right _ (mul_nonneg (pow_nonneg htpos.le _) (pow_nonneg hspos.le _))
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (pathBondTarget_norm_le inp e) hC.le

theorem exists_path_bond_tables :
    ∃ (C t₀ : ℝ), 0 < C ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ ∀ (inp : HNNInput) (t s : ℝ),
      0 < t → t ≤ t₀ → 0 < s → s ≤ t₀ →
      ∃ g : Fin (inp.n - 1) → Fin 64 × Fin 64 → ℝ,
        (∀ e a, |g e a| ≤ C / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) ∧
        Matrix.reindex (spinBasis 8 inp.n) (spinBasis 8 inp.n)
          (matrixPullback (siteTensor (pathSiteEncoding t s)) (pathBondOperator g)) = inp.totalHamiltonian := by
  obtain ⟨C,r,hC,hr,hr₁,h⟩ := exists_path_bond_tables_local
  refine ⟨C,r,hC,hr,hr₁,fun inp t s ht htt hs hst => ?_⟩
  obtain ⟨g,_,hg,hExact⟩ := h inp t s ht htt hs hst
  exact ⟨g,hg,hExact⟩

end
end QMA1D
