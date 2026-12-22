import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The finite-dimensional contraction estimates used for the quadratic response chart. -/

namespace QMA1D

open Matrix

noncomputable section

/-- A family of homogeneous quadratic forms. -/
def responseQuadratic {ι κ : Type*} [Fintype ι] (C : κ → Matrix ι ι ℝ)
    (x : ι → ℝ) (i : κ) : ℝ :=
  ∑ j, ∑ k, C i j k * (x j * x k)

@[simp] theorem responseQuadratic_zero {ι κ : Type*} [Fintype ι] (C : κ → Matrix ι ι ℝ) :
    responseQuadratic C 0 = 0 := by
  ext i
  simp [responseQuadratic]

theorem response_mulVec_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix κ ι ℝ) (x : ι → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hRow : ∀ i, ∑ j, |A i j| ≤ a) : ‖A *ᵥ x‖ ≤ a * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg ha (norm_nonneg x))).2
  intro i
  calc
    ‖(A *ᵥ x) i‖ = |∑ j, A i j * x j| := by rw [Real.norm_eq_abs]; rfl
    _ ≤ ∑ j, |A i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ (∑ j, |A i j|) * ‖x‖ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j)
          (abs_nonneg _)
    _ ≤ a * ‖x‖ := mul_le_mul_of_nonneg_right (hRow i) (norm_nonneg _)

private theorem response_abs_cross_sub {ι : Type*} [Fintype ι]
    (x y : ι → ℝ) (j k : ι) :
    |x j * x k - y j * y k| ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have hx : |x j| ≤ ‖x‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x j
  have hy : |y k| ≤ ‖y‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm y k
  have hd (i : ι) : |x i - y i| ≤ ‖x - y‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x - y) i
  calc
    _ = |x j * (x k - y k) + (x j - y j) * y k| := by congr 1; ring
    _ ≤ |x j * (x k - y k)| + |(x j - y j) * y k| := abs_add_le _ _
    _ ≤ ‖x‖ * ‖x - y‖ + ‖x - y‖ * ‖y‖ := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hx (hd k) (abs_nonneg _) (norm_nonneg _))
        (mul_le_mul (hd j) hy (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

/-- The row sums of a quadratic map bound its Lipschitz constant on a sup-norm box. -/
theorem response_quadratic_diff_norm_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    (C : κ → Matrix ι ι ℝ) (x y : ι → ℝ) {b : ℝ} (hb : 0 ≤ b)
    (hRow : ∀ i, ∑ j, ∑ k, |C i j k| ≤ b) :
    ‖responseQuadratic C x - responseQuadratic C y‖ ≤ b * (‖x‖ + ‖y‖) * ‖x - y‖ := by
  have hn : 0 ≤ (‖x‖ + ‖y‖) * ‖x - y‖ := by positivity
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ b * (‖x‖ + ‖y‖) * ‖x - y‖)).2
  intro i
  calc
    ‖(responseQuadratic C x - responseQuadratic C y) i‖ =
        |∑ j, ∑ k, C i j k * (x j * x k - y j * y k)| := by
      simp only [responseQuadratic, Pi.sub_apply, Real.norm_eq_abs, mul_sub, Finset.sum_sub_distrib]
    _ ≤ ∑ j, ∑ k, |C i j k * (x j * x k - y j * y k)| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ (∑ j, ∑ k, |C i j k|) * ((‖x‖ + ‖y‖) * ‖x - y‖) := by
      simp only [Finset.sum_mul, abs_mul]
      exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (response_abs_cross_sub x y j k) (abs_nonneg _)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_right (hRow i) hn

/-- A contraction in a nonempty closed sup-norm box has one fixed point in that box. -/
theorem responseBox_existsUnique_fixedPoint {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) → (ι → ℝ)) {r d : ℝ} {K : NNReal}
    (hr : 0 ≤ r) (hK : K < 1) (hZero : ‖T 0‖ ≤ d)
    (hMap : d + (K : ℝ) * r ≤ r)
    (hLip : ∀ x, ‖x‖ ≤ r → ∀ y, ‖y‖ ≤ r → ‖T x - T y‖ ≤ (K : ℝ) * ‖x - y‖) :
    ∃! x, ‖x‖ ≤ r ∧ T x = x := by
  let s := Metric.closedBall (0 : ι → ℝ) r
  have hs (x : ι → ℝ) : x ∈ s ↔ ‖x‖ ≤ r := by
    simp [s, Metric.mem_closedBall, dist_eq_norm]
  have hMaps : Set.MapsTo T s s := by
    intro x hx
    apply (hs (T x)).2
    have hh := hLip x ((hs x).1 hx) 0 (by simpa using hr)
    rw [sub_zero] at hh
    calc
      ‖T x‖ = ‖(T x - T 0) + T 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖T x - T 0‖ + ‖T 0‖ := norm_add_le _ _
      _ ≤ (K : ℝ) * r + d := add_le_add
        (hh.trans (mul_le_mul_of_nonneg_left ((hs x).1 hx) K.coe_nonneg)) hZero
      _ ≤ r := by simpa only [add_comm] using hMap
  have hOn : LipschitzOnWith K T s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [dist_eq_norm] using hLip x ((hs x).1 hx) y ((hs y).1 hy)
  have hc : ContractingWith K (hMaps.restrict T s) := ⟨hK, fun x y => hOn x.property y.property⟩
  have h0 : (0 : ι → ℝ) ∈ s := (hs 0).2 (by simpa using hr)
  obtain ⟨x, hx, hTx, _⟩ := hc.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hMaps h0
    (edist_ne_top _ _)
  refine ⟨x, ⟨(hs x).1 hx, hTx⟩, ?_⟩
  rintro y ⟨hy, hTy⟩
  have hd := hLip y hy x ((hs x).1 hx)
  change T x = x at hTx
  rw [hTy, hTx] at hd
  by_contra hn
  have hp : 0 < ‖y - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have hkr : (K : ℝ) < 1 := by exact_mod_cast hK
  exact (not_lt_of_ge hd) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hkr hp)

/-- The quadratic fixed-point map used after translating the center of the chart to zero. -/
def responseFixedPointMap {ι : Type*} [Fintype ι] (g : ι → ℝ) (A : Matrix ι ι ℝ)
    (C : ι → Matrix ι ι ℝ) (x : ι → ℝ) : ι → ℝ :=
  g + A *ᵥ x - responseQuadratic C x

theorem responseFixedPointMap_existsUnique {ι : Type*} [Fintype ι]
    (g : ι → ℝ) (A : Matrix ι ι ℝ) (C : ι → Matrix ι ι ℝ)
    {r a b d : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : ∀ i, ∑ j, |A i j| ≤ a) (hB : ∀ i, ∑ j, ∑ k, |C i j k| ≤ b)
    (hg : ‖g‖ ≤ d) (hK : a + 2 * r * b < 1) (hs : d + (a + 2 * r * b) * r ≤ r) :
    ∃! x, ‖x‖ ≤ r ∧ responseFixedPointMap g A C x = x := by
  let K : NNReal := ⟨a + 2 * r * b, by positivity⟩
  refine responseBox_existsUnique_fixedPoint _ (K := K) hr ?_ ?_ hs ?_
  · exact hK
  · simpa [responseFixedPointMap] using hg
  · intro x hx y hy
    change ‖responseFixedPointMap g A C x - responseFixedPointMap g A C y‖ ≤
      (a + 2 * r * b) * ‖x - y‖
    have hId : responseFixedPointMap g A C x - responseFixedPointMap g A C y =
        A *ᵥ (x - y) - (responseQuadratic C x - responseQuadratic C y) := by
      simp only [responseFixedPointMap, Matrix.mulVec_sub]
      abel
    rw [hId]
    calc
      _ ≤ ‖A *ᵥ (x - y)‖ + ‖responseQuadratic C x - responseQuadratic C y‖ := norm_sub_le _ _
      _ ≤ a * ‖x - y‖ + b * (‖x‖ + ‖y‖) * ‖x - y‖ :=
        add_le_add (response_mulVec_norm_le A _ ha hA) (response_quadratic_diff_norm_le C _ _ hb hB)
      _ ≤ a * ‖x - y‖ + b * (r + r) * ‖x - y‖ := by gcongr
      _ = _ := by ring

/-- An induced row bound below one on the defect from identity guarantees invertibility. -/
theorem response_isUnit_of_one_sub_row {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {q : ℝ} (hq : q < 1)
    (h : ∀ i, ∑ j, |(1 - A) i j| ≤ q) : IsUnit A := by
  apply (Matrix.isUnit_iff_isUnit_det A).2
  apply isUnit_iff_ne_zero.mpr
  apply det_ne_zero_of_sum_row_lt_diag
  intro i
  have hRow := h i
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)] at hRow
  have hDiag : |(1 - A) i i| = |1 - A i i| := by simp
  have hOff :
      (∑ j ∈ Finset.univ.erase i, |(1 - A) i j|) = ∑ j ∈ Finset.univ.erase i, ‖A i j‖ := by
    apply Finset.sum_congr rfl
    intro j hj
    have hn : i ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    simp [hn, Real.norm_eq_abs]
  rw [hDiag, hOff] at hRow
  have hTriangle := abs_add_le (1 - A i i) (A i i)
  rw [sub_add_cancel, abs_one] at hTriangle
  rw [Real.norm_eq_abs]
  linarith

end
end QMA1D
