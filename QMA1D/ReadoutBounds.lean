import QMA1D.CentralRecurrence
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! A quantitative linear solve for the AI-12 mediator readout. -/

namespace QMA1D

open Matrix

noncomputable section

/-- The largest absolute entry of a finite table. -/
def tableSup {ι : Type*} (v : ι → ℝ) : ℝ := sSup (Set.range fun j => |v j|)

theorem abs_le_tableSup {ι : Type*} [Finite ι] (v : ι → ℝ) (j : ι) : |v j| ≤ tableSup v :=
  le_csSup (Finite.bddAbove_range _) ⟨j, rfl⟩

theorem tableSup_le {ι : Type*} [Nonempty ι] (v : ι → ℝ) {B : ℝ}
    (hB : ∀ j, |v j| ≤ B) : tableSup v ≤ B := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨j, rfl⟩
  exact hB j

theorem tableSup_nonneg {ι : Type*} [Finite ι] [Nonempty ι] (v : ι → ℝ) : 0 ≤ tableSup v := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact (abs_nonneg (v j)).trans (abs_le_tableSup v j)

theorem tableSup_zero {ι : Type*} [Finite ι] [Nonempty ι] : tableSup (0 : ι → ℝ) = 0 := by
  exact le_antisymm (tableSup_le _ (by simp)) (tableSup_nonneg _)

/-- The sum of absolute entries of the inverse Vandermonde matrix bounds all its row sums. -/
def inverseVandermondeMass {D : ℕ} (address : Fin D → ℝ) : ℝ :=
  ∑ j : Fin D, ∑ r : Fin D, |(Matrix.vandermonde address)⁻¹ j r|

theorem inverseVandermondeMass_nonneg {D : ℕ} (address : Fin D → ℝ) :
    0 ≤ inverseVandermondeMass address :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

def readoutTailMass {D : ℕ} (correction : Fin D → ℝ) (T : ℝ) : ℝ :=
  T ^ D * ∑ r, |correction r|

private theorem readoutTailMass_nonneg {D : ℕ} (correction : Fin D → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ readoutTailMass correction T :=
  mul_nonneg (pow_nonneg hT _) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- A fixed small-drive threshold using an entry-sum bound for the inverse Vandermonde. -/
def centralReadoutRadius {D : ℕ} (address correction : Fin D → ℝ) (T : ℝ) : ℝ :=
  1 / (2 * (1 + inverseVandermondeMass address * readoutTailMass correction T))

theorem centralReadoutRadius_pos {D : ℕ} (address correction : Fin D → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    0 < centralReadoutRadius address correction T := by
  have hC := inverseVandermondeMass_nonneg address
  have hR := readoutTailMass_nonneg correction hT
  unfold centralReadoutRadius
  positivity

theorem centralReadoutRadius_le_one {D : ℕ} (address correction : Fin D → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    centralReadoutRadius address correction T ≤ 1 := by
  have hprod := mul_nonneg (inverseVandermondeMass_nonneg address) (readoutTailMass_nonneg correction hT)
  unfold centralReadoutRadius
  rw [div_le_iff₀ (by linarith), one_mul]
  linarith

private theorem inverse_vandermonde_entry_bound {D : ℕ} (address : Fin D → ℝ)
    (v : Fin D → ℝ) {B : ℝ} (hB : ∀ j, |v j| ≤ B) (hB₀ : 0 ≤ B) (j : Fin D) :
    |((Matrix.vandermonde address)⁻¹.mulVec v) j| ≤ inverseVandermondeMass address * B := by
  let V := (Matrix.vandermonde address)⁻¹
  rw [Matrix.mulVec, dotProduct]
  calc
    _ ≤ ∑ r : Fin D, |V j r * v r| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ r : Fin D, |V j r| * B := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hB r) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ hB₀
      exact Finset.single_le_sum (f := fun i : Fin D => ∑ r : Fin D, |V i r|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)

private theorem readout_solution_bound {D : ℕ} (hD : 0 < D) (f : ℕ → ℂ)
    (address correction : Fin D → ℝ) (ha : Function.Injective address)
    {T h : ℝ} (hT : 0 ≤ T) (ht : ∀ j, 0 ≤ address j ∧ address j ≤ T)
    (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (hsmall : h * (inverseVandermondeMass address * readoutTailMass correction T) ≤ 1 / 2)
    (u g : Fin D → ℝ) (heq : (centralReadout f address correction h).mulVec u = g) :
    tableSup u ≤ 2 * inverseVandermondeMass address * centralPartition D f T * tableSup g := by
  let _ : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let V := Matrix.vandermonde address
  let C := inverseVandermondeMass address
  let R := readoutTailMass correction T
  let Z (j : Fin D) := centralPartition D f (h * address j)
  let U (j r : Fin D) := correction r * h ^ (D - r.val) * address j ^ D
  let b (j : Fin D) := Z j * g j + ∑ r, U j r * u r
  have hZ (j : Fin D) : 1 ≤ Z j := centralPartition_ge_one _ _ (mul_nonneg hh (ht j).1)
  have hZT (j : Fin D) : Z j ≤ centralPartition D f T := by
    have haddr : h * address j ≤ T :=
      (mul_le_of_le_one_left (ht j).1 hh₁).trans (ht j).2
    unfold Z centralPartition
    refine Finset.sum_le_sum fun r _ => ?_
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg hh (ht j).1) haddr _)
      (Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _)
  have hV : IsUnit V.det :=
    isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ha)
  have hmul : V.mulVec u = b := by
    funext j
    have hj := congrFun heq j
    change (∑ r : Fin D, ((V j r - U j r) / Z j) * u r) = g j at hj
    have hZne := (zero_lt_one.trans_le (hZ j)).ne'
    have hrow :
        (∑ r : Fin D, ((V j r - U j r) / Z j) * u r) * Z j =
          V.mulVec u j - ∑ r : Fin D, U j r * u r := by
      simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro r _
      rw [mul_right_comm _ (u r), div_mul_cancel₀ _ hZne, sub_mul]
    rw [hj] at hrow
    unfold b
    linarith
  have hu : u = V⁻¹.mulVec b := by
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hV, Matrix.one_mulVec]
  have hterm (j r : Fin D) : |U j r| ≤ h * T ^ D * |correction r| := by
    have hpow : h ^ (D - r.val) ≤ h := by
      have hr : 1 ≤ D - r.val := by have := r.isLt; omega
      simpa only [pow_one] using pow_le_pow_of_le_one hh hh₁ hr
    unfold U
    rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hh _), abs_of_nonneg (pow_nonneg (ht j).1 _)]
    calc
      _ = (h ^ (D - r.val) * address j ^ D) * |correction r| := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hpow
        (pow_le_pow_left₀ (ht j).1 (ht j).2 _) (pow_nonneg (ht j).1 _) hh) (abs_nonneg _)
  have herror (j : Fin D) : |∑ r, U j r * u r| ≤ h * R * tableSup u := by
    calc
      _ ≤ ∑ r, |U j r * u r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ r, (h * T ^ D * |correction r|) * tableSup u := by
        refine Finset.sum_le_sum fun r _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hterm j r) (abs_le_tableSup u r) (abs_nonneg _)
          (mul_nonneg (mul_nonneg hh (pow_nonneg hT _)) (abs_nonneg _))
      _ = _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        change h * T ^ D * (∑ r : Fin D, |correction r|) * tableSup u = _
        exact congrArg (· * tableSup u) (mul_assoc h (T ^ D) (∑ r : Fin D, |correction r|))
  have hb (j : Fin D) : |b j| ≤ centralPartition D f T * tableSup g + h * R * tableSup u := by
    unfold b
    refine (abs_add_le ..).trans (add_le_add ?_ (herror j))
    have hZT₀ := zero_le_one.trans ((hZ j).trans (hZT j))
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans (hZ j))]
    exact mul_le_mul (hZT j) (abs_le_tableSup g j) (abs_nonneg _) hZT₀
  have hB₀ : 0 ≤ centralPartition D f T * tableSup g + h * R * tableSup u :=
    add_nonneg (mul_nonneg (zero_le_one.trans (centralPartition_ge_one _ _ hT)) (tableSup_nonneg g))
      (mul_nonneg (mul_nonneg hh (readoutTailMass_nonneg correction hT)) (tableSup_nonneg u))
  have hU : tableSup u ≤ C * (centralPartition D f T * tableSup g + h * R * tableSup u) := by
    apply tableSup_le
    intro j
    rw [congrFun hu j]
    exact inverse_vandermonde_entry_bound address b hb hB₀ j
  have hcontract := mul_le_mul_of_nonneg_right hsmall (tableSup_nonneg u)
  change h * (C * R) * tableSup u ≤ 1 / 2 * tableSup u at hcontract
  change tableSup u ≤ 2 * C * centralPartition D f T * tableSup g
  linarith only [hU, hcontract]

/-- At the explicit threshold, the readout has a unique solution with a
uniform infinity-norm bound, independent of the drive. -/
theorem centralReadout_bounded_synthesis {D : ℕ} (hD : 0 < D) (f : ℕ → ℂ)
    (address correction : Fin D → ℝ) (ha : Function.Injective address)
    {T h : ℝ} (hT : 0 ≤ T) (ht : ∀ j, 0 ≤ address j ∧ address j ≤ T)
    (hh : 0 ≤ h) (hsmall : h ≤ centralReadoutRadius address correction T) (g : Fin D → ℝ) :
    ∃! u, (centralReadout f address correction h).mulVec u = g ∧
      tableSup u ≤ 2 * inverseVandermondeMass address * centralPartition D f T * tableSup g := by
  let _ : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let A := centralReadout f address correction h
  let C := inverseVandermondeMass address
  let R := readoutTailMass correction T
  have hCR := mul_nonneg (inverseVandermondeMass_nonneg address) (readoutTailMass_nonneg correction hT)
  have hh₁ := hsmall.trans (centralReadoutRadius_le_one address correction hT)
  have hcontract : h * (C * R) ≤ 1 / 2 := by
    change h ≤ 1 / (2 * (1 + C * R)) at hsmall
    rw [le_div_iff₀ (by positivity)] at hsmall
    nlinarith only [hsmall, hh]
  have hbound := readout_solution_bound hD f address correction ha hT ht hh hh₁ hcontract
  have hinj : Function.Injective A.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply Matrix.ker_mulVecLin_eq_bot_iff.mpr
    intro v hv
    have hvb := hbound v 0 hv
    rw [tableSup_zero, mul_zero] at hvb
    funext j
    exact abs_eq_zero.mp (le_antisymm ((abs_le_tableSup v j).trans hvb) (abs_nonneg _))
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.mp hinj) g
  refine ⟨u, ⟨hu, hbound u g hu⟩, ?_⟩
  intro v hv
  exact hinj (hv.1.trans hu.symm)

end
end QMA1D
