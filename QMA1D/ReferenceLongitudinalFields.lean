import QMA1D.ReferenceLongitudinalControl
import QMA1D.ReferenceRoundedOutput

/-! The physical support of arbitrary longitudinal input fields, before and after rounding. -/

namespace QMA1D

noncomputable section

private theorem referenceCoreControlCoefficients_z {m : ℕ} (i : Fin (m + 1)) (c : ℝ) :
    referenceCoreControlCoefficients i (Pi.single .Z c) =
      fieldCoefficientAt (referencePhysicalPosition (.inl i) (0 : Fin 3)) .Z c := by
  unfold referenceCoreControlCoefficients
  classical
  rw [Finset.sum_eq_single PauliAxis.Z]
  · simp [coreControlRight]
  · intro a _ ha
    rw [Pi.single_eq_of_ne ha]
    funext q b
    simp [fieldCoefficientAt]
  · simp

/-- Physical sites eligible to carry instance-dependent source longitudinal fields. -/
def referenceLongitudinalSite {m : ℕ} (i : Fin (m + 1)) : Fin (referenceChainLength m) :=
  referencePhysicalPosition (.inl i) (0 : Fin 3)

/-- Each coefficient is put on the first spin of its core and on the Z axis. -/
def referenceLongitudinalCoefficients {m : ℕ} (u : Fin (m + 1) → ℝ) : ReferencePhysicalFields m :=
  ∑ i, fieldCoefficientAt (referenceLongitudinalSite i) .Z (u i)

theorem referenceLongitudinalCoefficients_as_core_controls {m : ℕ} (u : Fin (m + 1) → ℝ) :
    referenceLongitudinalCoefficients u =
      ∑ i, referenceCoreControlCoefficients i (Pi.single .Z (u i)) := by
  simp only [referenceLongitudinalCoefficients, referenceCoreControlCoefficients_z, referenceLongitudinalSite]

theorem referenceLongitudinalCoefficients_support {m : ℕ} (u : Fin (m + 1) → ℝ)
    (q : Fin (referenceChainLength m)) (a : PauliAxis)
    (hq : ∀ i, q ≠ referenceLongitudinalSite i ∨ a ≠ .Z) :
    referenceLongitudinalCoefficients u q a = 0 := by
  simp only [referenceLongitudinalCoefficients, Finset.sum_apply, fieldCoefficientAt]
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases hq i with h | h <;> simp [h]

theorem referenceLongitudinalCoefficients_smul {m : ℕ} (c : ℝ) (u : Fin (m + 1) → ℝ) :
    referenceLongitudinalCoefficients (c • u) = c • referenceLongitudinalCoefficients u := by
  funext q a
  simp only [referenceLongitudinalCoefficients, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    fieldCoefficientAt]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- A fixed scale and rounding grid preserve all physical fields outside the selected Z ports. -/
theorem referenceRoundedOutput_longitudinal_support {m : ℕ} (h : ReferencePhysicalFields m)
    (u : Fin (m + 1) → ℝ) (bits : ℕ) (q : Fin (referenceChainLength m)) (a : PauliAxis)
    (hq : ∀ i, q ≠ referenceLongitudinalSite i ∨ a ≠ .Z) :
    (xyzRoundFields bits (referenceOutputXYZ m (h + referenceLongitudinalCoefficients u))).field q a =
      (xyzRoundFields bits (referenceOutputXYZ m h)).field q a := by
  simp only [xyzRoundFields, referenceOutputXYZ, referenceGaugedXYZ, Pi.add_apply,
    referenceLongitudinalCoefficients_support u q a hq, add_zero]

end

end QMA1D
