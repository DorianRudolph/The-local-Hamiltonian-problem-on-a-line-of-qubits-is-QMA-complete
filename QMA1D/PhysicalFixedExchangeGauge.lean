import QMA1D.ReferenceCoefficients
import QMA1D.SitePairPullback
import QMA1D.FixedExchange

/-! The period-thirteen product Z conjugation fixes every present exchange to minus one. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

set_option maxHeartbeats 900000

/-- Sign applied to a field by the prescribed single-site Z conjugation. -/
def fixedSpinSign (j : ℕ) (a : PauliAxis) : ℝ :=
  if a ≠ .Z ∧ fixedGaugeBit j = 1 then -1 else 1

private def fixedSpinFactor (j : ℕ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if fixedGaugeBit j = 1 then pauliZ else 1

private theorem fixedSpinFactor_isometry (j : ℕ) :
    (fixedSpinFactor j)ᴴ * fixedSpinFactor j = 1 := by
  unfold fixedSpinFactor
  split_ifs
  · exact coreZGauge_unitary
  · rw [Matrix.conjTranspose_one, Matrix.one_mul]

private theorem fixedSpinFactor_pauli (j : ℕ) (a : PauliAxis) :
    matrixPullback (fixedSpinFactor j) (pauliMat a) = (fixedSpinSign j a : ℂ) • pauliMat a := by
  by_cases hj : fixedGaugeBit j = 1
  · simp only [fixedSpinFactor, hj, if_true, fixedSpinSign, and_true, matrixPullback_eq_mul]
    cases a <;> ext x y <;> fin_cases x <;> fin_cases y <;>
      norm_num [pauliMat, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply,
        Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Complex.star_def]
  · simp [fixedSpinFactor, fixedSpinSign, hj, matrixPullback_eq_mul]

/-- The product unitary implementing the physical gauge. -/
def fixedSpinGauge (N : ℕ) : Matrix (SpinConfig 2 N) (SpinConfig 2 N) ℂ :=
  siteTensor (fun j : Fin N => fixedSpinFactor j.val)

theorem fixedSpinGauge_isometry (N : ℕ) : (fixedSpinGauge N)ᴴ * fixedSpinGauge N = 1 :=
  siteTensor_isometry _ (fun j => fixedSpinFactor_isometry j.val)

theorem fixedSpinGauge_site {N : ℕ} (j : Fin N) (a : PauliAxis) :
    matrixPullback (fixedSpinGauge N) (embedSite j (pauliMat a)) =
      (fixedSpinSign j.val a : ℂ) • embedSite j (pauliMat a) := by
  have h := matrixPullback_liftSite (ι := fun _ : Fin N => Fin 2) (κ := fun _ : Fin N => Fin 2)
    (fun q : Fin N => fixedSpinFactor q.val) (fun q => fixedSpinFactor_isometry q.val) j (pauliMat a)
  rw [liftSite_eq_embedSite, fixedSpinFactor_pauli, liftSite_smul, liftSite_eq_embedSite] at h
  exact h

theorem fixedSpinGauge_bond {N : ℕ} (e : Fin (N - 1)) (a : PauliAxis) :
    matrixPullback (fixedSpinGauge N) (embedBond e (pauliMat a ⊗ₖ pauliMat a)) =
      ((fixedSpinSign e.val a * fixedSpinSign (e.val + 1) a : ℝ) : ℂ) •
        embedBond e (pauliMat a ⊗ₖ pauliMat a) := by
  have he : bondLeft e ≠ bondRight e := by
    intro h
    have hh := congrArg Fin.val h
    change e.val = e.val + 1 at hh
    omega
  rw [fixedSpinGauge, ← liftSitePair_embedBond e he, matrixPullback_liftSitePair _ _ he _
    (fun q => fixedSpinFactor_isometry q.val), matrixPullback_kronecker,
    fixedSpinFactor_pauli, fixedSpinFactor_pauli, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  let L := liftSitePairLinear (ι := fun _ : Fin N => Fin 2) (bondLeft e) (bondRight e) he
  change L (((fixedSpinSign e.val a : ℂ) * (fixedSpinSign (e.val + 1) a : ℂ)) •
    (pauliMat a ⊗ₖ pauliMat a)) = _
  rw [map_smul, Complex.ofReal_mul]
  rfl

private theorem fixedSpinSign_product (j : ℕ) (a : PauliAxis) :
    fixedSpinSign j a * fixedSpinSign (j + 1) a =
      if a ≠ .Z ∧ (j % 13 = 0 ∨ j % 13 = 1 ∨ j % 13 = 12) then -1 else 1 := by
  have h₀ : fixedGaugeBit j < 2 := Nat.mod_lt _ (by decide)
  have h₁ : fixedGaugeBit (j + 1) < 2 := Nat.mod_lt _ (by decide)
  have h : fixedSpinSign j a * fixedSpinSign (j + 1) a =
      if a ≠ .Z ∧ fixedGaugeBit j ≠ fixedGaugeBit (j + 1) then -1 else 1 := by
    have d₀ : fixedGaugeBit j = 0 ∨ fixedGaugeBit j = 1 := by omega
    have d₁ : fixedGaugeBit (j + 1) = 0 ∨ fixedGaugeBit (j + 1) = 1 := by omega
    rcases d₀ with h | h <;> rcases d₁ with h' | h' <;>
      cases a <;> norm_num [fixedSpinSign, h, h']
  simpa only [fixedGaugeBit_change] using h

/-- The fixed physical exchange on a bond is minus one for each axis in the period word. -/
def fixedPhysicalExchange (j : ℕ) (a : PauliAxis) : ℝ :=
  if a ∈ fixedAxes ⟨j % 13, Nat.mod_lt _ (by decide)⟩ then -1 else 0

private def referenceExchangeSlot (r : Fin 13) (a : PauliAxis) : ℝ :=
  if r.val < 2 then
    if a = .Z then -1 else 1
  else if r.val = 2 then
    if a = .Z then -1 else 0
  else if hr : r.val = 12 then
    if a = .X then 1 else 0
  else
    referenceInteriorXYZ.exchange ⟨r.val - 3, by have := r.isLt; omega⟩ a

private theorem fixedPhysicalExchange_slot (r : Fin 13) (a : PauliAxis) :
    (if a ≠ .Z ∧ (r.val = 0 ∨ r.val = 1 ∨ r.val = 12) then -1 else 1) * referenceExchangeSlot r a =
      if a ∈ fixedAxes r then -1 else 0 := by
  fin_cases r <;> cases a <;>
    norm_num [referenceExchangeSlot, fixedAxes, referenceInteriorXYZ, referenceSiteAxis,
      referencePairAxis, bondLeft, bondRight]

theorem referenceUnitXYZ_gauge_exchange {m : ℕ} (e : Fin (referenceChainLength m - 1)) (a : PauliAxis) :
    (fixedSpinSign e.val a * fixedSpinSign (e.val + 1) a) * (referenceUnitXYZ m).exchange e a =
      fixedPhysicalExchange e.val a := by
  rw [fixedSpinSign_product]
  exact fixedPhysicalExchange_slot ⟨e.val % 13, Nat.mod_lt _ (by decide)⟩ a

/-- Set the exchanges to the prescribed word and conjugate the physical single-spin fields. -/
def referenceGaugedXYZ (m : ℕ) (h : Fin (referenceChainLength m) → PauliAxis → ℝ) :
    XYZChain (referenceChainLength m) where
  scalar := 0
  exchange e := fixedPhysicalExchange e.val
  field q a := fixedSpinSign q.val a * h q a

theorem referenceGaugedXYZ_matrix (m : ℕ) (h : Fin (referenceChainLength m) → PauliAxis → ℝ) :
    matrixPullback (fixedSpinGauge (referenceChainLength m))
      (referenceSpinMatrix { referenceUnitXYZ m with field := h }) =
      referenceSpinMatrix (referenceGaugedXYZ m h) := by
  simp only [referenceSpinMatrix, referenceUnitXYZ, referenceGaugedXYZ, Complex.ofReal_zero,
    zero_smul, zero_add, map_add, map_sum, map_smul, fixedSpinGauge_site, fixedSpinGauge_bond, smul_smul]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a _ => ?_
    have h := referenceUnitXYZ_gauge_exchange e a
    rw [mul_comm, ← Complex.ofReal_mul]
    exact congrArg (fun u : ℝ => (u : ℂ) • embedBond e (pauliMat a ⊗ₖ pauliMat a)) h
  · simp only [Complex.ofReal_mul, mul_comm]

theorem fixedSpinSign_z (j : ℕ) : fixedSpinSign j .Z = 1 := by simp [fixedSpinSign]

theorem referenceGaugedXYZ_field_sq (m : ℕ) (h : Fin (referenceChainLength m) → PauliAxis → ℝ)
    (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    ((referenceGaugedXYZ m h).field q a)^2 = (h q a)^2 := by
  change (fixedSpinSign q.val a * h q a)^2 = (h q a)^2
  unfold fixedSpinSign
  split_ifs <;> ring

end

end QMA1D
