import QMA1D.RationalFieldProgram
import QMA1D.PartIIOutputGrid
import QMA1D.ReferenceSourceXYZ

/-! Rational coefficient compilation for the scalarless XYZ reduction. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def partIIComputationTolerance (c₀ δ : ℚ) (m C : ℕ) : ℚ :=
  let ε := partIIProgramScale c₀ δ m
  let bits := partIIOutputGrid c₀ δ m
  1/(2*(2 : ℚ)^bits*(1+|ε|+ε^2)*(m+1 : ℚ)*(C+1 : ℚ))

def partIIComputationBits (c₀ δ : ℚ) (m C p₀ : ℕ) : ℕ :=
  sufficientDyadicBits p₀ (partIIComputationTolerance c₀ δ m C)

def partIIComputedCoefficients {m : ℕ} (c₀ δ : ℚ) (C p₀ : ℕ)
    (J : Fin m → Fin 9 → ℚ) (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) GaussianRat) :
    ReferenceRationalFields m × ℚ :=
  let p := partIIComputationBits c₀ δ m C p₀
  let ε := partIIProgramScale c₀ δ m
  let P := referenceRationalProgram p J K
  (referenceOutputFieldsRat m ε P.drive P.controls,ε^2*P.shift-referenceUnitShiftRat m p)

noncomputable section

theorem partIIComputationBits_error (c₀ δ : ℚ) (m C p₀ : ℕ) :
    let p := partIIComputationBits c₀ δ m C p₀
    let ε := (partIIProgramScale c₀ δ m : ℝ)
    let bits := partIIOutputGrid c₀ δ m
    p₀≤p ∧ (1+|ε|+ε^2)*(m+1 : ℝ)*(C+1 : ℝ)/(2 : ℝ)^p≤1/(2*(2 : ℝ)^bits) := by
  intro p ε bits
  let A : ℝ := (1+|ε|+ε^2)*(m+1 : ℝ)*(C+1 : ℝ)
  have hA : 0<A := by dsimp only [A]; positivity
  have hT : 0<partIIComputationTolerance c₀ δ m C := by unfold partIIComputationTolerance; positivity
  have h := (Rat.cast_le (K := ℝ)).mpr (sufficientDyadicBits_mesh p₀ hT)
  have hGrid : 1/(2 : ℝ)^p≤1/(2*(2 : ℝ)^bits*A) := by
    change ((1/(2 : ℚ)^p : ℚ) : ℝ)≤(partIIComputationTolerance c₀ δ m C : ℝ) at h
    simp only [Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_mul,Rat.cast_add,Rat.cast_one,Rat.cast_abs,
      Rat.cast_natCast,partIIComputationTolerance] at h
    refine h.trans_eq ?_
    change (1:ℝ)/(2*2^bits*(1+|ε|+ε^2)*(m+1)*(C+1))=1/(2*2^bits*A)
    unfold A
    ring
  refine ⟨sufficientDyadicBits_ge _ _,?_⟩
  calc
    _ = A*(1/(2 : ℝ)^p) := by change A/(2 : ℝ)^p=_; ring
    _ ≤ A*(1/(2*(2 : ℝ)^bits*A)) := mul_le_mul_of_nonneg_left hGrid hA.le
    _ = _ := by field_simp [hA.ne']

private theorem fieldSign_abs_one (j : ℕ) (a : PauliAxis) : |fixedSpinSign j a|=1 := by
  unfold fixedSpinSign
  split <;> norm_num

theorem partIIComputedField_error {m : ℕ} (ε : ℚ) (Q : ReferenceRationalProgram m)
    (D C : ReferencePhysicalFields m) {b : ℝ}
    (hD : ∀ q a, |(Q.drive q a : ℝ)-D q a|≤b)
    (hC : ∀ q a, |(Q.controls q a : ℝ)-C q a|≤b)
    (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    |(referenceOutputFieldsRat m ε Q.drive Q.controls q a : ℝ)-
      (referenceOutputXYZ m ((ε : ℝ) • D+(ε : ℝ)^2 • C)).field q a|≤(|(ε : ℝ)|+(ε : ℝ)^2)*b := by
  rw [referenceOutputFieldsRat_exact]
  simp only [referenceOutputXYZ,referenceGaugedXYZ,Pi.add_apply,Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul,
    fieldSign_abs_one,one_mul]
  rw [show (referenceUnitXYZ m).field q a+((ε : ℝ)*(Q.drive q a : ℝ)+(ε : ℝ)^2*(Q.controls q a : ℝ))-
    ((referenceUnitXYZ m).field q a+((ε : ℝ)*D q a+(ε : ℝ)^2*C q a))=
      (ε : ℝ)*((Q.drive q a : ℝ)-D q a)+(ε : ℝ)^2*((Q.controls q a : ℝ)-C q a) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg (ε : ℝ)),add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (hD q a) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (hC q a) (sq_nonneg _))

theorem partIIComputedProgram_rounding_error {m : ℕ} (c₀ δ : ℚ) (C p₀ : ℕ)
    (Q : ReferenceRationalProgram m) {M : ℝ} {K : ReferenceLogicalMatrix m} (P : PartIIFieldProgram M K) :
    let p := partIIComputationBits c₀ δ m C p₀
    let ε := partIIProgramScale c₀ δ m
    let E := (C : ℝ)*(m+1 : ℝ)/(2 : ℝ)^p
    (∀ q a, |(Q.drive q a : ℝ)-P.drive q a|≤E) → (∀ q a, |(Q.controls q a : ℝ)-P.controls q a|≤E) →
    |(Q.shift : ℝ)-P.shift|≤E →
    (∀ q a, |(referenceOutputFieldsRat m ε Q.drive Q.controls q a : ℝ)-
      (referenceOutputXYZ m ((ε : ℝ) • P.drive+(ε : ℝ)^2 • P.controls)).field q a|≤1/(2*(2 : ℝ)^partIIOutputGrid c₀ δ m)) ∧
    |((ε^2*Q.shift-referenceUnitShiftRat m p : ℚ) : ℝ)-((ε : ℝ)^2*P.shift-referenceUnitShift m)|≤
      1/(2*(2 : ℝ)^partIIOutputGrid c₀ δ m) := by
  intro p ε E hDrive hControls hShift
  obtain ⟨_,hMesh⟩ := partIIComputationBits_error c₀ δ m C p₀
  have hC : 0≤(C : ℝ) := Nat.cast_nonneg _
  have hm : 0≤(m+1 : ℝ) := by positivity
  constructor
  · intro q a
    refine (partIIComputedField_error ε Q _ _ hDrive hControls q a).trans (le_trans ?_ hMesh)
    calc
      _ = ((|(ε : ℝ)|+(ε : ℝ)^2)*(m+1 : ℝ)*(C : ℝ))/(2 : ℝ)^p := by unfold E; ring
      _ ≤ _ := by gcongr <;> linarith only [abs_nonneg (ε : ℝ),sq_nonneg (ε : ℝ),hC]
  · simp only [Rat.cast_sub,Rat.cast_mul,Rat.cast_pow]
    rw [show (ε : ℝ)^2*(Q.shift : ℝ)-(referenceUnitShiftRat m p : ℝ)-((ε : ℝ)^2*P.shift-referenceUnitShift m)=
      (ε : ℝ)^2*((Q.shift : ℝ)-P.shift)+(referenceUnitShift m-(referenceUnitShiftRat m p : ℝ)) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg (sq_nonneg (ε : ℝ)),abs_sub_comm (referenceUnitShift m)]
    refine (add_le_add (mul_le_mul_of_nonneg_left hShift (sq_nonneg _)) (referenceUnitShiftRat_error m p)).trans ?_
    refine le_trans ?_ hMesh
    calc
      _ = ((ε : ℝ)^2*(C : ℝ)+1)*((m+1 : ℝ)/(2 : ℝ)^p) := by unfold E; ring
      _ ≤ (1+|(ε : ℝ)|+(ε : ℝ)^2)*((C : ℝ)+1)*((m+1 : ℝ)/(2 : ℝ)^p) := by
        refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hm (by positivity))
        nlinarith only [hC,abs_nonneg (ε : ℝ),sq_nonneg (ε : ℝ),mul_nonneg hC (abs_nonneg (ε : ℝ))]
      _ = _ := by ring

/-- Both the field mesh and the precision used by the intermediate rational calculations are
computed from the rational input gap and fixed calibration constants. -/
theorem partIIComputedCoefficients_output :
    ∃ (c₀ : ℚ) (C p₀ : ℕ), 0<c₀ ∧ ∀ {m : ℕ} {δ : ℚ}, 0<δ → δ≤1 →
      ∀ (J : Fin m → Fin 9 → ℚ) (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) GaussianRat),
        (∀ e, ‖fun a => (J e a : ℝ)‖≤1) →
        (∀ i, ((K i).map gaussianRatComplex).IsHermitian ∧ ‖(K i).map gaussianRatComplex‖≤3) →
        let T := referenceLogicalHamiltonian (fun e a => (J e a : ℝ)) (fun i => (K i).map gaussianRatComplex)
        let bits := partIIOutputGrid c₀ δ m
        let Q := partIIComputedCoefficients c₀ δ C p₀ J K
        PartIIOutputSpec (Emin T) ((partIIEnergyScale c₀ : ℝ)*(δ : ℝ)^2/(m+1 : ℝ)^6) (δ : ℝ)
          (partIIRationalRoundedXYZ m bits Q.1) (roundNearestDyadicRat bits Q.2) := by
  obtain ⟨c₀,hc₀,hOut⟩ := partII_roundRationalApproximations_explicit referenceCanonicalProgramBound
    referenceCanonicalProgramBound_pos
  obtain ⟨B,p₀,hB,hP⟩ := referenceRationalProgram_error
  let C := ⌈B⌉₊
  have hBC : B≤(C : ℝ) := Nat.le_ceil B
  refine ⟨c₀,C,p₀,hc₀,?_⟩
  intro m δ hD hD₁ J K hJ hK T bits Q
  let p := partIIComputationBits c₀ δ m C p₀
  let ε := partIIProgramScale c₀ δ m
  let S := referenceRationalProgram p J K
  let A := referenceCanonicalLogicalChange m
  obtain ⟨hp,_⟩ := partIIComputationBits_error c₀ δ m C p₀
  obtain ⟨P,hDrive,hControls,hShift⟩ := hP p hp J K hJ hK
  have hTarget : Emin (matrixPullback Aᴴ T)=Emin T := by
    have hIso : Aᴴ*A=1 := referenceCanonicalLogicalChange_isometry m
    have hIso' : (Aᴴ)ᴴ*Aᴴ=1 := by rw [Matrix.conjTranspose_conjTranspose]; exact mul_eq_one_comm.mp hIso
    exact emin_unitary_pullback_fintype Aᴴ T hIso'
  rw [← hTarget]
  have hCE : B*(m+1 : ℝ)/(2 : ℝ)^p≤(C : ℝ)*(m+1 : ℝ)/(2 : ℝ)^p := by gcongr
  obtain ⟨hF,hS⟩ := partIIComputedProgram_rounding_error c₀ δ C p₀ S P
    (fun q a => (hDrive q a).trans hCE) (fun q a => (hControls q a).trans hCE) (hShift.trans hCE)
  exact hOut hD hD₁ P Q.1 Q.2 hF hS

end
end QMA1D
