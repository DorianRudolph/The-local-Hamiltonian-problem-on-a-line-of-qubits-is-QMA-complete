import QMA1D.ReferenceRationalCounterfields
import QMA1D.ReferenceCanonicalInteraction
import QMA1D.PartIIFieldProgram
import QMA1D.QuantumTestAmplification

/-! The canonical response basis and explicit counterterm solve realize the exact logical energy. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

def referenceCanonicalFields (A : Matrix (Fin 2) (Fin 2) ℂ) : PauliAxis → ℝ :=
  referenceCanonicalFieldSolve (fun a => (corePauliCoordinate a A).re)

def referenceCanonicalFieldScalar (A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ((matrixPullback referenceCanonicalCore
    (∑ a, (referenceCanonicalFields A a : ℂ) • referenceCoreControl a)).trace/2).re -
  (A.trace/2).re

theorem referenceCoreControl_hermitian (a : PauliAxis) : (referenceCoreControl a).IsHermitian := by
  let e := spinBasis 2 3
  let i : Fin 3 := if coreControlRight a then 2 else 0
  have h : referenceCoreControl a=embedSite i (pauliMat a) := by
    change Matrix.reindex e.symm e.symm (Matrix.reindex e e (embedSite i (pauliMat a)))=_
    exact (Matrix.reindex e e).symm_apply_apply _
  rw [h,← liftSite_eq_embedSite]
  exact liftSite_isHermitian i (pauliMat_isHermitian a)

theorem referenceCanonicalFields_exact (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) :
    matrixPullback referenceCanonicalCore (∑ a, (referenceCanonicalFields A a : ℂ) • referenceCoreControl a) =
      A + (referenceCanonicalFieldScalar A : ℂ) • 1 := by
  let M := matrixPullback referenceCanonicalCore
    (∑ a, (referenceCanonicalFields A a : ℂ) • referenceCoreControl a)
  have hM : M.IsHermitian := by
    apply matrixPullback_isHermitian
    rw [Matrix.IsHermitian,Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Matrix.conjTranspose_smul,(referenceCoreControl_hermitian a).eq,Complex.star_def,Complex.conj_ofReal]
  have hField (a : PauliAxis) : corePauliCoordinate a M=corePauliCoordinate a A := by
    have h := referenceCanonicalFieldSolve_exact (fun b => (corePauliCoordinate b A).re) a
    calc
      _ = ((corePauliCoordinate a M).re : ℂ) := (response_core_pauli_real hM a).symm
      _ = ((corePauliCoordinate a A).re : ℂ) := congrArg Complex.ofReal h
      _ = _ := response_core_pauli_real hA a
  have hTrace (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.IsHermitian) :
      (((X.trace/2).re : ℝ) : ℂ)=X.trace/2 := by
    apply response_real_coordinate
    rw [star_div₀,response_trace_coordinate_real hX,star_ofNat]
  change M=A+(((M.trace/2).re-(A.trace/2).re : ℝ) : ℂ) • 1
  rw [Complex.ofReal_sub,hTrace M hM,hTrace A hA]
  calc
    M = (M.trace/2) • 1 + ∑ a, corePauliCoordinate a M • pauliMat a :=
      (response_core_pauli_decomposition M).symm
    _ = (M.trace/2) • 1 + ∑ a, corePauliCoordinate a A • pauliMat a := by simp only [hField]
    _ = ((A.trace/2) • 1 + ∑ a, corePauliCoordinate a A • pauliMat a) +
        (M.trace/2-A.trace/2) • 1 := by module
    _ = _ := by rw [response_core_pauli_decomposition]

def referenceCanonicalControlBound : ℝ :=
  1+∑ a : PauliAxis, ∑ b : PauliAxis, |referenceCanonicalFieldMatrix⁻¹ a b|

theorem referenceCanonicalControlBound_pos : 0<referenceCanonicalControlBound := by
  unfold referenceCanonicalControlBound
  positivity

theorem referenceCanonicalFields_bound (A : Matrix (Fin 2) (Fin 2) ℂ) (a : PauliAxis) :
    |referenceCanonicalFields A a|≤referenceCanonicalControlBound*‖A‖ := by
  let T := referenceCanonicalFieldMatrix⁻¹
  let y (a : PauliAxis) := (corePauliCoordinate a A).re
  change |∑ b, T a b*y b|≤_
  have hS : ∑ b : PauliAxis, |T a b| ≤ referenceCanonicalControlBound := by
    have h := Finset.single_le_sum (f := fun a => ∑ b : PauliAxis, |T a b|)
      (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a)
    unfold referenceCanonicalControlBound
    change _≤1+∑ a, ∑ b, |T a b|
    linarith
  calc
    _ ≤ ∑ b : PauliAxis, |T a b*y b| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun b => T a b*y b)
    _ ≤ ∑ b : PauliAxis, |T a b| * ‖A‖ := by
      apply Finset.sum_le_sum
      intro b _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (response_core_pauli_coordinate_bound A b) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hS (norm_nonneg _)

theorem referenceCanonicalFieldLift_exact {m : ℕ} (i : Fin (m+1))
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.IsHermitian) :
    matrixPullback (referenceCanonicalGroundEncoding m) (referenceCoreFieldLift i (referenceCanonicalFields A)) =
      referenceLogicalFieldLift i A + (referenceCanonicalFieldScalar A : ℂ) • 1 := by
  have hB (b : ReferenceBlock m) :
      (referenceCanonicalGroundBlock b)ᴴ*referenceCanonicalGroundBlock b=1 := by
    cases b
    · exact referenceCanonicalCore_isometry
    · exact referenceMediatorVacuumCode_isometry
  have h := matrixPullback_liftSite referenceCanonicalGroundBlock hB (Sum.inl i)
    (∑ a, (referenceCanonicalFields A a : ℂ) • referenceCoreControl a)
  change matrixPullback (referenceCanonicalGroundEncoding m) (referenceCoreFieldLift i (referenceCanonicalFields A)) =
      referenceLogicalFieldLift i (matrixPullback referenceCanonicalCore
        (∑ a, (referenceCanonicalFields A a : ℂ) • referenceCoreControl a)) at h
  rw [h,referenceCanonicalFields_exact A hA,referenceLogicalField_scalar]

theorem referenceCanonicalSecondOrder_norm_le (x : Fin 6 → ℂ) (hx : responseChartBox (responseRealCoordinates x)) :
    ‖responseCanonicalSecondOrder x‖≤64 := by
  rw [← referenceCanonicalSecondOrder_basis_change,matrixPullback_eq_mul]
  let U := referenceCanonicalPairLogicalChange
  have hU : Uᴴ*U=1 := by
    unfold U referenceCanonicalPairLogicalChange
    rw [Matrix.conjTranspose_reindex,Matrix.reindex_apply,Matrix.reindex_apply,Matrix.submatrix_mul_equiv,
      Matrix.conjTranspose_kronecker,← Matrix.mul_kronecker_mul,referenceCanonicalBasisChange_isometry,
      Matrix.one_kronecker_one,Matrix.submatrix_one_equiv]
  have hN : ‖U‖≤1 :=
    (operatorNorm_eq_l2 U).symm.trans_le (operatorNorm_isometry_le_one U hU)
  have hN' : ‖Uᴴ‖≤1 := (Matrix.l2_opNorm_conjTranspose U).trans_le hN
  change ‖Uᴴ*responseLocalSecondOrder x*U‖≤_
  calc
    _ ≤ ‖Uᴴ*responseLocalSecondOrder x‖*‖U‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Uᴴ*responseLocalSecondOrder x‖ := mul_le_of_le_one_right (norm_nonneg _) hN
    _ ≤ ‖Uᴴ‖*‖responseLocalSecondOrder x‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖responseLocalSecondOrder x‖ := mul_le_of_le_one_left (norm_nonneg _) hN'
    _ ≤ _ := responseLocalSecondOrder_norm_le x hx

def referenceCanonicalSiteTargets {m : ℕ} (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) ℂ)
    (i : Fin (m+1)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (responseChartTargetScale : ℂ) • K i

def referenceCanonicalLeftTarget (x : Fin 6 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -responsePauliLeft (responseCanonicalSecondOrder x)

def referenceCanonicalRightTarget (x : Fin 6 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  -responsePauliRight (responseCanonicalSecondOrder x)

def referenceCanonicalProgramShift {m : ℕ} (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) ℂ)
    (x : Fin m → Fin 6 → ℂ) : ℝ :=
  (∑ i, referenceCanonicalFieldScalar (referenceCanonicalSiteTargets K i)) +
    ∑ e, (referenceCanonicalFieldScalar (referenceCanonicalLeftTarget (x e)) +
      referenceCanonicalFieldScalar (referenceCanonicalRightTarget (x e)) +
      responsePauliScalar (responseCanonicalSecondOrder (x e)))

private theorem canonicalLocalResponse_expansion {m : ℕ} (e : Fin m) (x : Fin 6 → ℂ) (J : Fin 9 → ℝ)
    (hJ : responseQuadratic (responseGramForms responseCanonicalGram) (responseRealCoordinates x) =
      (-responseChartTargetScale) • J) :
    referenceEdgeLogicalLift e (responseCanonicalSecondOrder x) =
      (responsePauliScalar (responseCanonicalSecondOrder x) : ℂ) • 1 +
        referenceLogicalFieldLift e.castSucc (responsePauliLeft (responseCanonicalSecondOrder x)) +
        referenceLogicalFieldLift e.succ (responsePauliRight (responseCanonicalSecondOrder x)) +
        (responseChartTargetScale : ℂ) • ∑ a : Fin 9, (J a : ℂ) • referenceEdgeLogicalLift e
          (responsePauliProduct (responseChartPauliPair a)) := by
  let A := responseCanonicalSecondOrder x
  have hSum :
      (∑ a : Fin 9, ((responsePauliProductCoordinate A (responseChartPauliPair a)).re : ℂ) •
        referenceEdgeLogicalLift e (responsePauliProduct (responseChartPauliPair a))) =
        (responseChartTargetScale : ℂ) • ∑ a : Fin 9, (J a : ℂ) • referenceEdgeLogicalLift e
          (responsePauliProduct (responseChartPauliPair a)) := by
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have h := responseCanonicalSecondOrder_program x J hJ a
    change responsePauliProductCoordinate A (responseChartPauliPair a)=_ at h
    rw [h,Complex.ofReal_re,Complex.ofReal_mul,smul_smul]
  have h := congrArg (referenceEdgeLogicalLift e) (responsePauli_decomposition A (responseCanonicalSecondOrder_hermitian x))
  simpa only [map_add,map_smul,map_sum,referenceEdgeLogicalLift_one,referenceEdgeLogicalLift_left,
    referenceEdgeLogicalLift_right,hSum,referenceLogicalFieldLift] using h

theorem referenceCanonicalProgram_exact {m : ℕ} (J : Fin m → Fin 9 → ℝ)
    (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) ℂ) (hK : ∀ i, (K i).IsHermitian)
    (x : Fin m → Fin 6 → ℂ) (hJ : ∀ e,
      responseQuadratic (responseGramForms responseCanonicalGram) (responseRealCoordinates (x e)) =
        (-responseChartTargetScale) • J e) :
    let V₁ := referenceMediatorPerturbation x
    let V₂ := referenceBlockFieldMatrix (referenceCoreControls
      (fun i => referenceCanonicalFields (referenceCanonicalSiteTargets K i))
      (fun e => referenceCanonicalFields (referenceCanonicalLeftTarget (x e)))
      (fun e => referenceCanonicalFields (referenceCanonicalRightTarget (x e))))
    matrixPullback (referenceCanonicalGroundEncoding m) (V₂ - V₁ * referenceChainReducedResolvent m * V₁) =
      (responseChartTargetScale : ℂ) • referenceLogicalHamiltonian J K +
        (referenceCanonicalProgramShift K x : ℂ) • 1 := by
  let σ : ℂ := responseChartTargetScale
  let W := referenceCanonicalGroundEncoding m
  let F (i : Fin (m+1)) := referenceCoreFieldLift i (referenceCanonicalFields (referenceCanonicalSiteTargets K i))
  let Cₗ (e : Fin m) := referenceCanonicalLeftTarget (x e)
  let Cᵣ (e : Fin m) := referenceCanonicalRightTarget (x e)
  let B (e : Fin m) := referenceCoreFieldLift e.castSucc (referenceCanonicalFields (Cₗ e)) +
    referenceCoreFieldLift e.succ (referenceCanonicalFields (Cᵣ e))
  let T (e : Fin m) : ReferenceLogicalMatrix m :=
    ∑ a : Fin 9, (J e a : ℂ) • referenceEdgeLogicalLift e (responsePauliProduct (responseChartPauliPair a))
  have hNeg (i : Fin (m+1)) (A : Matrix (Fin 2) (Fin 2) ℂ) :
      referenceLogicalFieldLift i (-A) = -(referenceLogicalFieldLift i A) := by
    simpa only [neg_one_smul] using referenceLogicalField_smul i (-1 : ℂ) A
  have hFields (i : Fin (m+1)) :
      matrixPullback W (F i) = σ • referenceLogicalFieldLift i (K i) +
        (referenceCanonicalFieldScalar (referenceCanonicalSiteTargets K i) : ℂ) • 1 := by
    have h := referenceCanonicalFieldLift_exact i (referenceCanonicalSiteTargets K i)
      ((hK i).smul (Complex.conj_ofReal _))
    rw [referenceCanonicalSiteTargets,referenceLogicalField_smul] at h
    exact h
  have hBonds (e : Fin m) :
      matrixPullback W (B e) + referenceEdgeLogicalLift e (responseCanonicalSecondOrder (x e)) =
        σ • T e + ((referenceCanonicalFieldScalar (Cₗ e) + referenceCanonicalFieldScalar (Cᵣ e) +
          responsePauliScalar (responseCanonicalSecondOrder (x e)) : ℝ) : ℂ) • 1 := by
    have hL := referenceCanonicalFieldLift_exact e.castSucc (Cₗ e)
      (responsePauliLeft_isHermitian _).neg
    have hR := referenceCanonicalFieldLift_exact e.succ (Cᵣ e)
      (responsePauliRight_isHermitian _).neg
    dsimp only [B,W]
    rw [map_add,hL,hR,canonicalLocalResponse_expansion e (x e) (J e) (hJ e)]
    dsimp only [Cₗ,Cᵣ,referenceCanonicalLeftTarget,referenceCanonicalRightTarget,σ,T]
    rw [hNeg,hNeg]
    push_cast
    module
  dsimp only
  rw [referenceCoreControls_matrix]
  change matrixPullback W ((∑ i,F i)+(∑ e,B e) -
    referenceMediatorPerturbation x*referenceChainReducedResolvent m*referenceMediatorPerturbation x)=_
  rw [map_sub,map_add,map_sum,map_sum,sub_eq_add_neg,referenceCanonicalMediatorPerturbation_compression x,
    add_assoc,← Finset.sum_add_distrib]
  rw [Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hFields i),
      Finset.sum_congr (s₁ := Finset.univ) rfl (fun e _ => hBonds e)]
  simp only [referenceCanonicalProgramShift,referenceLogicalHamiltonian,Finset.sum_add_distrib,
    ← Finset.smul_sum,← Finset.sum_smul,← Complex.ofReal_sum,Cₗ,Cᵣ,T,σ,Complex.ofReal_add,add_smul,smul_add]
  abel


theorem emin_unitary_pullback_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W A : Matrix ι ι ℂ) (hW : Wᴴ*W=1) :
    Emin (matrixPullback W A)=Emin A := by
  unfold Emin
  congr 1
  ext r
  constructor
  · rintro ⟨v,hv,hr⟩
    refine ⟨W.mulVec v,?_,?_⟩
    · rwa [vecNormSq_in_basis W hW]
    · simpa only [rayleigh_in_basis] using hr
  · rintro ⟨v,hv,hr⟩
    let x := Wᴴ.mulVec v
    have hX : W.mulVec x=v := by
      rw [show W.mulVec x=W.mulVec (Wᴴ.mulVec v) by rfl,Matrix.mulVec_mulVec,
        mul_eq_one_comm.mp hW,Matrix.one_mulVec]
    refine ⟨x,?_ ,?_⟩
    · rwa [← vecNormSq_in_basis W hW x,hX]
    · rwa [rayleigh_in_basis,hX]

def referenceCanonicalProgramBound : ℝ := 2+9*(referenceCanonicalControlBound*192)

theorem referenceCanonicalProgramBound_pos : 0<referenceCanonicalProgramBound := by
  have := referenceCanonicalControlBound_pos
  unfold referenceCanonicalProgramBound
  positivity

def referenceCanonicalProgram {m : ℕ} (J : Fin m → Fin 9 → ℝ)
    (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) ℂ) (hK : ∀ i, (K i).IsHermitian)
    (hKn : ∀ i, ‖K i‖≤3)
    (x : Fin m → Fin 6 → ℂ) (hx : ∀ e, responseChartBox (responseRealCoordinates (x e)))
    (hJ : ∀ e, responseQuadratic (responseGramForms responseCanonicalGram) (responseRealCoordinates (x e)) =
      (-responseChartTargetScale) • J e) :
    PartIIFieldProgram referenceCanonicalProgramBound
      (matrixPullback (referenceCanonicalLogicalChange m)ᴴ (referenceLogicalHamiltonian J K)) := by
  let U := referenceCanonicalLogicalChange m
  let F (i : Fin (m+1)) := referenceCanonicalFields (referenceCanonicalSiteTargets K i)
  let L (e : Fin m) := referenceCanonicalFields (referenceCanonicalLeftTarget (x e))
  let R (e : Fin m) := referenceCanonicalFields (referenceCanonicalRightTarget (x e))
  let B := referenceCanonicalControlBound*192
  have hC := referenceCanonicalControlBound_pos
  have hB : 0≤B := mul_nonneg hC.le (by norm_num)
  have hσ : 0≤responseChartTargetScale := by norm_num [responseChartTargetScale]
  have hσ₁ : responseChartTargetScale≤1 := by norm_num [responseChartTargetScale]
  have hF (i : Fin (m+1)) (a : PauliAxis) : |F i a|≤B := by
    refine (referenceCanonicalFields_bound _ _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [referenceCanonicalSiteTargets,norm_smul,Complex.norm_real,Real.norm_of_nonneg hσ]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ₁).trans ((hKn i).trans (by norm_num))
  have hL (e : Fin m) (a : PauliAxis) : |L e a|≤B := by
    refine (referenceCanonicalFields_bound _ _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [referenceCanonicalLeftTarget,norm_neg]
    exact (responsePauliLeft_norm_le _).trans (by linarith [referenceCanonicalSecondOrder_norm_le (x e) (hx e)])
  have hR (e : Fin m) (a : PauliAxis) : |R e a|≤B := by
    refine (referenceCanonicalFields_bound _ _).trans (mul_le_mul_of_nonneg_left ?_ hC.le)
    rw [referenceCanonicalRightTarget,norm_neg]
    exact (responsePauliRight_norm_le _).trans (by linarith [referenceCanonicalSecondOrder_norm_le (x e) (hx e)])
  refine partIIFieldProgram_of_controls _ x F L R (referenceCanonicalProgramShift K x) hB hx hF hL hR ?_
  have h := referenceCanonicalProgram_exact J K hK x hJ
  dsimp only at h
  rw [referenceCoreControls_matrix,← referenceCanonicalGround_change,← matrixPullback_comp] at h
  have hBack := congrArg (matrixPullback Uᴴ) h
  have hU : Uᴴ*U=1 := referenceCanonicalLogicalChange_isometry m
  have hU' : U*Uᴴ=1 := mul_eq_one_comm.mp hU
  have hOne : matrixPullback Uᴴ (1 : ReferenceLogicalMatrix m)=1 := by
    rw [matrixPullback_eq_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_one,hU']
  have hId (A : ReferenceLogicalMatrix m) : matrixPullback 1 A=A := by
    rw [matrixPullback_eq_mul,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  change matrixPullback Uᴴ (matrixPullback U _) = _ at hBack
  rwa [matrixPullback_comp,hU',hId,map_add,map_smul,map_smul,hOne] at hBack


end
end QMA1D
