import QMA1D.Step3_MedChain
import QMA1D.MatrixOperatorNorm

/-! Physical fields and boundary bonds for the mediator sectors of AI-12. -/

namespace QMA1D

open Matrix Complex
open scoped Kronecker Matrix.Norms.L2Operator

private abbrev AuxPhysicalIndex := Fin (2 ^ 63)
private abbrev MedPhysicalIndex := Fin (2 ^ medD)
private abbrev AuxLevel := Fin 64
private abbrev MedLevel := Fin (medD + 1)

attribute [local irreducible] W_aux centralLadder centralTerminalCorrection

private noncomputable abbrev auxCode : Isometry (2 ^ 63) 64 := W_aux auxWeights auxWeights_pos
private noncomputable abbrev medCode : Isometry (2 ^ medD) (medD + 1) := W_aux medWeights medWeights_spec.1

theorem matrixPullback_eq_compress {D d : ℕ} (W : Isometry D d)
    (A : Matrix (Fin D) (Fin D) ℂ) : matrixPullback W.mat A = compress W A := rfl

theorem matrixPullback_eq_mul {ι κ : Type*} [Fintype ι]
    (W : Matrix ι κ ℂ) (A : Matrix ι ι ℂ) : matrixPullback W A = Wᴴ * A * W := rfl

/-- The two auxiliary labels come first and identify the mediator sector. -/
noncomputable def mediatorClusterEncoding :
    Matrix ((AuxPhysicalIndex × AuxPhysicalIndex) × MedPhysicalIndex)
      ((AuxLevel × AuxLevel) × MedLevel) ℂ :=
  (auxCode.mat ⊗ₖ auxCode.mat) ⊗ₖ medCode.mat

theorem mediatorClusterEncoding_isometry :
    mediatorClusterEncodingᴴ * mediatorClusterEncoding = 1 := by
  rw [mediatorClusterEncoding, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, auxCode.is_iso, medCode.is_iso,
    Matrix.one_kronecker_one, Matrix.one_kronecker_one]

/-- The observable (2I+Z) at the far end of an auxiliary. -/
noncomputable def auxFarAddressOperator : Matrix AuxPhysicalIndex AuxPhysicalIndex ℂ :=
  (2 : ℂ) • 1 + physicalQubitOperator (Fin.last 62) pauliZ

private theorem auxFarAddressOperator_eq :
    auxFarAddressOperator = (3 : ℂ) • 1 - (2 : ℂ) • physicalAuxNumber (Fin.last 62) := by
  rw [auxFarAddressOperator, physicalAuxNumber, qubitNumber_eq, map_smul, map_sub,
    physicalQubitOperator_one, smul_smul, show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]
  have h : (3 : ℂ) • (1 : Matrix AuxPhysicalIndex AuxPhysicalIndex ℂ) = (2 : ℂ) • 1 + 1 := by
    calc
      _ = ((2 : ℂ) + 1) • (1 : Matrix AuxPhysicalIndex AuxPhysicalIndex ℂ) := by norm_num
      _ = _ := by rw [add_smul, one_smul]
  rw [h]
  abel

/-- The physical address observable gives the diagonal used in the mediator drive. -/
theorem auxFarAddressOperator_compression :
    compress auxCode auxFarAddressOperator = Matrix.diagonal (fun k : AuxLevel => (addrA k : ℂ)) := by
  have hN : matrixPullback auxCode.mat (physicalAuxNumber (Fin.last 62)) =
      Matrix.diagonal (fun k : AuxLevel => (auxFarProb k : ℂ)) := by
    rw [matrixPullback_eq_compress auxCode]
    exact auxFarNumber_compression
  rw [← matrixPullback_eq_compress auxCode]
  rw [auxFarAddressOperator_eq, map_sub, map_smul, matrixPullback_isometry_one, map_smul, hN]
  ext i j
  by_cases hij : i = j
  · subst j
    simp [addrA, Complex.ofReal_sub, Complex.ofReal_mul]
  · simp [hij]

/-- Exactly the two facing endpoint couplings and the longitudinal fields
on the three blocks. Matrices are indexed in auxiliary-auxiliary-mediator order. -/
noncomputable def mediatorClusterOperator (τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)) :
    Matrix ((AuxPhysicalIndex × AuxPhysicalIndex) × MedPhysicalIndex)
      ((AuxPhysicalIndex × AuxPhysicalIndex) × MedPhysicalIndex) ℂ :=
  ((auxLongitudinalFields left.1 left.2 ⊗ₖ (1 : Matrix AuxPhysicalIndex AuxPhysicalIndex ℂ))
      ⊗ₖ (1 : Matrix MedPhysicalIndex MedPhysicalIndex ℂ)) +
    (((1 : Matrix AuxPhysicalIndex AuxPhysicalIndex ℂ) ⊗ₖ auxLongitudinalFields right.1 right.2)
      ⊗ₖ (1 : Matrix MedPhysicalIndex MedPhysicalIndex ℂ)) +
    (((1 : Matrix AuxPhysicalIndex AuxPhysicalIndex ℂ) ⊗ₖ (1 : Matrix AuxPhysicalIndex AuxPhysicalIndex ℂ))
      ⊗ₖ auxLongitudinalFields center.1 center.2) +
    (τ : ℂ) • ((auxFarAddressOperator ⊗ₖ (1 : Matrix AuxPhysicalIndex AuxPhysicalIndex ℂ))
      ⊗ₖ physicalQubitOperator ⟨0, by decide⟩ pauliX) +
    ((τ * betaSep : ℝ) : ℂ) • (((1 : Matrix AuxPhysicalIndex AuxPhysicalIndex ℂ) ⊗ₖ auxFarAddressOperator)
      ⊗ₖ physicalQubitOperator ⟨medD - 1, by decide⟩ pauliY)


theorem auxLongitudinalFields_scale {q : ℕ} (a : ℝ) (c : ℝ × (Fin q → ℝ)) :
    auxLongitudinalFields (a • c).1 (a • c).2 = (a : ℂ) • auxLongitudinalFields c.1 c.2 := by
  change auxLongitudinalFields (a * c.1) (fun j => a * c.2 j) = _
  simp only [auxLongitudinalFields, Complex.ofReal_mul, smul_add, Finset.smul_sum, smul_smul]

theorem physicalQubitOperator_isHermitian {q : ℕ} (p : Fin q) {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) : (physicalQubitOperator p A).IsHermitian := by
  rw [Matrix.IsHermitian, ← physicalQubitOperator_adjoint, hA.eq]

theorem auxLongitudinalFields_isHermitian {q : ℕ} (c₀ : ℝ) (c : Fin q → ℝ) :
    (auxLongitudinalFields c₀ c).IsHermitian := by
  unfold auxLongitudinalFields
  apply (Matrix.isHermitian_one.smul (Complex.conj_ofReal c₀)).add
  apply isSelfAdjoint_sum
  intro p _
  have hNumber : qubitNumber.IsHermitian := by
    rw [qubitNumber_eq]
    exact (Matrix.isHermitian_one.sub pauliZ_hermitian).smul (by simp)
  exact (physicalQubitOperator_isHermitian p hNumber).smul (Complex.conj_ofReal (c p))

private theorem hermitian_kronecker {ι κ : Type*} {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA.eq, hB.eq]

set_option maxRecDepth 8192 in
set_option exponentiation.threshold 8192 in
theorem mediatorClusterOperator_isHermitian (τ : ℝ)
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)) :
    (mediatorClusterOperator τ left right center).IsHermitian := by
  have hAux : auxFarAddressOperator.IsHermitian :=
    (Matrix.isHermitian_one.smul (by simp)).add (physicalQubitOperator_isHermitian _ pauliZ_hermitian)
  unfold mediatorClusterOperator
  apply Matrix.IsHermitian.add
  · apply Matrix.IsHermitian.add
    · exact ((hermitian_kronecker (hermitian_kronecker
          (auxLongitudinalFields_isHermitian left.1 left.2) Matrix.isHermitian_one) Matrix.isHermitian_one).add
        (hermitian_kronecker (hermitian_kronecker Matrix.isHermitian_one
          (auxLongitudinalFields_isHermitian right.1 right.2)) Matrix.isHermitian_one)).add
        (hermitian_kronecker (hermitian_kronecker Matrix.isHermitian_one Matrix.isHermitian_one)
          (auxLongitudinalFields_isHermitian center.1 center.2))
    · exact (hermitian_kronecker (hermitian_kronecker hAux Matrix.isHermitian_one)
        (physicalQubitOperator_isHermitian _ pauliX_hermitian)).smul (Complex.conj_ofReal τ)
  · exact (hermitian_kronecker (hermitian_kronecker Matrix.isHermitian_one hAux)
      (physicalQubitOperator_isHermitian _ pauliY_hermitian)).smul (Complex.conj_ofReal _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
set_option exponentiation.threshold 8192 in
theorem mediatorClusterOperator_scaled_norm_bound
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)) :
    ∃ B > (0 : ℝ), ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
      opNorm (mediatorClusterOperator τ (τ ^ 2 • left) (τ ^ 2 • right) center) ≤ B := by
  have hcont : Continuous fun τ : ℝ =>
      mediatorClusterOperator τ (τ ^ 2 • left) (τ ^ 2 • right) center := by
    simp only [mediatorClusterOperator, auxLongitudinalFields_scale, Matrix.smul_kronecker,
      Matrix.kronecker_smul]
    fun_prop
  have hNorm : Continuous fun τ : ℝ =>
      opNorm (mediatorClusterOperator τ (τ ^ 2 • left) (τ ^ 2 • right) center) := by
    simp_rw [operatorNorm_eq_l2]
    exact hcont.norm
  have hCompact := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hNorm
  obtain ⟨B, hB⟩ := hCompact.bddAbove
  exact ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _),
    fun τ hτ hτ₁ => (hB ⟨τ, ⟨hτ, hτ₁⟩, rfl⟩).trans (le_max_right _ _)⟩

private theorem medFirstX_compression :
    matrixPullback medCode.mat (physicalQubitOperator ⟨0, by decide⟩ pauliX) =
      centralOccupationLadder medD (centralLadder medD) +
        (centralOccupationLadder medD (centralLadder medD))ᴴ := by
  rw [mediatorOccupationLadder_eq, matrixPullback_eq_compress medCode]
  exact auxPauliX_compression medWeights medWeights_spec.1 ⟨0, by decide⟩

private theorem medLastY_compression :
    matrixPullback medCode.mat (physicalQubitOperator ⟨medD - 1, by decide⟩ pauliY) =
      (-I : ℂ) • centralOccupationLadder medD (centralLadder medD) +
        I • (centralOccupationLadder medD (centralLadder medD))ᴴ := by
  rw [mediatorOccupationLadder_eq, ← medLadder_last, matrixPullback_eq_compress medCode]
  exact auxPauliY_compression medWeights medWeights_spec.1 ⟨medD - 1, by decide⟩

private theorem auxLongitudinalFields_scaled_compression (a : ℝ) (c : ℝ × (Fin 63 → ℝ))
    (d : Fin 64 → ℝ)
    (hc : matrixPullback auxCode.mat (auxLongitudinalFields c.1 c.2) =
      Matrix.diagonal (fun k => (d k : ℂ))) :
    matrixPullback auxCode.mat (auxLongitudinalFields (a • c).1 (a • c).2) =
      Matrix.diagonal (fun k => ((a * d k : ℝ) : ℂ)) := by
  rw [auxLongitudinalFields_scale, map_smul, hc, ← Matrix.diagonal_smul]
  congr 1
  funext k
  exact (Complex.ofReal_mul a (d k)).symm

/-- Fixed field vectors realize the physical mediator sectors for every drive. -/
theorem mediatorCluster_sector_compression_of_fields
    (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ))
    (hl : compress auxCode (auxLongitudinalFields left.1 left.2) =
      Matrix.diagonal (fun k : AuxLevel => ((addrA k ^ 2 : ℝ) : ℂ)))
    (hr : compress auxCode (auxLongitudinalFields right.1 right.2) =
      Matrix.diagonal (fun k : AuxLevel => (((betaSep * addrA k) ^ 2 : ℝ) : ℂ)))
    (hm : compress medCode (auxLongitudinalFields center.1 center.2) =
      (centralOccupationLadder medD (centralLadder medD))ᴴ *
        centralOccupationLadder medD (centralLadder medD) +
        Matrix.diagonal (fun k => if k=Fin.last medD then (centralTerminalCorrection medD : ℂ) else 0))
    (τ : ℝ) :
    mediatorClusterEncodingᴴ * mediatorClusterOperator τ (τ ^ 2 • left) (τ ^ 2 • right) center *
      mediatorClusterEncoding =
      Matrix.of (fun i j : (AuxLevel × AuxLevel) × MedLevel =>
        if i.1 = j.1 then
          centralPhysical medD (centralLadder medD) (mediatorDrive τ (finProdFinEquiv i.1))
            (centralTerminalCorrection medD) i.2 j.2
        else 0) := by
  let a (k : AuxLevel) := τ * addrA k
  let b (l : AuxLevel) := τ * betaSep * addrA l
  rw [← matrixPullback_eq_compress auxCode] at hl hr
  rw [← matrixPullback_eq_compress medCode] at hm
  have hlτ := auxLongitudinalFields_scaled_compression (τ ^ 2) left _ hl
  have hrτ := auxLongitudinalFields_scaled_compression (τ ^ 2) right _ hr
  have hA : matrixPullback auxCode.mat auxFarAddressOperator =
      Matrix.diagonal (fun k : AuxLevel => (addrA k : ℂ)) := by
    rw [matrixPullback_eq_compress auxCode]
    exact auxFarAddressOperator_compression
  rw [← matrixPullback_eq_mul]
  simp only [mediatorClusterOperator, mediatorClusterEncoding, map_add, map_smul,
    matrixPullback_kronecker, matrixPullback_isometry_one, hlτ, hrτ, hm, hA, medFirstX_compression,
    medLastY_compression]
  apply Matrix.ext
  rintro ⟨⟨k, l⟩, i⟩ ⟨⟨k', l'⟩, j⟩
  by_cases hk : k = k'
  · subst k'
    by_cases hL : l = l'
    · subst l'
      have hdrive : mediatorDrive τ (finProdFinEquiv (k, l)) = (a k : ℂ) + I * (b l : ℂ) := by
        simp only [mediatorDrive, Equiv.symm_apply_apply, a, b]
        push_cast
        ring
      simp only [Matrix.of_apply]
      rw [hdrive, centralPhysical_eq_driveTerms]
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply, Matrix.diagonal_apply_eq,
        Matrix.one_apply_eq, one_mul, mul_one, smul_eq_mul, a, b]
      push_cast
      ring
    · simp [Matrix.diagonal_apply, Matrix.one_apply, hL]
  · simp [Matrix.diagonal_apply, Matrix.one_apply, hk]

set_option maxHeartbeats 1000000 in
theorem mediatorCluster_sector_compression_uniform :
    ∃ (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)), ∀ τ : ℝ,
      mediatorClusterEncodingᴴ * mediatorClusterOperator τ (τ ^ 2 • left) (τ ^ 2 • right) center *
        mediatorClusterEncoding =
        Matrix.of (fun i j : (AuxLevel × AuxLevel) × MedLevel =>
          if i.1 = j.1 then
            centralPhysical medD (centralLadder medD) (mediatorDrive τ (finProdFinEquiv i.1))
              (centralTerminalCorrection medD) i.2 j.2
          else 0) := by
  obtain ⟨l₀, lc, hl⟩ := W_aux_diagonal_lift (q := 63) (by decide) auxWeights auxWeights_pos auxWeights_inj
    (fun k => addrA k ^ 2)
  obtain ⟨r₀, rc, hr⟩ := W_aux_diagonal_lift (q := 63) (by decide) auxWeights auxWeights_pos auxWeights_inj
    (fun l => (betaSep * addrA l) ^ 2)
  obtain ⟨m₀, mc, hm⟩ := mediatorSquare_lift
  refine ⟨⟨l₀, lc⟩, ⟨r₀, rc⟩, ⟨m₀, mc⟩, fun τ => ?_⟩
  exact mediatorCluster_sector_compression_of_fields (l₀,lc) (r₀,rc) (m₀,mc) hl hr hm τ

/-- The two physical boundary couplings with their longitudinal fields compress to the sector squares. -/
theorem mediatorCluster_sector_compression (τ : ℝ) :
    ∃ (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)),
      mediatorClusterEncodingᴴ * mediatorClusterOperator τ left right center * mediatorClusterEncoding =
        Matrix.of (fun i j : (AuxLevel × AuxLevel) × MedLevel =>
          if i.1 = j.1 then
            centralPhysical medD (centralLadder medD) (mediatorDrive τ (finProdFinEquiv i.1))
              (centralTerminalCorrection medD) i.2 j.2
          else 0) := by
  obtain ⟨left, right, center, h⟩ := mediatorCluster_sector_compression_uniform
  exact ⟨τ ^ 2 • left, τ ^ 2 • right, center, h τ⟩

end QMA1D
