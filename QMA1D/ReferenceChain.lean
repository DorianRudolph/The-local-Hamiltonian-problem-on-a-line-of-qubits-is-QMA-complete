import QMA1D.CoreGroundSpace
import QMA1D.ReferenceMediatorGap

/-! The reference Hamiltonian on alternating three-qubit cores and ten-qubit mediators. -/

namespace QMA1D

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

/-- A chain with `m` mediators has `m + 1` cores. -/
abbrev ReferenceBlock (m : ℕ) := Fin (m + 1) ⊕ Fin m

/-- The qubit positions within a core or a mediator. -/
abbrev referenceBlockLength {m : ℕ} : ReferenceBlock m → ℕ
  | .inl _ => 3
  | .inr _ => 10

abbrev ReferenceBlockState {m : ℕ} (b : ReferenceBlock m) :=
  SpinConfig 2 (referenceBlockLength b)

abbrev ReferenceChainState (m : ℕ) := ∀ b : ReferenceBlock m, ReferenceBlockState b

/-- The core Hamiltonian with its exact ground energy subtracted. -/
def referenceShiftedCore : Matrix (SpinConfig 2 3) (SpinConfig 2 3) ℂ :=
  (physicalCoreXYZ.toMatrix - (coreGroundLevel : ℂ) • 1).submatrix (spinBasis 2 3) (spinBasis 2 3)

/-- The projector onto the physical core's two-dimensional ground space. -/
def referenceCoreProjector : Matrix (SpinConfig 2 3) (SpinConfig 2 3) ℂ :=
  coreGroundCode.proj.submatrix (spinBasis 2 3) (spinBasis 2 3)

private theorem referenceCoreProjector_hermitian : referenceCoreProjector.IsHermitian :=
  (Matrix.isHermitian_mul_conjTranspose_self coreGroundCode.mat).submatrix _

private theorem referenceCoreProjector_sq : referenceCoreProjector * referenceCoreProjector =
    referenceCoreProjector := by
  rw [referenceCoreProjector, Matrix.submatrix_mul_equiv]
  unfold Isometry.proj
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc coreGroundCode.matᴴ, coreGroundCode.is_iso, Matrix.one_mul]

private theorem referenceShiftedCore_mul_projector : referenceShiftedCore * referenceCoreProjector = 0 := by
  rw [referenceShiftedCore, referenceCoreProjector, Matrix.submatrix_mul_equiv, Isometry.proj,
    ← Matrix.mul_assoc, coreGroundCode_annihilated, Matrix.zero_mul]
  rfl

private theorem referenceCoreProjector_trace : referenceCoreProjector.trace = 2 := by
  calc
    _ = coreGroundCode.proj.trace := by
      exact Fintype.sum_equiv (spinBasis 2 3) _ _ (fun _ => rfl)
    _ = _ := by
      rw [Isometry.proj, Matrix.trace_mul_comm, coreGroundCode.is_iso, Matrix.trace_one]
      norm_num

/-- A uniform lower bound for the energy above the ground space of the reference chain. -/
def referenceChainGap : ℝ := 5 / 64

theorem referenceChainGap_gt : (1 / 16 : ℝ) < referenceChainGap := by norm_num [referenceChainGap]

private theorem referenceChainGap_pos : 0 < referenceChainGap := by norm_num [referenceChainGap]

private theorem referenceShiftedCore_gap :
    (referenceShiftedCore - (referenceChainGap : ℂ) • (1 - referenceCoreProjector)).PosSemidef := by
  let W := coreGroundCode
  have hP : W.proj.IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _
  have hP2 : W.proj * W.proj = W.proj := by
    unfold Isometry.proj
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc W.matᴴ, W.is_iso, Matrix.one_mul]
  have hQ := projector_complement_posSemidef W.proj hP hP2
  have h := physicalCore_groundGap.add
    (hQ.smul (show 0 ≤ (2 : ℝ) - referenceChainGap by norm_num [referenceChainGap]))
  have hEq :
      (physicalCoreXYZ.toMatrix - (coreGroundLevel : ℂ) • 1 - (2 : ℂ) • W.perpProj) +
        ((2 : ℝ) - referenceChainGap) • (1 - W.proj) =
      physicalCoreXYZ.toMatrix - (coreGroundLevel : ℂ) • 1 -
        (referenceChainGap : ℂ) • (1 - W.proj) := by
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    simp only [Isometry.perpProj]
    module
  change (_ - _ - (2 : ℂ) • W.perpProj + _ • (1 - W.proj)).PosSemidef at h
  rw [hEq] at h
  have hsub := h.submatrix (spinBasis 2 3)
  change ((physicalCoreXYZ.toMatrix - (coreGroundLevel : ℂ) • 1 -
    (referenceChainGap : ℂ) • (1 - W.proj)).submatrix (spinBasis 2 3) (spinBasis 2 3)).PosSemidef at hsub
  change (referenceShiftedCore - (referenceChainGap : ℂ) •
    ((1 : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ).submatrix (spinBasis 2 3) (spinBasis 2 3) -
      referenceCoreProjector)).PosSemidef at hsub
  rwa [Matrix.submatrix_one_equiv] at hsub

/-- The disjoint core and interior mediator terms. -/
def referenceBlockHamiltonian {m : ℕ} (b : ReferenceBlock m) :
    Matrix (ReferenceBlockState b) (ReferenceBlockState b) ℂ :=
  match b with
  | .inl _ => referenceShiftedCore
  | .inr _ => referenceMediatorE

/-- The ground projector of each disjoint core or mediator. -/
def referenceBlockProjector {m : ℕ} (b : ReferenceBlock m) :
    Matrix (ReferenceBlockState b) (ReferenceBlockState b) ℂ :=
  match b with
  | .inl _ => referenceCoreProjector
  | .inr _ => referenceMediatorVacuum

private theorem referenceBlockProjector_hermitian {m : ℕ} (b : ReferenceBlock m) :
    (referenceBlockProjector b).IsHermitian := by
  cases b
  · exact referenceCoreProjector_hermitian
  · change referenceMediatorVacuum.IsHermitian
    rw [← referenceMediatorVacuum_adjoint_mul]
    exact Matrix.isHermitian_conjTranspose_mul_self _

private theorem referenceBlockProjector_sq {m : ℕ} (b : ReferenceBlock m) :
    referenceBlockProjector b * referenceBlockProjector b = referenceBlockProjector b := by
  cases b with
  | inl _ => exact referenceCoreProjector_sq
  | inr e =>
      simpa only [(referenceBlockProjector_hermitian (.inr e)).eq] using
        (show (referenceBlockProjector (.inr e))ᴴ * referenceBlockProjector (.inr e) =
          referenceBlockProjector (.inr e) from referenceMediatorVacuum_adjoint_mul)

private theorem referenceBlockHamiltonian_mul_projector {m : ℕ} (b : ReferenceBlock m) :
    referenceBlockHamiltonian b * referenceBlockProjector b = 0 := by
  cases b
  · exact referenceShiftedCore_mul_projector
  · exact referenceMediatorE_annihilates_vacuum

private theorem referenceBlockHamiltonian_gap {m : ℕ} (b : ReferenceBlock m) :
    (referenceBlockHamiltonian b - (referenceChainGap : ℂ) • (1 - referenceBlockProjector b)).PosSemidef := by
  cases b
  · exact referenceShiftedCore_gap
  · have h (A : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ) :
        referenceChainGap • A = (referenceChainGap : ℂ) • A := by
      ext x y
      exact Complex.real_smul
    change (referenceMediatorE - (referenceChainGap : ℂ) • (1 - referenceMediatorVacuum)).PosSemidef
    rw [← h]
    exact referenceMediatorE_gap

/-- The adjacent core on the indicated side of a mediator. -/
def referenceNeighborCore {m : ℕ} (e : Fin m) (right : Bool) : Fin (m + 1) :=
  if right then e.succ else e.castSucc

def referenceContactAxis (right : Bool) : PauliAxis := if right then .X else .Z

def referenceContactCoreSite (right : Bool) : Fin 3 := if right then 0 else 2

def referenceContactMediatorSite (right : Bool) : Fin 10 := if right then 9 else 0

def referenceContactCoreProjector (right : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  referenceAxisProjector (referenceContactAxis right) (!right)

/-- The boundary contact has support on the two spins adjacent across the boundary. -/
def referenceContactLocal {m : ℕ} (e : Fin m) (right : Bool) (b : ReferenceBlock m) :
    Matrix (ReferenceBlockState b) (ReferenceBlockState b) ℂ :=
  match b with
  | .inl c =>
      if c = referenceNeighborCore e right then
        embedSite (referenceContactCoreSite right) (referenceContactCoreProjector right)
      else 1
  | .inr k =>
      if k = e then
        embedSite (referenceContactMediatorSite right) (referenceMinus (referenceContactAxis right))
      else 1

/-- The paper's contact with the endpoint pin included, on either side of mediator `e`. -/
def referenceContact {m : ℕ} (e : Fin m) (right : Bool) :
    Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ :=
  (4 : ℝ) • siteTensor (referenceContactLocal e right)

private theorem referenceContactLocal_posSemidef {m : ℕ} (e : Fin m) (right : Bool) (b : ReferenceBlock m) :
    (referenceContactLocal e right b).PosSemidef := by
  cases b with
  | inl c =>
      change (if c = referenceNeighborCore e right then
        embedSite (referenceContactCoreSite right) (referenceContactCoreProjector right)
        else 1).PosSemidef
      split_ifs
      · rw [← liftSite_eq_embedSite]
        exact liftSite_posSemidef _ (referenceAxisProjector_posSemidef _ _)
      · exact Matrix.PosSemidef.one
  | inr k =>
      change (if k = e then
        embedSite (referenceContactMediatorSite right) (referenceMinus (referenceContactAxis right))
        else 1).PosSemidef
      split_ifs
      · rw [← liftSite_eq_embedSite]
        exact liftSite_posSemidef _ (referenceAxisProjector_posSemidef _ _)
      · exact Matrix.PosSemidef.one

theorem referenceContact_posSemidef {m : ℕ} (e : Fin m) (right : Bool) :
    (referenceContact e right).PosSemidef :=
  (siteTensor_posSemidef _ (referenceContactLocal_posSemidef e right)).smul (by norm_num)

private theorem referenceContactMediator_annihilates (right : Bool) :
    embedSite (referenceContactMediatorSite right) (referenceMinus (referenceContactAxis right)) *
      referenceMediatorVacuum = 0 := by
  have hAxis : referenceSiteAxis (referenceContactMediatorSite right) = referenceContactAxis right := by
    cases right <;> decide
  rw [← liftSite_eq_embedSite, liftSite, referenceMediatorVacuum, siteTensor_mul]
  ext x y
  rw [siteTensor_apply, Matrix.zero_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ (referenceContactMediatorSite right))
  rw [Function.update_self, hAxis, referenceMinus_mul_plus, Matrix.zero_apply]

/-- The product of core ground projectors and mediator vacuum projectors. -/
def referenceChainProjector (m : ℕ) : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ :=
  selectedSiteProjector Finset.univ referenceBlockProjector

theorem referenceChainProjector_tensor (m : ℕ) :
    referenceChainProjector m = siteTensor referenceBlockProjector := by
  simp only [referenceChainProjector, selectedSiteProjector, Finset.mem_univ, ite_true]

theorem referenceChainProjector_hermitian (m : ℕ) : (referenceChainProjector m).IsHermitian :=
  selectedSiteProjector_isHermitian _ _ referenceBlockProjector_hermitian

theorem referenceChainProjector_sq (m : ℕ) :
    referenceChainProjector m * referenceChainProjector m = referenceChainProjector m := by
  unfold referenceChainProjector
  rw [selectedSiteProjector_mul _ _ _ referenceBlockProjector_sq, Finset.union_self]

theorem referenceContact_mul_projector {m : ℕ} (e : Fin m) (right : Bool) :
    referenceContact e right * referenceChainProjector m = 0 := by
  rw [referenceContact, referenceChainProjector_tensor, Matrix.smul_mul, siteTensor_mul]
  suffices hh : (siteTensor (fun b => referenceContactLocal e right b * referenceBlockProjector b)) = 0 by
    rw [hh, smul_zero]
  ext x y
  rw [siteTensor_apply, Matrix.zero_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ (Sum.inr e))
  simp only [referenceContactLocal, ite_true, referenceBlockProjector]
  exact congrArg (fun A : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ =>
    A (x (Sum.inr e)) (y (Sum.inr e))) (referenceContactMediator_annihilates right)

/-- The shifted unperturbed reference Hamiltonian, in the configuration basis grouped by blocks. -/
def referenceChainH0 (m : ℕ) : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ :=
  (∑ b : ReferenceBlock m, liftSite b (referenceBlockHamiltonian b)) +
    ∑ e : Fin m, (referenceContact e false + referenceContact e true)

theorem referenceChainH0_mul_projector (m : ℕ) : referenceChainH0 m * referenceChainProjector m = 0 := by
  have hbase : (∑ b : ReferenceBlock m, liftSite b (referenceBlockHamiltonian b)) *
        referenceChainProjector m = 0 :=
    sitePenalty_mul_selectedSiteProjector Finset.univ _ _ (fun b _ => referenceBlockHamiltonian_mul_projector b)
  unfold referenceChainH0
  rw [Matrix.add_mul, hbase, zero_add, Matrix.sum_mul]
  simp only [Matrix.add_mul, referenceContact_mul_projector, zero_add, Finset.sum_const_zero]

/-- The paper's uniform gap survives the two contacts at every mediator. -/
theorem referenceChainH0_gap (m : ℕ) :
    (referenceChainH0 m - (referenceChainGap : ℂ) • (1 - referenceChainProjector m)).PosSemidef := by
  have hbase := sitePenalty_gap_posSemidef (σ := ReferenceBlock m) Finset.univ
    referenceBlockHamiltonian referenceBlockProjector referenceChainGap_pos.le
    referenceBlockProjector_hermitian referenceBlockProjector_sq
    (fun b _ => referenceBlockHamiltonian_gap b)
  have hc : (∑ e : Fin m, (referenceContact e false + referenceContact e true)).PosSemidef :=
    Matrix.posSemidef_sum _ fun e _ => (referenceContact_posSemidef e false).add (referenceContact_posSemidef e true)
  convert hbase.add hc using 1
  unfold referenceChainH0 referenceChainProjector
  abel

theorem referenceChainH0_posSemidef (m : ℕ) : (referenceChainH0 m).PosSemidef := by
  have hp := projector_complement_posSemidef _ (referenceChainProjector_hermitian m)
    (referenceChainProjector_sq m)
  have hs := hp.smul referenceChainGap_pos.le
  change (referenceChainGap • (1 - referenceChainProjector m)).PosSemidef at hs
  have hh (A : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ) :
      referenceChainGap • A = (referenceChainGap : ℂ) • A := by
    ext x y
    exact Complex.real_smul
  rw [hh] at hs
  simpa only [sub_add_cancel] using (referenceChainH0_gap m).add hs

theorem referenceChainH0_kernel (m : ℕ) :
    LinearMap.ker (referenceChainH0 m).mulVecLin =
      LinearMap.range (referenceChainProjector m).mulVecLin :=
  kernel_eq_range_of_projector_gap referenceChainGap_pos (referenceChainProjector_hermitian m)
    (referenceChainProjector_sq m) (matLe_of_posSemidef_sub (referenceChainH0_gap m))
    (referenceChainH0_mul_projector m)

theorem referenceChainProjector_trace (m : ℕ) : (referenceChainProjector m).trace = (2 : ℂ) ^ (m + 1) := by
  have hcore (c : Fin (m + 1)) : (referenceBlockProjector (Sum.inl c)).trace = 2 :=
    referenceCoreProjector_trace
  have hmed (e : Fin m) : (referenceBlockProjector (Sum.inr e)).trace = 1 :=
    referenceMediatorVacuum_trace
  calc
    _ = ∏ b : ReferenceBlock m, (referenceBlockProjector b).trace := by
      simp only [referenceChainProjector_tensor, Matrix.trace, Matrix.diag, siteTensor_apply]
      exact (Fintype.prod_sum (fun b i => referenceBlockProjector b i i)).symm
    _ = _ := by rw [Fintype.prod_sum_type]; simp [hcore, hmed]

/-- The exact zero-energy multiplicity is one logical qubit per core. -/
theorem referenceChainH0_kernel_finrank (m : ℕ) :
    Module.finrank ℂ (LinearMap.ker (referenceChainH0 m).mulVecLin) = 2 ^ (m + 1) := by
  rw [referenceChainH0_kernel]
  let R := referenceChainProjector m
  change Module.finrank ℂ (LinearMap.range R.toLin') = _
  have h : IsIdempotentElem R.toLin' := by
    change R.toLin'.comp R.toLin' = R.toLin'
    rw [← Matrix.toLin'_mul, show R * R = R from referenceChainProjector_sq m]
  have htrace := ((LinearMap.isProj_range_iff_isIdempotentElem _).2 h).trace
  rw [Matrix.trace_toLin'_eq, show R.trace = _ from referenceChainProjector_trace m] at htrace
  exact_mod_cast htrace.symm

end
end QMA1D
