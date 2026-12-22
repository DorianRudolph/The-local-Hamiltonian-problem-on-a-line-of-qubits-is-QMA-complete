import QMA1D.ReferenceMediator
import QMA1D.MediatorWindowGap
import QMA1D.SiteProductGap
import Mathlib.LinearAlgebra.Trace
import Mathlib.Tactic.Module

/-! The two-window comparison for the ten-spin interior mediator. -/

namespace QMA1D

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

private def windowSite (o : Fin 5) (q : Fin 6) : Fin 10 :=
  ⟨o.val + q.val, by have := o.isLt; have := q.isLt; omega⟩

private def windowBond (o e : Fin 5) : Fin 9 :=
  ⟨o.val + e.val, by have := o.isLt; have := e.isLt; omega⟩

private def windowSupport (o : Fin 5) : Finset (Fin 10) :=
  Finset.univ.image (windowSite o)

private theorem windowSite_mem (o : Fin 5) (q : Fin 6) :
    windowSite o q ∈ windowSupport o :=
  Finset.mem_image_of_mem _ (Finset.mem_univ _)

private def windowLift (o : Fin 5) (A : Matrix (SpinConfig 2 6) (SpinConfig 2 6) ℂ) :
    Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ :=
  liftSiteSupport (ι := fun _ => Fin 2) (· ∈ windowSupport o)
    (A.submatrix (fun f q => f ⟨windowSite o q, windowSite_mem o q⟩)
      (fun f q => f ⟨windowSite o q, windowSite_mem o q⟩))

private theorem windowLift_apply (o : Fin 5)
    (A : Matrix (SpinConfig 2 6) (SpinConfig 2 6) ℂ) (x y : SpinConfig 2 10) :
    windowLift o A x y =
      if ∀ q ∉ windowSupport o, x q = y q then
        A (x ∘ windowSite o) (y ∘ windowSite o) else 0 := by
  simp only [windowLift, liftSiteSupport_apply, Subtype.forall, Matrix.submatrix_apply,
    Function.comp_def]

private theorem windowLift_posSemidef (o : Fin 5)
    {A : Matrix (SpinConfig 2 6) (SpinConfig 2 6) ℂ} (h : A.PosSemidef) :
    (windowLift o A).PosSemidef := by
  unfold windowLift liftSiteSupport
  simp only [Matrix.reindex_apply, Matrix.posSemidef_submatrix_equiv]
  exact (h.submatrix _).kronecker Matrix.PosSemidef.one

private theorem windowLift_add (o : Fin 5) (A B : Matrix (SpinConfig 2 6) (SpinConfig 2 6) ℂ) :
    windowLift o (A + B) = windowLift o A + windowLift o B := by
  ext x y
  simp only [windowLift_apply, Matrix.add_apply]
  split_ifs <;> simp

private theorem windowLift_sub (o : Fin 5) (A B : Matrix (SpinConfig 2 6) (SpinConfig 2 6) ℂ) :
    windowLift o (A - B) = windowLift o A - windowLift o B := by
  ext x y
  simp only [windowLift_apply, Matrix.sub_apply]
  split_ifs <;> simp

private theorem windowLift_smul (o : Fin 5) (g : ℝ) (A : Matrix (SpinConfig 2 6) (SpinConfig 2 6) ℂ) :
    windowLift o (g • A) = g • windowLift o A := by
  ext x y
  simp only [windowLift_apply, Matrix.smul_apply]
  split_ifs <;> simp

private theorem windowLift_one (o : Fin 5) : windowLift o 1 = 1 := by
  ext x y
  simp only [windowLift_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst y
    simp
  by_cases hs : ∀ q ∉ windowSupport o, x q = y q
  · have hin : x ∘ windowSite o ≠ y ∘ windowSite o := by
      intro he
      apply h
      funext q
      by_cases hq : q ∈ windowSupport o
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hq
        exact congrFun he k
      · exact hs q hq
    simp [hin, h]
  · simp [hs, h]

private theorem windowLift_bond (o e : Fin 5)
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    windowLift o (embedBond e A) = embedBond (windowBond o e) A := by
  have inj : Function.Injective (windowSite o) := by
    intro q r h
    apply Fin.ext
    have hh := congrArg Fin.val h
    change o.val + q.val = o.val + r.val at hh
    omega
  have hl : windowSite o (bondLeft e) = bondLeft (windowBond o e) := rfl
  have hr : windowSite o (bondRight e) = bondRight (windowBond o e) := by
    apply Fin.ext
    change o.val + (e.val + 1) = o.val + e.val + 1
    omega
  ext x y
  simp only [windowLift_apply, embedBond, localMatrix, Matrix.of_apply, Function.comp_apply,
    Finset.mem_insert, Finset.mem_singleton, not_or, and_imp, ← hl, ← hr]
  let value := A (x (windowSite o (bondLeft e)), x (windowSite o (bondRight e)))
    (y (windowSite o (bondLeft e)), y (windowSite o (bondRight e)))
  change (if ∀ q ∉ windowSupport o, x q = y q then
    (if ∀ q : Fin 6, q ≠ bondLeft e → q ≠ bondRight e → x (windowSite o q) = y (windowSite o q)
      then value else 0) else 0) =
    (if ∀ q : Fin 10, q ≠ windowSite o (bondLeft e) → q ≠ windowSite o (bondRight e) → x q = y q
      then value else 0)
  have hGuard :
      ((∀ q ∉ windowSupport o, x q = y q) ∧
        (∀ q : Fin 6, q ≠ bondLeft e → q ≠ bondRight e → x (windowSite o q) = y (windowSite o q))) ↔
      ∀ q : Fin 10, q ≠ windowSite o (bondLeft e) → q ≠ windowSite o (bondRight e) → x q = y q := by
    constructor
    · rintro ⟨hs, ht⟩
      intro q hq hq'
      by_cases hMem : q ∈ windowSupport o
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hMem
        exact ht k (fun he => hq (congrArg (windowSite o) he))
          (fun he => hq' (congrArg (windowSite o) he))
      · exact hs q hMem
    · intro h
      constructor
      · intro q hq
        exact h q (fun he => hq (he.symm ▸ windowSite_mem _ _))
          (fun he => hq (he.symm ▸ windowSite_mem _ _))
      · intro q hq hq'
        exact h _ (fun he => hq (inj he)) (fun he => hq' (inj he))
  rw [← ite_and]
  simp only [hGuard]

private theorem windowLift_vacuum (o : Fin 5) (a : Fin 3 → PauliAxis)
    (h : ∀ q, mediatorWindowAxis a q = referenceSiteAxis (windowSite o q)) :
    windowLift o (referenceMediatorWindowVacuum a) =
      selectedSiteProjector (windowSupport o) (fun q => referencePlus (referenceSiteAxis q)) := by
  let P := fun q => referencePlus (referenceSiteAxis q)
  let p := fun q => q ∈ windowSupport o
  let e : Fin 6 ≃ {j // p j} :=
    Equiv.ofBijective (fun q => ⟨windowSite o q, windowSite_mem o q⟩) (by
      constructor
      · intro q r he
        apply Fin.ext
        have hh := congrArg (fun s : {j // p j} => s.val.val) he
        change o.val + q.val = o.val + r.val at hh
        omega
      · intro j
        obtain ⟨q, _, hq⟩ := Finset.mem_image.mp j.property
        exact ⟨q, Subtype.ext hq⟩)
  ext x y
  let f : Fin 10 → ℂ := fun q => (if p q then P q else 1) (x q) (y q)
  rw [windowLift_apply]
  change (if ∀ q ∉ windowSupport o, x q = y q then
    ∏ k : Fin 6, referencePlus (mediatorWindowAxis a k) (x (windowSite o k)) (y (windowSite o k))
    else 0) = ∏ q, f q
  have hins (q : {j // p j}) : f q = P q (x q) (y q) := by
    dsimp only [f]
    rw [ite_eq_left q.property]
  have hout (q : {j // ¬p j}) : f q = if x q = y q then 1 else 0 := by
    dsimp only [f]
    rw [ite_eq_right q.property, Matrix.one_apply]
  have hInside :
      (∏ k : Fin 6, referencePlus (mediatorWindowAxis a k) (x (windowSite o k)) (y (windowSite o k))) =
        ∏ q : {j // p j}, f q := by
    refine Fintype.prod_equiv e _ _ fun k => ?_
    rw [h, hins]
    rfl
  have hOutside : (∏ q : {j // ¬p j}, f q) = if ∀ q ∉ windowSupport o, x q = y q then 1 else 0 := by
    simp only [hout, Fintype.prod_ite_zero, Finset.prod_const_one, Subtype.forall, p]
  rw [hInside, ← Fintype.prod_subtype_mul_prod_subtype p f, hOutside]
  split_ifs
  · rw [mul_one]
    exact Finset.prod_congr (Finset.ext fun _ => by simp only [Finset.mem_univ]) (fun _ _ => rfl)
  · exact (mul_zero _).symm

private def liftedLeftWindow :=
  windowLift 0 (referenceMediatorWindow mediatorLeftAxes)

private def liftedRightWindow :=
  windowLift 4 (referenceMediatorWindow mediatorRightAxes)

private def leftWindowProjector :=
  selectedSiteProjector (windowSupport 0) (fun q => referencePlus (referenceSiteAxis q))

private def rightWindowProjector :=
  selectedSiteProjector (windowSupport 4) (fun q => referencePlus (referenceSiteAxis q))

private theorem liftedLeftWindow_gap :
    (liftedLeftWindow - (5 / 32 : ℝ) • (1 - leftWindowProjector)).PosSemidef := by
  have h := windowLift_posSemidef 0 referenceMediatorLeftWindow_gap
  rw [windowLift_sub, windowLift_smul, windowLift_sub, windowLift_one,
    windowLift_vacuum _ _ (by intro q; fin_cases q <;> decide)] at h
  exact h

private theorem liftedRightWindow_gap :
    (liftedRightWindow - (5 / 32 : ℝ) • (1 - rightWindowProjector)).PosSemidef := by
  have h := windowLift_posSemidef 4 referenceMediatorRightWindow_gap
  rw [windowLift_sub, windowLift_smul, windowLift_sub, windowLift_one,
    windowLift_vacuum _ _ (by intro q; fin_cases q <;> decide)] at h
  exact h

private abbrev pairOn (e : Fin 9) : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ :=
  embedBond e referencePairPenalty

private abbrev turnOn (e : Fin 9) (a b : PauliAxis) :
    Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ :=
  embedBond e (referencePinnedTurn a b)

private theorem mediator_bond_posSemidef (e : Fin 9)
    {A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ} (h : A.PosSemidef) :
    (embedBond (n := 10) e A).PosSemidef := by
  have hab : bondLeft (n := 10) e ≠ bondRight e := by
    intro he
    have hh := congrArg Fin.val he
    change e.val = e.val + 1 at hh
    omega
  rw [← liftSitePair_embedBond (n := 10) e hab A, liftSitePair, liftSiteSupport]
  simp only [Matrix.reindex_apply, Matrix.posSemidef_submatrix_equiv]
  exact (h.submatrix _).kronecker Matrix.PosSemidef.one

private theorem mediatorWindowCounting :
    (referenceMediatorE - (1 / 2 : ℝ) • (liftedLeftWindow + liftedRightWindow)).PosSemidef := by
  have hL : liftedLeftWindow =
      pairOn 0 + turnOn 1 .Z .X + pairOn 2 + turnOn 3 .X .Y + pairOn 4 := by
    simp only [liftedLeftWindow, referenceMediatorWindow, windowLift_add, windowLift_bond]
    rfl
  have hR : liftedRightWindow =
      pairOn 4 + turnOn 5 .Y .Z + pairOn 6 + turnOn 7 .Z .X + pairOn 8 := by
    simp only [liftedRightWindow, referenceMediatorWindow, windowLift_add, windowLift_bond]
    rfl
  have hE : referenceMediatorE =
      (pairOn 0 + (pairOn 2 + (pairOn 4 + (pairOn 6 + pairOn 8)))) +
        (turnOn 1 .Z .X + (turnOn 3 .X .Y + (turnOn 5 .Y .Z + turnOn 7 .Z .X))) := by
    simp only [referenceMediatorE, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    rfl
  have hA := (mediator_bond_posSemidef 0 referencePairPenalty_posSemidef).add
    (mediator_bond_posSemidef 2 referencePairPenalty_posSemidef) |>.add
    (mediator_bond_posSemidef 6 referencePairPenalty_posSemidef) |>.add
    (mediator_bond_posSemidef 8 referencePairPenalty_posSemidef) |>.add
    (mediator_bond_posSemidef 1 (referencePinnedTurn_posSemidef .Z .X)) |>.add
    (mediator_bond_posSemidef 3 (referencePinnedTurn_posSemidef .X .Y)) |>.add
    (mediator_bond_posSemidef 5 (referencePinnedTurn_posSemidef .Y .Z)) |>.add
    (mediator_bond_posSemidef 7 (referencePinnedTurn_posSemidef .Z .X))
  rw [hE, hL, hR]
  convert hA.smul (by norm_num : (0 : ℝ) ≤ 1 / 2) using 1
  module

private theorem mediatorVacuumProjector_hermitian : referenceMediatorVacuum.IsHermitian := by
  exact (siteTensor_posSemidef (fun q => referencePlus (referenceSiteAxis q))
    (fun q => referenceAxisProjector_posSemidef (referenceSiteAxis q) true)).isHermitian

private theorem mediatorVacuumProjector_sq :
    referenceMediatorVacuum * referenceMediatorVacuum = referenceMediatorVacuum := by
  simpa only [mediatorVacuumProjector_hermitian.eq] using referenceMediatorVacuum_adjoint_mul

private theorem mediatorWindowProjector_comparison :
    ((1 - leftWindowProjector) + (1 - rightWindowProjector) -
      (1 - referenceMediatorVacuum)).PosSemidef := by
  let P := fun q => referencePlus (referenceSiteAxis q)
  have hH (q) : (P q).IsHermitian := (referenceAxisProjector_posSemidef _ true).isHermitian
  have hP (q) : P q * P q = P q := by
    nth_rw 1 [← (hH q).eq]
    exact referenceAxisProjector_adjoint_mul _ _
  have hUnion : windowSupport 0 ∪ windowSupport 4 = Finset.univ := by decide
  have hLR : leftWindowProjector * rightWindowProjector = referenceMediatorVacuum := by
    change selectedSiteProjector (windowSupport 0) P *
      selectedSiteProjector (windowSupport 4) P = referenceMediatorVacuum
    rw [selectedSiteProjector_mul _ _ _ hP, hUnion]
    simp [selectedSiteProjector, referenceMediatorVacuum, P]
  have hComm : leftWindowProjector * rightWindowProjector =
      rightWindowProjector * leftWindowProjector := by
    unfold leftWindowProjector rightWindowProjector
    rw [selectedSiteProjector_mul _ _ _ hP, selectedSiteProjector_mul _ _ _ hP, Finset.union_comm]
  have hLeft : leftWindowProjector.IsHermitian := selectedSiteProjector_isHermitian _ _ hH
  have hRight : rightWindowProjector.IsHermitian := selectedSiteProjector_isHermitian _ _ hH
  have hRR : rightWindowProjector * rightWindowProjector = rightWindowProjector := by
    unfold rightWindowProjector
    rw [selectedSiteProjector_mul _ _ _ hP, Finset.union_self]
  have hLL : leftWindowProjector * leftWindowProjector = leftWindowProjector := by
    unfold leftWindowProjector
    rw [selectedSiteProjector_mul _ _ _ hP, Finset.union_self]
  have hLcomp : (1 - leftWindowProjectorᴴ) * (1 - leftWindowProjector) =
      1 - leftWindowProjector := by
    rw [hLeft.eq]
    noncomm_ring [hLL]
  have hLpos : (1 - leftWindowProjector).PosSemidef := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (1 - leftWindowProjector)
    rwa [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hLcomp] at h
  have hS : (1 - rightWindowProjector)ᴴ * (1 - leftWindowProjector) * (1 - rightWindowProjector) =
      (1 - leftWindowProjector) * (1 - rightWindowProjector) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hRight.eq]
    have hRLR : rightWindowProjector * leftWindowProjector * rightWindowProjector =
        leftWindowProjector * rightWindowProjector := by
      rw [← hComm, Matrix.mul_assoc, hRR]
    noncomm_ring [hComm, hRR, hRLR]
  have hC := hLpos.conjTranspose_mul_mul_same (1 - rightWindowProjector)
  rw [hS] at hC
  rw [← hLR]
  convert hC using 1
  noncomm_ring

/-- The ten-spin interior mediator has a gap of at least 5/64 above its product vacuum. -/
theorem referenceMediatorE_gap :
    (referenceMediatorE - (5 / 64 : ℝ) • (1 - referenceMediatorVacuum)).PosSemidef := by
  have hHalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hWeight : (0 : ℝ) ≤ 5 / 64 := by norm_num
  convert mediatorWindowCounting.add (liftedLeftWindow_gap.smul hHalf) |>.add
    (liftedRightWindow_gap.smul hHalf) |>.add (mediatorWindowProjector_comparison.smul hWeight) using 1
  module

private theorem mediatorRayleigh_real_smul (g : ℝ)
    (A : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ) (v : SpinConfig 2 10 → ℂ) :
    rayleigh (g • A) v = g * rayleigh A v := by
  have h : g • A = (g : ℂ) • A := by
    ext x y
    exact Complex.real_smul
  rw [h, rayleigh_real_smul]

/-- Any vector in the mediator kernel belongs to the range of its vacuum projector. -/
theorem referenceMediatorE_kernel :
    LinearMap.ker referenceMediatorE.mulVecLin = LinearMap.range referenceMediatorVacuum.mulVecLin := by
  let R := referenceMediatorVacuum
  let Q : Matrix (SpinConfig 2 10) (SpinConfig 2 10) ℂ := 1 - R
  have hQsq : Qᴴ * Q = Q := by
    change (1 - R)ᴴ * (1 - R) = 1 - R
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, mediatorVacuumProjector_hermitian.eq,
      Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, mediatorVacuumProjector_sq,
      sub_self, sub_zero]
  have hRayleigh (v : SpinConfig 2 10 → ℂ) : rayleigh Q v = vecNormSq (Q.mulVec v) := by
    unfold rayleigh vecNormSq
    rw [innerVec_mulVec_conjTranspose, Matrix.mulVec_mulVec, hQsq]
  ext v
  change referenceMediatorE.mulVec v = 0 ↔ ∃ w, R.mulVec w = v
  constructor
  · intro hv
    have h := matLe_of_posSemidef_sub referenceMediatorE_gap v
    change rayleigh ((5 / 64 : ℝ) • Q) v ≤ rayleigh referenceMediatorE v at h
    rw [mediatorRayleigh_real_smul, hRayleigh,
      show rayleigh referenceMediatorE v = 0 by simp [rayleigh, hv, innerVec]] at h
    have hz : Q.mulVec v = 0 :=
      vecNormSq_eq_zero (le_antisymm (nonpos_of_mul_nonpos_right h (by norm_num)) (vecNormSq_nonneg _))
    change (1 - R).mulVec v = 0 at hz
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hz
    exact ⟨v, (sub_eq_zero.mp hz).symm⟩
  · rintro ⟨w, rfl⟩
    rw [Matrix.mulVec_mulVec, show referenceMediatorE * R = 0 from referenceMediatorE_annihilates_vacuum,
      Matrix.zero_mulVec]

/-- The ground eigenspace of the reference mediator has dimension one. -/
theorem referenceMediatorE_kernel_finrank :
    Module.finrank ℂ (LinearMap.ker referenceMediatorE.mulVecLin) = 1 := by
  rw [referenceMediatorE_kernel]
  change Module.finrank ℂ (LinearMap.range referenceMediatorVacuum.toLin') = 1
  have h : IsIdempotentElem referenceMediatorVacuum.toLin' := by
    change referenceMediatorVacuum.toLin'.comp referenceMediatorVacuum.toLin' =
      referenceMediatorVacuum.toLin'
    rw [← Matrix.toLin'_mul, mediatorVacuumProjector_sq]
  have hTrace := ((LinearMap.isProj_range_iff_isIdempotentElem _).2 h).trace
  rw [Matrix.trace_toLin'_eq, referenceMediatorVacuum_trace] at hTrace
  exact_mod_cast hTrace.symm

set_option maxRecDepth 8192 in
/-- Every nonzero spectral value of the mediator exceeds the paper's threshold. -/
theorem referenceMediatorE_eigenvalue_gt {t : ℝ} {v : SpinConfig 2 10 → ℂ}
    (hv : v ≠ 0) (ht : t ≠ 0) (he : referenceMediatorE *ᵥ v = (t : ℂ) • v) :
    1 / 16 < t := by
  have hPE := congrArg Matrix.conjTranspose referenceMediatorE_annihilates_vacuum
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero, mediatorVacuumProjector_hermitian.eq,
    referenceMediatorE_posSemidef.isHermitian.eq] at hPE
  have hPv : referenceMediatorVacuum *ᵥ v = 0 := by
    have h := congrArg (fun A => A *ᵥ v) hPE
    simp only [← Matrix.mulVec_mulVec, he, Matrix.mulVec_smul, Matrix.zero_mulVec] at h
    exact (smul_eq_zero.mp h).resolve_left (by exact_mod_cast ht)
  have hRayleigh : rayleigh referenceMediatorE v = t * vecNormSq v := by
    unfold rayleigh vecNormSq
    rw [he, innerVec_smul_right]
    simp [Complex.mul_re]
  have hComplement : rayleigh (1 - referenceMediatorVacuum) v = vecNormSq v := by
    unfold rayleigh vecNormSq
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, hPv, sub_zero]
  have h := matLe_of_posSemidef_sub referenceMediatorE_gap v
  rw [mediatorRayleigh_real_smul, hComplement, hRayleigh] at h
  have hvNorm : vecNormSq v ≠ 0 := fun hz => hv (vecNormSq_eq_zero (ψ := v) hz)
  have hvPos : 0 < vecNormSq v := lt_of_le_of_ne (a := 0) (b := vecNormSq v) (vecNormSq_nonneg v) hvNorm.symm
  exact lt_of_lt_of_le (by norm_num : (1 / 16 : ℝ) < 5 / 64) (le_of_mul_le_mul_right h hvPos)

end
end QMA1D
