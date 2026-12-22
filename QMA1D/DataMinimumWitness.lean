import QMA1D.DataMinimumAppendix
import QMA1D.PathClifford

/-! The seven-spin Dicke code attains the size lower bound. -/

namespace QMA1D

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

private def blockSinglet : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm singletProj

private theorem blockSinglet_posSemidef : blockSinglet.PosSemidef := by
  let v : Fin 4 → ℂ := ![0, 1, -1, 0]
  have hv : singletProj = ((1 / 2 : ℝ) : ℂ) • Matrix.vecMulVec v (star v) := by
    ext i j : 1
    simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    fin_cases i <;> fin_cases j <;> norm_num [singletProj, v]
  unfold blockSinglet
  rw [hv]
  have h : (0 : ℂ) ≤ (1 / 2 : ℝ) := Complex.nonneg_iff.mpr ⟨by norm_num, by simp⟩
  exact ((Matrix.posSemidef_vecMulVec_self_star v).smul h).submatrix _

private theorem blockSinglet_local_xyz : blockSinglet =
    (1 / 4 : ℂ) • 1 + ∑ a : PauliAxis, (-1 / 4 : ℂ) • (pauliMat a ⊗ₖ pauliMat a) := by
  rw [blockSinglet, singletProj_eq_xyz]
  have hAxes : (Finset.univ : Finset PauliAxis) = {.X, .Y, .Z} := rfl
  rw [hAxes]
  norm_num [Finset.sum_insert, pauliMat, smul_sub, ← neg_smul, sub_eq_add_neg, add_assoc]

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 8192 in
private theorem blockSinglet_lifted (i : Fin 6) : dataBondPenalty (n := 6) i blockSinglet =
    (1 / 4 : ℂ) • 1 + ∑ a : PauliAxis, (-1 / 4 : ℂ) • embedBond (d := 2) (n := 7) i (pauliMat a ⊗ₖ pauliMat a) := by
  let hne : @bondLeft 7 i ≠ @bondRight 7 i := fun h => by
    have h' := congrArg (fun j : Fin 7 => j.val) h
    simp only [bondLeft, bondRight] at h'
    omega
  let L := liftSitePairLinear (ι := fun _ : Fin 7 => Fin 2) (bondLeft i) (bondRight i) hne
  change L blockSinglet = _
  have hL₁ : L 1 = 1 := by
    change liftSitePair (ι := fun _ : Fin 7 => Fin 2) (bondLeft i) (bondRight i) hne 1 = _
    have hPair : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ) := Matrix.one_kronecker_one.symm
    rw [hPair, liftSitePair_tensor_one, liftSite_one]
  have hL (a : PauliAxis) : L (pauliMat a ⊗ₖ pauliMat a) = embedBond (d := 2) (n := 7) i (pauliMat a ⊗ₖ pauliMat a) :=
    liftSitePair_embedBond (d := 2) (n := 7) i hne _
  simp only [blockSinglet_local_xyz, map_add, map_smul, map_sum, hL₁, hL]

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
private theorem blockSinglet_total : dataParentChain.toMatrix = Matrix.reindex (spinBasis 2 7) (spinBasis 2 7)
    (∑ e : Fin 6, dataBondPenalty (n := 6) e blockSinglet) := by
  simp only [XYZChain.toMatrix, dataParentChain, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_zero, Complex.ofReal_one, zero_smul, Finset.sum_const_zero,
    add_zero, blockSinglet_lifted, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← smul_assoc, neg_div]
  norm_num

private def blockEndpoint : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 + Complex.I : ℂ) • 1 + (5 / 4 : ℂ) • pauliX + ((3 / 4 : ℂ) * Complex.I) • pauliY

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 8192 in
private theorem blockEndpoint_lifted (i : Fin 7) :
    Matrix.reindex (spinBasis 2 7) (spinBasis 2 7) (dataSitePenalty (n := 6) i blockEndpoint) = dataContact i := by
  have hAdd (A B : Matrix (Fin 2) (Fin 2) ℂ) : liftSite (ι := fun _ : Fin 7 => Fin 2) i (A + B) =
      liftSite i A + liftSite i B := by
    ext x y : 1
    simp only [liftSite_apply_spectators, Matrix.add_apply]
    split_ifs <;> simp
  simp only [dataSitePenalty, blockEndpoint, hAdd, liftSite_smul, liftSite_one, liftSite_eq_embedSite]
  let E := Matrix.reindexLinearEquiv ℂ ℂ (spinBasis 2 7) (spinBasis 2 7)
  change E ((2 + Complex.I : ℂ) • 1 + (5 / 4 : ℂ) • embedSite i pauliX +
    ((3 / 4 : ℂ) * Complex.I) • embedSite i pauliY) = dataContact i
  simp only [map_add, map_smul, Matrix.coe_reindexLinearEquiv, E, dataContact, dataQubitPauli, pauliMat,
    Matrix.reindex_apply, Matrix.submatrix_one_equiv]

private theorem contactA_fullEndpointMoments : FullEndpointMoments contactA := by
  intro M hM
  obtain ⟨c, hc, _⟩ := momentN_real_expansion M hM
  rw [← hc]
  refine Submodule.sum_mem _ (fun j _ => ?_)
  change c j • momentN j.val ∈ _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j.val, rfl⟩)

set_option maxHeartbeats 1300000 in
set_option maxRecDepth 8192 in
/-- The singlet penalties and the two physical endpoint contacts realize the hypotheses
of the minimum-size theorem on exactly seven spins. -/
theorem exists_seven_spin_data_block :
    ∃ (site : Fin 7 → Matrix (Fin 2) (Fin 2) ℂ)
      (bond : Fin 6 → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
      (C : Matrix (SpinConfig 2 7) (Fin 8) ℂ) (O : Matrix (Fin 2) (Fin 2) ℂ),
      (∀ j, (site j).PosSemidef) ∧ (∀ j, (bond j).PosSemidef) ∧ Cᴴ * C = 1 ∧
      (∀ v, (∃ w, C.mulVec w = v) ↔ (∀ j, (dataSitePenalty (n := 6) j (site j)).mulVec v = 0) ∧
        (∀ j, (dataBondPenalty j (bond j)).mulVec v = 0)) ∧
      FullEndpointMoments (matrixPullback C (dataSitePenalty (n := 6) 0 O)) ∧
      FullEndpointMoments (matrixPullback C (dataSitePenalty (n := 6) (Fin.last 6) O)) := by
  let e := spinBasis 2 7
  let C := Matrix.reindex e.symm (Equiv.refl (Fin 8)) W_data.mat
  have hC : Cᴴ * C = 1 := by
    dsimp only [C]
    rw [Matrix.conjTranspose_reindex]
    simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv, W_data.is_iso, Matrix.submatrix_one_equiv]
  have hEndpoint (j : Fin 7) : matrixPullback C (dataSitePenalty (n := 6) j blockEndpoint) = contactA := by
    have h := matrixPullback_reindex e (Equiv.refl (Fin 8)) C (dataSitePenalty (n := 6) j blockEndpoint)
    rw [blockEndpoint_lifted] at h
    change matrixPullback (Matrix.reindex e (Equiv.refl (Fin 8)) C) (dataContact j) = _ at h
    have hW : Matrix.reindex e (Equiv.refl (Fin 8)) C = W_data.mat := by
      ext x y : 1
      simp only [C, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
        Equiv.symm_symm, Equiv.apply_symm_apply]
    have hOp : matrixPullback W_data.mat (dataContact j) = contactA := dataContact_compression j
    rw [hW, hOp] at h
    exact h.symm
  refine ⟨fun _ => 0, fun _ => blockSinglet, C, blockEndpoint, fun _ => Matrix.PosSemidef.zero,
    fun _ => blockSinglet_posSemidef, hC, ?_, ?_, ?_⟩
  · intro v
    have hRe (w : Fin 8 → ℂ) : C.mulVec w = (W_data.mat.mulVec w) ∘ e := by
      funext x
      simp only [C, Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
        Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply, Function.comp_apply]
    have hK : (∑ j : Fin 6, dataBondPenalty j blockSinglet).mulVec v = 0 ↔
        dataParentChain.toMatrix.mulVec (v ∘ e.symm) = 0 := by
      rw [blockSinglet_total]
      have hRe' : (Matrix.reindex e e (∑ j : Fin 6, dataBondPenalty j blockSinglet)).mulVec (v ∘ e.symm) =
          ((∑ j : Fin 6, dataBondPenalty j blockSinglet).mulVec v) ∘ e.symm := by
        funext x
        simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Function.comp_apply]
        exact Fintype.sum_equiv e.symm _ _ (fun y => by simp)
      rw [hRe']
      constructor
      · intro h
        simp [h]
      · intro h
        funext x
        simpa only [Function.comp_apply, Equiv.symm_apply_apply, Pi.zero_apply] using congrFun h (e x)
    have hCiff : (∃ w, C.mulVec w = v) ↔ ∃ w, W_data.mat.mulVec w = v ∘ e.symm := by
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨w, ?_⟩
        funext x
        have h := congrFun hw (e.symm x)
        simpa only [hRe, Function.comp_apply, Equiv.apply_symm_apply] using h
      · rintro ⟨w, hw⟩
        exact ⟨w, by rw [hRe, hw, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]⟩
    rw [hCiff, ← dataParent_zero_iff, ← hK, posSemidef_sum_mulVec_eq_zero_iff Finset.univ
      (fun j : Fin 6 => dataBondPenalty j blockSinglet)
      (fun j _ => liftQubitPair_posSemidef _ _ _ blockSinglet_posSemidef)]
    have hZero (j : Fin 7) : dataSitePenalty (n := 6) j 0 = 0 := by
      change liftSite (ι := fun _ : Fin 7 => Fin 2) j 0 = 0
      rw [liftSite_eq_reindex, Matrix.zero_kronecker, Matrix.reindex_apply, Matrix.submatrix_zero]
      rfl
    simp only [hZero, Matrix.zero_mulVec, implies_true, true_and, Finset.mem_univ, true_implies]
  · rw [hEndpoint]
    exact contactA_fullEndpointMoments
  · rw [hEndpoint]
    exact contactA_fullEndpointMoments

end

end QMA1D
