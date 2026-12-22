import QMA1D.MediatorProducts

/-! Programmed readouts and the local vacuum comparison for assembled mediators. -/

namespace QMA1D

open Matrix

noncomputable section

variable {Data : Type} {E : Type*} [Fintype Data] [DecidableEq Data] [Nonempty Data]
  [Fintype E] [DecidableEq E]

attribute [local irreducible] mediatorCode mediatorVacuum mediatorTableOperator mediatorPhysicalTable
  mediatorFullNormFactor mediatorRestrictedNormFactor mediatorPhysicalNormFactor mediatorReadoutNormFactor
  centralVacuumFactor centralLadder

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- The cluster tables remain exact and obey the summed norm bounds after lifting. -/
theorem mediatorLifts_table_synthesis_with_readout :
    ∃ C : ℝ, 0 < C ∧ ∀ {Data : Type} {E : Type*} [Fintype Data] [DecidableEq Data] [Nonempty Data]
      [Fintype E] [DecidableEq E] (τ G : ℝ), 0 < τ → τ ^ 2 ≤ mediatorReadoutRadius → 0 ≤ G →
      ∀ g : E → Fin medD → ℝ, (∀ e, tableSup (g e) ≤ G) →
        ∃ u : E → Fin medD → ℝ,
          (∀ e, centralExpectedTable (centralLadder medD) mediatorRatio (mediatorDrive τ) (τ^2) (u e)=g e) ∧
          (∀ e, tableSup (u e)≤mediatorReadoutNormFactor*tableSup (g e)) ∧
          (∀ e, Matrix.reindex mediatorSectorIndex mediatorSectorIndex
            (mediatorClusterEncodingᴴ * mediatorPhysicalTable τ (u e) * mediatorClusterEncoding) =
              mediatorTableOperator τ (u e)) ∧
          (∀ e, opNorm (mediatorPhysicalTable τ (u e)) ≤ C * G / τ ^ mStar) ∧
          let A := mediatorLifts (Data := Data) (fun e => mediatorTableOperator τ (u e))
          let W := mediatorProductCode (Data := Data) (E := E) τ
          matrixPullback W A = mediatorLifts (fun e => Matrix.diagonal (fun j => (g e j : ℂ))) ∧
            A.IsHermitian ∧ opNorm A ≤ (Fintype.card E : ℝ) * (C * G / τ ^ mStar) ∧
            opNorm (A * W) ≤ (Fintype.card E : ℝ) * (C * G / τ ^ (medD - 1)) := by
  let CF := mediatorFullNormFactor * mediatorReadoutNormFactor
  let CP := mediatorPhysicalNormFactor * mediatorReadoutNormFactor
  let CR := mediatorRestrictedNormFactor * mediatorReadoutNormFactor
  let C := 1 + |CF| + |CP| + |CR|
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCF : CF ≤ C := by dsimp only [C]; linarith only [le_abs_self CF, abs_nonneg CP, abs_nonneg CR]
  have hCP : CP ≤ C := by dsimp only [C]; linarith only [le_abs_self CP, abs_nonneg CF, abs_nonneg CR]
  have hCR : CR ≤ C := by dsimp only [C]; linarith only [le_abs_self CR, abs_nonneg CF, abs_nonneg CP]
  refine ⟨C, hC, ?_⟩
  intro Data E _ _ _ _ _ τ G hτ hsmall hG g hg
  choose u hEq hBound htab hparent hfull hphysical hrest using fun e =>
    mediatorNormControlled_table_synthesis_with_readout τ hτ hsmall (g e)
  have hScale (e : E) (b : ℝ) (hb : b ≤ C) (k : ℕ) :
      b * tableSup (g e) / τ ^ k ≤ C * G / τ ^ k :=
    div_le_div_of_nonneg_right (mul_le_mul hb (hg e) (tableSup_nonneg _) hC.le)
      (pow_nonneg hτ.le k)
  refine ⟨u, hEq, hBound, hparent, (fun e => (hphysical e).trans (hScale e CP hCP mStar)), ?_, ?_, ?_, ?_⟩
  · rw [mediatorLifts_compression]
    rw [show (fun e => compress (mediatorCode τ) (mediatorTableOperator τ (u e))) =
      (fun e => Matrix.diagonal (fun j => (g e j : ℂ))) from funext htab]
  · exact mediatorLifts_isHermitian _ (fun e => mediatorTable_isHermitian _ _)
  · exact mediatorLifts_norm_le _ (fun e => (hfull e).trans (hScale e CF hCF mStar))
  · exact mediatorLifts_action_norm_le τ _ (fun e => (hrest e).trans (hScale e CR hCR (medD - 1)))

theorem mediatorLifts_table_synthesis :
    ∃ C : ℝ, 0 < C ∧ ∀ {Data : Type} {E : Type*} [Fintype Data] [DecidableEq Data] [Nonempty Data]
      [Fintype E] [DecidableEq E] (τ G : ℝ), 0 < τ → τ ^ 2 ≤ mediatorReadoutRadius → 0 ≤ G →
      ∀ g : E → Fin medD → ℝ, (∀ e, tableSup (g e) ≤ G) →
        ∃ u : E → Fin medD → ℝ,
          (∀ e, Matrix.reindex mediatorSectorIndex mediatorSectorIndex
            (mediatorClusterEncodingᴴ * mediatorPhysicalTable τ (u e) * mediatorClusterEncoding) =
              mediatorTableOperator τ (u e)) ∧
          (∀ e, opNorm (mediatorPhysicalTable τ (u e)) ≤ C * G / τ ^ mStar) ∧
          let A := mediatorLifts (Data := Data) (fun e => mediatorTableOperator τ (u e))
          let W := mediatorProductCode (Data := Data) (E := E) τ
          matrixPullback W A = mediatorLifts (fun e => Matrix.diagonal (fun j => (g e j : ℂ))) ∧
            A.IsHermitian ∧ opNorm A ≤ (Fintype.card E : ℝ) * (C * G / τ ^ mStar) ∧
            opNorm (A * W) ≤ (Fintype.card E : ℝ) * (C * G / τ ^ (medD - 1)) := by
  obtain ⟨C,hC,h⟩ := mediatorLifts_table_synthesis_with_readout
  refine ⟨C,hC,?_⟩
  intro Data E _ _ _ _ _ τ G hτ hsmall hG g hg
  obtain ⟨u,_,_,hu⟩ := h (Data := Data) τ G hτ hsmall hG g hg
  exact ⟨u,hu⟩

set_option maxRecDepth 8192 in
omit [Fintype E] [DecidableEq E] in
theorem mediatorFactor_code_vacuum_bound (τ : ℝ) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (j : Option E) :
    opNorm (mediatorFactorCode (Data := Data) τ j - mediatorFactorVacuum (Data := Data) j) ≤
      Real.sqrt (centralVacuumFactor medD (centralLadder medD) 18) * τ := by
  cases j
  · change opNorm ((1 : Matrix Data Data ℂ) - 1) ≤ _
    rw [sub_self]
    apply opNorm_le_of_unit_bound
    intro v _
    simp only [Matrix.zero_mulVec, vecNormSq, innerVec, Pi.zero_apply, star_zero, mul_zero,
      Finset.sum_const_zero, Complex.zero_re, Real.sqrt_zero]
    exact mul_nonneg (Real.sqrt_nonneg _) hτ
  · exact mediatorCode_vacuum_bound τ hτ hτ₁

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
/-- In the cluster layout a site term touches its data register and at most two mediator clusters.
Its vacuum comparison therefore incurs a constant times `τ` times its local norm. -/
theorem mediator_local_compression_sub_norm_le {I : Type*} (sites : Finset I)
    (support : I → Option E → Prop) [∀ i, DecidablePred (support i)]
    (hcard : ∀ i ∈ sites, Fintype.card {j // support i j} ≤ 3)
    (H : ∀ i, Matrix (∀ j : {j // support i j}, MediatorFiber Data (medD * (medD + 1)) j.val)
      (∀ j : {j // support i j}, MediatorFiber Data (medD * (medD + 1)) j.val) ℂ)
    (τ : ℝ) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    let R := ∑ i ∈ sites, liftSiteSupport (support i) (H i)
    let W := mediatorProductCode (Data := Data) (E := E) τ
    let J := mediatorProductVacuum (Data := Data) (E := E)
    opNorm (matrixPullback W R - matrixPullback J R) ≤
      (6 * Real.sqrt (centralVacuumFactor medD (centralLadder medD) 18) * τ) *
        ∑ i ∈ sites, opNorm (H i) := by
  intro R W J
  let B := Real.sqrt (centralVacuumFactor medD (centralLadder medD) 18) * τ
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) hτ
  dsimp only [R]
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine (operatorNorm_sum_le _ _).trans ?_
  have hcoef : 6 * Real.sqrt (centralVacuumFactor medD (centralLadder medD) 18) * τ = 6 * B := by
    dsimp only [B]
    ring
  rw [hcoef, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hcount : ∑ j : {j // support i j},
      opNorm (mediatorFactorCode (Data := Data) τ j.val - mediatorFactorVacuum (Data := Data) j.val) ≤ 3 * B := by
    calc
      _ ≤ ∑ _j : {j // support i j}, B :=
        Finset.sum_le_sum (fun j _ => mediatorFactor_code_vacuum_bound (Data := Data) τ hτ hτ₁ j.val)
      _ = (Fintype.card {j // support i j} : ℝ) * B := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard i hi) hB
  calc
    _ ≤ 2 * opNorm (H i) * ∑ j : {j // support i j},
        opNorm (mediatorFactorCode (Data := Data) τ j.val - mediatorFactorVacuum (Data := Data) j.val) :=
      liftSiteSupport_compression_sub_norm_le (support i) (H i)
        (mediatorFactorCode (Data := Data) τ) (mediatorFactorVacuum (Data := Data))
        (mediatorFactorCode_isometry (Data := Data) τ) (mediatorFactorVacuum_isometry (Data := Data))
    _ ≤ 2 * opNorm (H i) * (3 * B) := mul_le_mul_of_nonneg_left hcount
      (mul_nonneg (by norm_num) (operatorNorm_nonneg _))
    _ = _ := by ring

end
end QMA1D
