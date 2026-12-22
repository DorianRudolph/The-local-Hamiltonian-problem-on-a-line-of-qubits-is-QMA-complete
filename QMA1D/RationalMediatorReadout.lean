import QMA1D.MediatorRationalFields

/-! Exact longitudinal fields for the central readout, with uniform physical norm bounds. -/

namespace QMA1D

open Matrix
open scoped Kronecker

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def mediatorControlCoefficientRat (τ : ℚ) (u : Fin medD → ℚ) (r : Fin medD) : ℚ :=
  centralProductRat medD r.val/(τ^2)^r.val*u r

def mediatorPhysicalFieldsRat (τ : ℚ) (u : Fin medD → ℚ) : ℚ × (Fin medD → ℚ) :=
  (∑ r, mediatorControlCoefficientRat τ u r*(mediatorBasisFieldsRat r).1,
   fun j => ∑ r, mediatorControlCoefficientRat τ u r*(mediatorBasisFieldsRat r).2 j)

noncomputable section

def rationalFieldPairReal {q : ℕ} (a : ℚ × (Fin q → ℚ)) : ℝ × (Fin q → ℝ) :=
  (a.1,fun j => (a.2 j : ℝ))

def rationalMediatorCoefficient (τ : ℝ) (u : Fin medD → ℝ) (r : Fin medD) : ℝ :=
  centralProduct (centralLadder medD) r.val/(τ^2)^r.val*u r

def rationalMediatorFields (τ : ℝ) (u : Fin medD → ℝ) : ℝ × (Fin medD → ℝ) :=
  (∑ r, rationalMediatorCoefficient τ u r*((mediatorBasisFieldsRat r).1 : ℝ),
   fun j => ∑ r, rationalMediatorCoefficient τ u r*((mediatorBasisFieldsRat r).2 j : ℝ))

theorem mediatorPhysicalFieldsRat_exact (τ : ℚ) (u : Fin medD → ℚ) :
    rationalFieldPairReal (mediatorPhysicalFieldsRat τ u)=rationalMediatorFields (τ : ℝ) (fun r => (u r : ℝ)) := by
  have h (r : Fin medD) : (mediatorControlCoefficientRat τ u r : ℝ)=
      rationalMediatorCoefficient (τ : ℝ) (fun r => (u r : ℝ)) r := by
    simp only [mediatorControlCoefficientRat,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,
      centralProductRat_exact _ _ r.isLt.le,rationalMediatorCoefficient]
  apply Prod.ext
  · simp only [rationalFieldPairReal,mediatorPhysicalFieldsRat,rationalMediatorFields,Rat.cast_sum,Rat.cast_mul,h]
  · funext j
    simp only [rationalFieldPairReal,mediatorPhysicalFieldsRat,rationalMediatorFields,Rat.cast_sum,Rat.cast_mul,h]

def rationalMediatorTable (τ : ℝ) (u : Fin medD → ℝ) :=
  mediatorPhysicalControl (rationalMediatorFields τ u).1 (rationalMediatorFields τ u).2

private theorem rationalMediatorFields_sum (τ : ℝ) (u : Fin medD → ℝ) :
    auxLongitudinalFields (rationalMediatorFields τ u).1 (rationalMediatorFields τ u).2 =
      ∑ r, (rationalMediatorCoefficient τ u r : ℂ) •
        auxLongitudinalFields ((mediatorBasisFieldsRat r).1 : ℝ) (fun j => ((mediatorBasisFieldsRat r).2 j : ℝ)) := by
  exact longitudinalFields_sum_smul (q := medD) (rationalMediatorCoefficient τ u)
    (fun r => ((mediatorBasisFieldsRat r).1 : ℝ)) (fun r j => ((mediatorBasisFieldsRat r).2 j : ℝ))

private theorem rationalMediator_diagonal (τ : ℝ) (u : Fin medD → ℝ) (k : Fin (medD+1)) :
    centralControlDiagonal (centralLadder medD) mediatorRatio (τ^2) u k =
      ∑ r, rationalMediatorCoefficient τ u r*centralControlBasis mediatorRatio r k := by
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp only [centralControlBasis,centralControlDiagonal,Fin.lastCases_last,rationalMediatorCoefficient,
      mul_neg,Finset.sum_neg_distrib]
    apply congrArg Neg.neg
    exact Finset.sum_congr rfl fun r _ => by ring
  · simp [centralControlBasis,centralControlDiagonal,rationalMediatorCoefficient,mul_ite]

attribute [local irreducible] W_aux rationalAuxiliaryEndpointField mediatorBasisFieldsRat centralLadder

theorem rationalMediatorTable_parent_compression (τ : ℝ) (u : Fin medD → ℝ) :
    Matrix.reindex mediatorSectorIndex mediatorSectorIndex
      (mediatorClusterEncodingᴴ * rationalMediatorTable τ u * mediatorClusterEncoding) =
        mediatorTableOperator τ u := by
  unfold rationalMediatorTable mediatorTableOperator
  apply mediatorPhysicalControl_parent_compression
  rw [rationalMediatorFields_sum,← matrixPullback_eq_compress,map_sum]
  simp_rw [map_smul,matrixPullback_eq_compress,mediatorBasisFieldsRat_compression]
  ext i j : 1
  by_cases h : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
      ← Complex.ofReal_mul,← Complex.ofReal_sum,rationalMediator_diagonal]
  · simp [h]

theorem rationalMediatorTable_isHermitian (τ : ℝ) (u : Fin medD → ℝ) :
    (rationalMediatorTable τ u).IsHermitian := by
  unfold rationalMediatorTable mediatorPhysicalControl Matrix.IsHermitian
  simp only [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    (auxLongitudinalFields_isHermitian _ _).eq]

private def rationalMediatorBasisTable (r : Fin medD) :=
  mediatorPhysicalControl ((mediatorBasisFieldsRat r).1 : ℝ) (fun j => ((mediatorBasisFieldsRat r).2 j : ℝ))

private theorem rationalMediatorTable_sum (τ : ℝ) (u : Fin medD → ℝ) :
    rationalMediatorTable τ u =
      ∑ r, (rationalMediatorCoefficient τ u r : ℂ) • rationalMediatorBasisTable r := by
  simp only [rationalMediatorTable,rationalMediatorBasisTable,mediatorPhysicalControl,rationalMediatorFields_sum]
  ext ⟨i,k⟩ ⟨j,l⟩ : 1
  simp only [Matrix.kronecker_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.mul_sum,mul_left_comm]

def rationalMediatorNormFactor : ℝ :=
  ∑ r : Fin medD, centralProduct (centralLadder medD) r.val*opNorm (rationalMediatorBasisTable r)

private theorem centralProduct_nonneg' (r : ℕ) : 0≤centralProduct (centralLadder medD) r :=
  Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _

theorem rationalMediatorNormFactor_nonneg : 0≤rationalMediatorNormFactor := by
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (centralProduct_nonneg' _) (operatorNorm_nonneg _)

theorem rationalMediatorTable_norm (τ : ℝ) (hτ : 0<τ) (hτ₁ : τ≤1) (u : Fin medD → ℝ) :
    opNorm (rationalMediatorTable τ u)≤rationalMediatorNormFactor*tableSup u/τ^mStar := by
  rw [rationalMediatorTable_sum]
  refine (operatorNorm_sum_le _ _).trans ?_
  unfold rationalMediatorNormFactor
  rw [Finset.sum_mul,Finset.sum_div]
  refine Finset.sum_le_sum fun r _ => (operatorNorm_smul_le _ _).trans ?_
  have hC := centralProduct_nonneg' r.val
  have hD : 0<(τ^2)^r.val := pow_pos (pow_pos hτ _) _
  have hPow : τ^mStar≤(τ^2)^r.val := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hτ.le hτ₁ (by have := r.isLt; unfold mStar; omega)
  rw [Complex.norm_real,Real.norm_eq_abs,rationalMediatorCoefficient,abs_mul,abs_of_nonneg (div_nonneg hC hD.le)]
  have hN := operatorNorm_nonneg (rationalMediatorBasisTable r)
  have hS := tableSup_nonneg u
  calc
    _ ≤ (centralProduct (centralLadder medD) r.val/(τ^2)^r.val*tableSup u)*opNorm (rationalMediatorBasisTable r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_le_tableSup u r) (div_nonneg hC hD.le)) hN
    _ = (centralProduct (centralLadder medD) r.val*opNorm (rationalMediatorBasisTable r)*tableSup u)/((τ^2)^r.val) := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg hC hN) hS) (pow_pos hτ _) hPow

end
end QMA1D
