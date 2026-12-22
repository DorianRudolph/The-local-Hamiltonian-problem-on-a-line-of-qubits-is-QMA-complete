import QMA1D.MediatorCode
import QMA1D.OperatorNorm
import QMA1D.ReadoutBounds

/-! Full and code-restricted lookup-table estimates for the AI-12 mediator. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

/-- Diagonal entries of the hyperplane basis control E_r. -/
def centralControlBasis {D : ℕ} (ratio : Fin D → ℝ) (r : Fin D) : Fin (D + 1) → ℝ :=
  Fin.lastCases (-ratio r) (fun k : Fin D => if k = r then 1 else 0)

private def controlCoefficient {D : ℕ} (f : ℕ → ℂ) (τ : ℝ) (u : Fin D → ℝ) (r : Fin D) : ℝ :=
  centralProduct f r / (τ ^ 2) ^ r.val * u r

private theorem product_nonneg (f : ℕ → ℂ) (r : ℕ) : 0 ≤ centralProduct f r :=
  Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _

private theorem controlDiagonal_sum {D : ℕ} (f : ℕ → ℂ) (ratio : Fin D → ℝ)
    (τ : ℝ) (u : Fin D → ℝ) (k : Fin (D + 1)) :
    centralControlDiagonal f ratio (τ ^ 2) u k =
      ∑ r : Fin D, controlCoefficient f τ u r * centralControlBasis ratio r k := by
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp only [centralControlBasis, centralControlDiagonal, Fin.lastCases_last, controlCoefficient,
      mul_neg, Finset.sum_neg_distrib]
    apply congrArg Neg.neg
    exact Finset.sum_congr rfl fun r _ => by ring
  · simp [centralControlBasis, centralControlDiagonal, controlCoefficient, mul_ite]

private theorem controlDiagonal_sum_matrix {ι : Type*} [DecidableEq ι] {D : ℕ}
    (f : ℕ → ℂ) (ratio : Fin D → ℝ) (τ : ℝ) (u : Fin D → ℝ) (k : ι → Fin (D + 1)) :
    Matrix.diagonal (fun i => (centralControlDiagonal f ratio (τ ^ 2) u (k i) : ℂ)) =
      ∑ r : Fin D, (controlCoefficient f τ u r : ℂ) •
        Matrix.diagonal (fun i => (centralControlBasis ratio r (k i) : ℂ)) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      ← Complex.ofReal_mul, ← Complex.ofReal_sum, controlDiagonal_sum]
  · simp [h]

private theorem sectorDirectSum_diagonal {s d : ℕ} (a : Fin s → Fin d → ℂ) :
    sectorDirectSum (fun j => Matrix.diagonal (a j)) =
      Matrix.diagonal (fun i => a (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2) := by
  have h : sectorMatrix (fun j => Matrix.diagonal (a j)) =
      Matrix.diagonal (fun x : Fin s × Fin d => a x.1 x.2) := by
    ext ⟨i, r⟩ ⟨j, c⟩
    by_cases hij : i = j <;> by_cases hrc : r = c <;>
      simp [sectorMatrix, Matrix.diagonal_apply, hij, hrc]
  rw [sectorDirectSum, h, Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  rfl

private def centralSectorControl {s D : ℕ} (ratio : Fin D → ℝ) (r : Fin D) :
    Matrix (Fin (s * (D + 1))) (Fin (s * (D + 1))) ℂ :=
  sectorDirectSum (fun _ => Matrix.diagonal (fun k => (centralControlBasis ratio r k : ℂ)))

private theorem centralSectorControl_norm {s D : ℕ} [NeZero s] (ratio : Fin D → ℝ) (r : Fin D) :
    opNorm (centralSectorControl (s := s) ratio r) ≤ 1 + |ratio r| := by
  rw [centralSectorControl, sectorDirectSum_diagonal]
  apply operatorNorm_diagonal_le _ (by positivity)
  intro i
  rw [Complex.norm_real, Real.norm_eq_abs]
  generalize (finProdFinEquiv.symm i).2 = k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp only [centralControlBasis, Fin.lastCases_last, abs_neg]
    linarith
  · simp only [centralControlBasis, Fin.lastCases_castSucc]
    split
    · simpa only [abs_one] using le_add_of_nonneg_right (abs_nonneg (ratio r))
    · simpa only [abs_zero] using add_nonneg zero_le_one (abs_nonneg (ratio r))

private theorem centralState_occupation_le {D : ℕ} (f : ℕ → ℂ) (z : ℂ)
    {A τ : ℝ} (hz : Complex.normSq z ≤ A * τ ^ 2)
    (k : Fin (D + 1)) :
    Complex.normSq (centralState D f z k) ≤ (A ^ k.val / centralProduct f k) * (τ ^ k.val) ^ 2 := by
  have hz₀ := Complex.normSq_nonneg z
  have hZ := centralPartition_ge_one D f hz₀
  have hc := product_nonneg f k
  rw [centralState_occupation]
  calc
    _ ≤ Complex.normSq z ^ k.val / centralProduct f k :=
      div_le_self (div_nonneg (pow_nonneg hz₀ _) hc) hZ
    _ ≤ (A * τ ^ 2) ^ k.val / centralProduct f k :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ hz₀ hz _) hc
    _ = _ := by
      rw [mul_pow, ← pow_mul τ, Nat.mul_comm 2 k.val, pow_mul τ, mul_div_right_comm]

private theorem centralControlBasis_action_sq {D : ℕ} (ratio : Fin D → ℝ) (r : Fin D)
    (ψ : Fin (D + 1) → ℂ) :
    vecNormSq ((Matrix.diagonal (fun k => (centralControlBasis ratio r k : ℂ))).mulVec ψ) =
      Complex.normSq (ψ r.castSucc) + (ratio r) ^ 2 * Complex.normSq (ψ (Fin.last D)) := by
  rw [vecNormSq_sum_normSq, Fin.sum_univ_castSucc]
  simp only [Matrix.mulVec_diagonal, Complex.normSq_mul, centralControlBasis,
    Fin.lastCases_castSucc, Fin.lastCases_last]
  rw [Finset.sum_eq_single r]
  · simp only [Complex.normSq_ofReal, ite_true, one_mul]
    ring
  · intro j _ hj
    simp [hj]
  · simp

private def centralControlCodeFactor {D : ℕ} (f : ℕ → ℂ) (ratio : Fin D → ℝ) (A : ℝ) (r : Fin D) :
    ℝ :=
  A ^ r.val / centralProduct f r + (ratio r) ^ 2 * (A ^ D / centralProduct f D)

private theorem centralControlCodeFactor_nonneg {D : ℕ} (f : ℕ → ℂ) (ratio : Fin D → ℝ)
    {A : ℝ} (hA : 0 ≤ A) (r : Fin D) : 0 ≤ centralControlCodeFactor f ratio A r :=
  add_nonneg (div_nonneg (pow_nonneg hA _) (product_nonneg _ _))
    (mul_nonneg (sq_nonneg _) (div_nonneg (pow_nonneg hA _) (product_nonneg _ _)))

private theorem centralControlBasis_on_state_sq_le {D : ℕ} (f : ℕ → ℂ) (ratio : Fin D → ℝ)
    {A τ : ℝ} (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (r : Fin D) (z : ℂ)
    (hz : Complex.normSq z ≤ A * τ ^ 2) :
    vecNormSq ((Matrix.diagonal (fun k => (centralControlBasis ratio r k : ℂ))).mulVec
      (centralState D f z)) ≤ centralControlCodeFactor f ratio A r * (τ ^ r.val) ^ 2 := by
  have htop : (τ ^ D) ^ 2 ≤ (τ ^ r.val) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg hτ _) (pow_le_pow_of_le_one hτ hτ₁ r.isLt.le) _
  have hdiv : 0 ≤ A ^ D / centralProduct f D :=
    div_nonneg (pow_nonneg hA _) (product_nonneg f D)
  have hcast := centralState_occupation_le f z hz r.castSucc
  have hlast := centralState_occupation_le f z hz (Fin.last D)
  simp only [Fin.val_castSucc] at hcast
  simp only [Fin.val_last] at hlast
  rw [centralControlBasis_action_sq]
  calc
    _ ≤ A ^ r.val / centralProduct f r * (τ ^ r.val) ^ 2 +
        (ratio r) ^ 2 * ((A ^ D / centralProduct f D) * (τ ^ r.val) ^ 2) :=
      add_le_add hcast (mul_le_mul_of_nonneg_left
        (hlast.trans (mul_le_mul_of_nonneg_left htop hdiv)) (sq_nonneg _))
    _ = _ := by unfold centralControlCodeFactor; ring

private theorem centralSectorControl_on_code_norm {D s : ℕ} (hs : 0 < s) (f : ℕ → ℂ) (ratio : Fin D → ℝ)
    (z : Fin s → ℂ) {A τ : ℝ} (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hz : ∀ j, Complex.normSq (z j) ≤ A * τ ^ 2) (r : Fin D) :
    opNorm (centralSectorControl (s := s) ratio r *
      sectorColumns (fun j => centralState D f (z j))) ≤
      Real.sqrt (centralControlCodeFactor f ratio A r) * τ ^ r.val := by
  rw [centralSectorControl, sectorDirectSum_mul_columns]
  have hnon := centralControlCodeFactor_nonneg f ratio hA r
  have hscale : Real.sqrt (centralControlCodeFactor f ratio A r * (τ ^ r.val) ^ 2) =
      Real.sqrt (centralControlCodeFactor f ratio A r) * τ ^ r.val := by
    rw [Real.sqrt_mul hnon, Real.sqrt_sq (pow_nonneg hτ _)]
  rw [← hscale]
  exact sectorColumns_opNorm_le hs _ _ (fun j =>
    centralControlBasis_on_state_sq_le f ratio hA hτ hτ₁ r (z j) (hz j))

private theorem controlCoefficient_abs_eq {D : ℕ} (f : ℕ → ℂ) (τ : ℝ)
    (u : Fin D → ℝ) (r : Fin D) :
    |controlCoefficient f τ u r| = centralProduct f r * |u r| / τ ^ (2 * r.val) := by
  rw [controlCoefficient, abs_mul, abs_div, abs_of_nonneg (product_nonneg f r),
    abs_of_nonneg (pow_nonneg (sq_nonneg τ) _), div_mul_eq_mul_div, pow_mul]

private theorem controlCoefficient_full_le {D : ℕ} (f : ℕ → ℂ) {τ B : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (u : Fin D → ℝ) (hB : 0 ≤ B)
    (hu : ∀ r, |u r| ≤ B) (r : Fin D) :
    |controlCoefficient f τ u r| ≤ centralProduct f r * B / τ ^ (2 * (D - 1)) := by
  have hr : r.val ≤ D - 1 := by have := r.isLt; omega
  rw [controlCoefficient_abs_eq f τ]
  calc
    _ ≤ centralProduct f r * B / τ ^ (2 * r.val) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hu r) (product_nonneg f r))
        (pow_nonneg hτ.le _)
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (product_nonneg f r) hB) (pow_pos hτ _)
      (pow_le_pow_of_le_one hτ.le hτ₁ (Nat.mul_le_mul_left 2 hr))

private theorem controlCoefficient_restricted_le {D : ℕ} (f : ℕ → ℂ) {τ B : ℝ}
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (u : Fin D → ℝ) (hB : 0 ≤ B)
    (hu : ∀ r, |u r| ≤ B) (r : Fin D) :
    |controlCoefficient f τ u r| * τ ^ r.val ≤ centralProduct f r * B / τ ^ (D - 1) := by
  have hr : r.val ≤ D - 1 := by have := r.isLt; omega
  rw [controlCoefficient_abs_eq f τ]
  calc
    _ = centralProduct f r * |u r| / τ ^ r.val := by
      rw [Nat.mul_comm 2 r.val, pow_mul]
      field_simp [pow_ne_zero _ hτ.ne']
    _ ≤ centralProduct f r * B / τ ^ r.val :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hu r) (product_nonneg f r))
        (pow_nonneg hτ.le _)
    _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg (product_nonneg f r) hB) (pow_pos hτ _)
      (pow_le_pow_of_le_one hτ.le hτ₁ hr)

private theorem opNorm_scaled_sum_le {ι κ α : Type*} [Fintype ι] [Fintype κ]
    [Fintype α] [DecidableEq κ] [Nonempty κ] (c : α → ℝ) (A : α → Matrix ι κ ℂ) :
    opNorm (∑ r, (c r : ℂ) • A r) ≤ ∑ r, |c r| * opNorm (A r) := by
  refine (operatorNorm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun r _ => ?_)
  simpa only [Complex.norm_real, Real.norm_eq_abs] using operatorNorm_smul_le (c r : ℂ) (A r)

private theorem controlSum_full_le {D : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Nonempty κ] (f : ℕ → ℂ) {τ B : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (u : Fin D → ℝ) (hB : 0 ≤ B) (hu : ∀ r, |u r| ≤ B)
    (E : Fin D → Matrix ι κ ℂ) (M : Fin D → ℝ) (hM : ∀ r, opNorm (E r) ≤ M r) :
    opNorm (∑ r, (controlCoefficient f τ u r : ℂ) • E r) ≤
      (∑ r : Fin D, centralProduct f r * M r) * B / τ ^ (2 * (D - 1)) := by
  refine (opNorm_scaled_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r : Fin D, (centralProduct f r * M r) * (B / τ ^ (2 * (D - 1))) := by
      refine Finset.sum_le_sum fun r _ => ?_
      have hcoeff := controlCoefficient_full_le f hτ hτ₁ u hB hu r
      have h := mul_le_mul hcoeff (hM r) (operatorNorm_nonneg (E r))
        ((abs_nonneg _).trans hcoeff)
      exact h.trans_eq (by ring)
    _ = _ := by rw [← Finset.sum_mul]; ring

private theorem controlSum_restricted_le {D : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] [Nonempty κ] (f : ℕ → ℂ) {τ B : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    (u : Fin D → ℝ) (hB : 0 ≤ B) (hu : ∀ r, |u r| ≤ B)
    (E : Fin D → Matrix ι κ ℂ) (M : Fin D → ℝ)
    (hM₀ : ∀ r, 0 ≤ M r) (hM : ∀ r, opNorm (E r) ≤ M r * τ ^ r.val) :
    opNorm (∑ r, (controlCoefficient f τ u r : ℂ) • E r) ≤
      (∑ r : Fin D, centralProduct f r * M r) * B / τ ^ (D - 1) := by
  refine (opNorm_scaled_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r : Fin D, (centralProduct f r * M r) * (B / τ ^ (D - 1)) := by
      refine Finset.sum_le_sum fun r _ => ?_
      calc
        _ ≤ |controlCoefficient f τ u r| * (M r * τ ^ r.val) :=
          mul_le_mul_of_nonneg_left (hM r) (abs_nonneg _)
        _ = M r * (|controlCoefficient f τ u r| * τ ^ r.val) := by ring
        _ ≤ M r * (centralProduct f r * B / τ ^ (D - 1)) :=
          mul_le_mul_of_nonneg_left (controlCoefficient_restricted_le f hτ hτ₁ u hB hu r) (hM₀ r)
        _ = _ := by ring
    _ = _ := by rw [← Finset.sum_mul]; ring

private theorem centralSectorControl_sum_eq {s D : ℕ} (f : ℕ → ℂ) (ratio : Fin D → ℝ)
    (τ : ℝ) (u : Fin D → ℝ) :
    sectorDirectSum (s := s) (fun _ => Matrix.diagonal (fun k =>
      (centralControlDiagonal f ratio (τ ^ 2) u k : ℂ))) =
    ∑ r : Fin D, (controlCoefficient f τ u r : ℂ) • centralSectorControl (s := s) ratio r := by
  rw [sectorDirectSum_diagonal]
  simp_rw [centralSectorControl, sectorDirectSum_diagonal]
  exact controlDiagonal_sum_matrix f ratio τ u (fun i => (finProdFinEquiv.symm i).2)

attribute [local irreducible] centralLadder mediatorRatio centralState centralTerminalCorrection

/-- Fixed parent-space constant for the full control. -/
def mediatorFullNormFactor : ℝ :=
  ∑ r : Fin medD, centralProduct (centralLadder medD) r * (1 + |mediatorRatio r|)

/-- Fixed constant for the action of the control on the recurrence code. -/
def mediatorRestrictedNormFactor : ℝ :=
  ∑ r : Fin medD, centralProduct (centralLadder medD) r *
    Real.sqrt (centralControlCodeFactor (centralLadder medD) mediatorRatio 18 r)

theorem mediatorTable_isHermitian (τ : ℝ) (u : Fin medD → ℝ) :
    (mediatorTableOperator τ u).IsHermitian := by
  rw [mediatorTableOperator, sectorDirectSum_diagonal]
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  funext i
  exact Complex.conj_ofReal _

theorem mediatorTable_full_norm_bound (τ : ℝ) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (u : Fin medD → ℝ) :
    opNorm (mediatorTableOperator τ u) ≤ mediatorFullNormFactor * tableSup u / τ ^ mStar := by
  unfold mediatorTableOperator
  rw [centralSectorControl_sum_eq]
  exact controlSum_full_le _ hτ hτ₁ u (tableSup_nonneg u) (abs_le_tableSup u)
    (centralSectorControl (s := medD) mediatorRatio) (fun r => 1 + |mediatorRatio r|)
    (centralSectorControl_norm mediatorRatio)

theorem mediatorTable_restricted_norm_bound (τ : ℝ) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (u : Fin medD → ℝ) :
    opNorm (mediatorTableOperator τ u * (mediatorCode τ).proj) ≤
      mediatorRestrictedNormFactor * tableSup u / τ ^ (medD - 1) := by
  refine (opNorm_mul_projection_le _ _).trans ?_
  unfold mediatorTableOperator
  rw [centralSectorControl_sum_eq, Matrix.sum_mul]
  simp_rw [Matrix.smul_mul]
  apply controlSum_restricted_le (centralLadder medD) hτ hτ₁ u (tableSup_nonneg u) (abs_le_tableSup u)
    _ (fun r => Real.sqrt (centralControlCodeFactor (centralLadder medD) mediatorRatio 18 r))
    (fun _ => Real.sqrt_nonneg _)
  intro r
  exact centralSectorControl_on_code_norm (s := medD) (by decide)
    (centralLadder medD) mediatorRatio (mediatorDrive τ) (by norm_num) hτ.le hτ₁
    (mediatorDrive_normSq_le τ) r

private theorem mediatorBasisFields_exists (r : Fin medD) :
    ∃ p : ℝ × (Fin medD → ℝ),
      compress (W_aux medWeights medWeights_spec.1) (auxLongitudinalFields p.1 p.2) =
        Matrix.diagonal (fun k => (centralControlBasis mediatorRatio r k : ℂ)) := by
  obtain ⟨c₀, c, hc⟩ := mediatorControl_lift r
  exact ⟨⟨c₀, c⟩, hc⟩

private def mediatorBasisFields (r : Fin medD) : ℝ × (Fin medD → ℝ) :=
  Classical.choose (mediatorBasisFields_exists r)

private theorem mediatorBasisFields_compression (r : Fin medD) :
    compress (W_aux medWeights medWeights_spec.1)
      (auxLongitudinalFields (mediatorBasisFields r).1 (mediatorBasisFields r).2) =
        Matrix.diagonal (fun k => (centralControlBasis mediatorRatio r k : ℂ)) :=
  Classical.choose_spec (mediatorBasisFields_exists r)

theorem longitudinalFields_sum_smul {ι : Type*} [Fintype ι] {q : ℕ}
    (a c₀ : ι → ℝ) (c : ι → Fin q → ℝ) :
    auxLongitudinalFields (∑ r, a r * c₀ r) (fun p => ∑ r, a r * c r p) =
      ∑ r, (a r : ℂ) • auxLongitudinalFields (c₀ r) (c r) := by
  simp only [auxLongitudinalFields, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul,
    smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

/-- Physical field coefficients obtained by scaling fixed lifts of the hyperplane basis. -/
def mediatorPhysicalFields (τ : ℝ) (u : Fin medD → ℝ) : ℝ × (Fin medD → ℝ) :=
  (∑ r, controlCoefficient (centralLadder medD) τ u r * (mediatorBasisFields r).1,
    fun p => ∑ r, controlCoefficient (centralLadder medD) τ u r * (mediatorBasisFields r).2 p)

/-- The physical lookup-table Hamiltonian, with identity on the outer blocks. -/
def mediatorPhysicalTable (τ : ℝ) (u : Fin medD → ℝ) :=
  mediatorPhysicalControl (mediatorPhysicalFields τ u).1 (mediatorPhysicalFields τ u).2

private theorem longitudinalFields_isHermitian {q : ℕ} (c₀ : ℝ) (c : Fin q → ℝ) :
    (auxLongitudinalFields c₀ c).IsHermitian := by
  unfold auxLongitudinalFields
  apply Matrix.IsHermitian.add (Matrix.isHermitian_one.smul (Complex.conj_ofReal c₀))
  have hNumber (p : Fin q) : (physicalAuxNumber p).IsHermitian := by
    rw [physicalAuxNumber_subsets]
    apply Matrix.IsHermitian.reindex
    apply Matrix.isHermitian_diagonal_of_self_adjoint
    funext s
    by_cases h : p ∈ s <;> simp [h]
  unfold Matrix.IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl fun p _ =>
    ((hNumber p).smul (Complex.conj_ofReal (c p))).eq

theorem mediatorPhysicalTable_isHermitian (τ : ℝ) (u : Fin medD → ℝ) :
    (mediatorPhysicalTable τ u).IsHermitian := by
  unfold mediatorPhysicalTable mediatorPhysicalControl Matrix.IsHermitian
  simp only [conjTranspose_kronecker, conjTranspose_one,
    (longitudinalFields_isHermitian _ _).eq]

private theorem mediatorPhysicalTable_sum (τ : ℝ) (u : Fin medD → ℝ) :
    mediatorPhysicalTable τ u =
      ∑ r : Fin medD, (controlCoefficient (centralLadder medD) τ u r : ℂ) •
        mediatorPhysicalControl (mediatorBasisFields r).1 (mediatorBasisFields r).2 := by
  unfold mediatorPhysicalTable mediatorPhysicalFields
  simp only [mediatorPhysicalControl, longitudinalFields_sum_smul]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

attribute [local irreducible] W_aux

theorem mediatorPhysicalTable_parent_compression (τ : ℝ) (u : Fin medD → ℝ) :
    Matrix.reindex mediatorSectorIndex mediatorSectorIndex
      (mediatorClusterEncodingᴴ * mediatorPhysicalTable τ u * mediatorClusterEncoding) =
        mediatorTableOperator τ u := by
  unfold mediatorPhysicalTable mediatorTableOperator
  apply mediatorPhysicalControl_parent_compression
  rw [mediatorPhysicalFields, longitudinalFields_sum_smul, ← matrixPullback_eq_compress, map_sum]
  simp_rw [map_smul, matrixPullback_eq_compress, mediatorBasisFields_compression]
  exact (controlDiagonal_sum_matrix (centralLadder medD) mediatorRatio τ u id).symm

/-- Fixed physical-space constant for the full control. -/
def mediatorPhysicalNormFactor : ℝ :=
  ∑ r : Fin medD, centralProduct (centralLadder medD) r *
    opNorm (mediatorPhysicalControl (mediatorBasisFields r).1 (mediatorBasisFields r).2)

private local instance : Nonempty (Fin (2 ^ medD)) :=
  ⟨⟨0, pow_pos (by decide : 0 < (2 : ℕ)) medD⟩⟩

theorem mediatorPhysicalTable_norm_bound (τ : ℝ) (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (u : Fin medD → ℝ) :
    opNorm (mediatorPhysicalTable τ u) ≤ mediatorPhysicalNormFactor * tableSup u / τ ^ mStar := by
  rw [mediatorPhysicalTable_sum]
  exact controlSum_full_le (centralLadder medD) hτ hτ₁ u (tableSup_nonneg u) (abs_le_tableSup u)
    (fun r => mediatorPhysicalControl (mediatorBasisFields r).1 (mediatorBasisFields r).2) _
    (fun _ => le_rfl)

private def mediatorReadoutCorrection (r : Fin medD) : ℝ :=
  mediatorRatio r * centralProduct (centralLadder medD) r / centralProduct (centralLadder medD) medD

/-- A concrete threshold for the squared drive in the bounded table solution. -/
def mediatorReadoutRadius : ℝ := centralReadoutRadius mediatorAddress mediatorReadoutCorrection 18

section

attribute [local irreducible] centralReadoutRadius mediatorReadoutCorrection mediatorAddress

private theorem readout_limit_nonneg : (0 : ℝ) ≤ 18 := by norm_num

theorem mediatorReadoutRadius_pos : 0 < mediatorReadoutRadius := by
  unfold mediatorReadoutRadius
  exact centralReadoutRadius_pos mediatorAddress mediatorReadoutCorrection readout_limit_nonneg

end

theorem mediatorReadoutRadius_le_one : mediatorReadoutRadius ≤ 1 :=
  centralReadoutRadius_le_one mediatorAddress mediatorReadoutCorrection (by norm_num : (0 : ℝ) ≤ 18)

/-- Uniform bound for the unscaled table coefficients per unit input table norm. -/
def mediatorReadoutNormFactor : ℝ :=
  2 * inverseVandermondeMass mediatorAddress * centralPartition medD (centralLadder medD) 18

private theorem mediatorAddress_bounds (j : Fin medD) : 0 ≤ mediatorAddress j ∧ mediatorAddress j ≤ 18 := by
  have h : Complex.normSq (mediatorDrive 1 j) = mediatorAddress j := by
    simpa only [one_pow, one_mul] using mediatorDrive_normSq 1 j
  rw [← h]
  exact ⟨Complex.normSq_nonneg _, by simpa only [one_pow, mul_one] using mediatorDrive_normSq_le 1 j⟩

theorem mediatorReadout_bounded_solution (τ : ℝ) (hτ : 0 < τ) (hsmall : τ ^ 2 ≤ mediatorReadoutRadius)
    (g : Fin medD → ℝ) :
    ∃! u, centralExpectedTable (centralLadder medD) mediatorRatio (mediatorDrive τ) (τ ^ 2) u = g ∧
      tableSup u ≤ mediatorReadoutNormFactor * tableSup g := by
  have heq (u : Fin medD → ℝ) :
      centralExpectedTable (centralLadder medD) mediatorRatio (mediatorDrive τ) (τ ^ 2) u =
        (centralReadout (centralLadder medD) mediatorAddress mediatorReadoutCorrection (τ ^ 2)).mulVec u := by
    funext j
    unfold centralExpectedTable Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [centralReadout_entry (centralLadder medD) (fun _ hr => centralLadder_ne_zero hr)
      (pow_ne_zero 2 hτ.ne') mediatorAddress mediatorRatio j r _ (mediatorDrive_normSq τ j)]
    rfl
  simp_rw [heq]
  exact centralReadout_bounded_synthesis (D := medD) (by decide) (centralLadder medD)
    mediatorAddress mediatorReadoutCorrection (sectorAddr_injective.comp finProdFinEquiv.symm.injective)
    (by norm_num) mediatorAddress_bounds (sq_nonneg τ) hsmall g

private theorem centralExpectedTable_injective_of_surj {D : ℕ} (f : ℕ → ℂ) (c : Fin D → ℝ)
    (z : Fin D → ℂ) (h : ℝ) (hs : Function.Surjective (centralExpectedTable f c z h)) :
    Function.Injective (centralExpectedTable f c z h) := by
  let A : Matrix (Fin D) (Fin D) ℝ := Matrix.of fun j r =>
    centralProduct f r.val/h^r.val *
      (Complex.normSq (centralState D f (z j) r.castSucc) -
        c r*Complex.normSq (centralState D f (z j) (Fin.last D)))
  have he (u : Fin D → ℝ) : centralExpectedTable f c z h u=A.mulVecLin u := rfl
  have ha : Function.Surjective A.mulVecLin := fun g => by
    obtain ⟨u,hu⟩ := hs g
    exact ⟨u,(he u).symm.trans hu⟩
  have hi := LinearMap.injective_iff_surjective.mpr ha
  intro u v huv
  exact hi ((he u).symm.trans (huv.trans (he v)))

/-- The expected table determines all mediator readout coefficients at the certified drive. -/
theorem mediatorReadout_injective (τ : ℝ) (hτ : 0<τ) (hsmall : τ^2≤mediatorReadoutRadius) :
    Function.Injective (centralExpectedTable (centralLadder medD) mediatorRatio (mediatorDrive τ) (τ^2)) := by
  apply centralExpectedTable_injective_of_surj
  intro g
  obtain ⟨u,⟨hu,_⟩,_⟩ := mediatorReadout_bounded_solution τ hτ hsmall g
  exact ⟨u,hu⟩

/-- Exact lookup-table synthesis with uniform full and code-restricted norm bounds. -/
theorem mediatorNormControlled_table_synthesis_with_readout (τ : ℝ) (hτ : 0 < τ)
    (hsmall : τ ^ 2 ≤ mediatorReadoutRadius) (g : Fin medD → ℝ) :
    ∃ u : Fin medD → ℝ,
      centralExpectedTable (centralLadder medD) mediatorRatio (mediatorDrive τ) (τ^2) u=g ∧
      tableSup u≤mediatorReadoutNormFactor*tableSup g ∧
      compress (mediatorCode τ) (mediatorTableOperator τ u) =
        Matrix.diagonal (fun j => (g j : ℂ)) ∧
      Matrix.reindex mediatorSectorIndex mediatorSectorIndex
        (mediatorClusterEncodingᴴ * mediatorPhysicalTable τ u * mediatorClusterEncoding) =
          mediatorTableOperator τ u ∧
      opNorm (mediatorTableOperator τ u) ≤
        (mediatorFullNormFactor * mediatorReadoutNormFactor) * tableSup g / τ ^ mStar ∧
      opNorm (mediatorPhysicalTable τ u) ≤
        (mediatorPhysicalNormFactor * mediatorReadoutNormFactor) * tableSup g / τ ^ mStar ∧
      opNorm (mediatorTableOperator τ u * (mediatorCode τ).proj) ≤
        (mediatorRestrictedNormFactor * mediatorReadoutNormFactor) * tableSup g / τ ^ (medD - 1) := by
  obtain ⟨u, ⟨htable, hu⟩, _⟩ := mediatorReadout_bounded_solution τ hτ hsmall g
  have hτ₁ : τ ≤ 1 := (sq_le_sq₀ hτ.le zero_le_one).mp
    (by simpa only [one_pow] using hsmall.trans mediatorReadoutRadius_le_one)
  have scale (M : ℝ) (hM : 0 ≤ M) (k : ℕ) :
      M * tableSup u / τ ^ k ≤ (M * mediatorReadoutNormFactor) * tableSup g / τ ^ k := by
    rw [mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu hM) (pow_nonneg hτ.le _)
  have hfull : 0 ≤ mediatorFullNormFactor := Finset.sum_nonneg fun r _ =>
    mul_nonneg (product_nonneg _ _) (add_nonneg zero_le_one (abs_nonneg _))
  have hphys : 0 ≤ mediatorPhysicalNormFactor := Finset.sum_nonneg fun r _ =>
    mul_nonneg (product_nonneg _ _) (operatorNorm_nonneg _)
  have hrest : 0 ≤ mediatorRestrictedNormFactor := Finset.sum_nonneg fun r _ =>
    mul_nonneg (product_nonneg _ _) (Real.sqrt_nonneg _)
  refine ⟨u, htable, hu, ?_, mediatorPhysicalTable_parent_compression τ u,
    (mediatorTable_full_norm_bound τ hτ hτ₁ u).trans (scale _ hfull _),
    (mediatorPhysicalTable_norm_bound τ hτ hτ₁ u).trans (scale _ hphys _),
    (mediatorTable_restricted_norm_bound τ hτ hτ₁ u).trans (scale _ hrest _)⟩
  rw [mediatorCode_table_compression, htable]

theorem mediatorNormControlled_table_synthesis (τ : ℝ) (hτ : 0 < τ)
    (hsmall : τ ^ 2 ≤ mediatorReadoutRadius) (g : Fin medD → ℝ) :
    ∃ u : Fin medD → ℝ,
      compress (mediatorCode τ) (mediatorTableOperator τ u) =
        Matrix.diagonal (fun j => (g j : ℂ)) ∧
      Matrix.reindex mediatorSectorIndex mediatorSectorIndex
        (mediatorClusterEncodingᴴ * mediatorPhysicalTable τ u * mediatorClusterEncoding) =
          mediatorTableOperator τ u ∧
      opNorm (mediatorTableOperator τ u) ≤
        (mediatorFullNormFactor * mediatorReadoutNormFactor) * tableSup g / τ ^ mStar ∧
      opNorm (mediatorPhysicalTable τ u) ≤
        (mediatorPhysicalNormFactor * mediatorReadoutNormFactor) * tableSup g / τ ^ mStar ∧
      opNorm (mediatorTableOperator τ u * (mediatorCode τ).proj) ≤
        (mediatorRestrictedNormFactor * mediatorReadoutNormFactor) * tableSup g / τ ^ (medD - 1) := by
  obtain ⟨u,_,_,h⟩ := mediatorNormControlled_table_synthesis_with_readout τ hτ hsmall g
  exact ⟨u,h⟩

end
end QMA1D
