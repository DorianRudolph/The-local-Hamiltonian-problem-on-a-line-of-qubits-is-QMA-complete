import QMA1D.SectorCode
import QMA1D.CentralGap
import QMA1D.MediatorPhysical

/-! The mediator recurrence code inside the physical parent ground spaces. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

/-- The unit vacuum vector in occupation coordinates. -/
def centralVacuum (D : ℕ) : Fin (D + 1) → ℂ := Pi.single 0 1

theorem centralVacuum_norm (D : ℕ) : vecNormSq (centralVacuum D) = 1 := by
  rw [vecNormSq_sum_normSq, Fin.sum_univ_succ]
  simp [centralVacuum, Fin.succ_ne_zero]

private theorem centralState_vacuum_sq_le (D : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    vecNormSq (centralState D f z - centralVacuum D) ≤
      centralPartition D f (Complex.normSq z) - 1 := by
  let Z := centralPartition D f (Complex.normSq z)
  let a := Real.sqrt Z
  let φ := centralState D f z
  have hZ : 1 ≤ Z := centralPartition_ge_one D f (Complex.normSq_nonneg z)
  have ha : 1 ≤ a := by
    change (1 : ℝ) ≤ Real.sqrt Z
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hZ
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hφ0 : φ 0 = ((1 / a : ℝ) : ℂ) := by
    simp only [φ, a, Z, centralState, Fin.val_zero, centralAmplitude_zero, Complex.ofReal_div,
      Complex.ofReal_one]
  have hφnorm : vecNormSq φ = 1 := centralState_norm D f z
  rw [vecNormSq_sum_normSq, Fin.sum_univ_succ] at hφnorm
  rw [hφ0, Complex.normSq_ofReal] at hφnorm
  change vecNormSq (φ - centralVacuum D) ≤ Z - 1
  have hdist : vecNormSq (φ - centralVacuum D) = 2 - 2 / a := by
    rw [vecNormSq_sum_normSq, Fin.sum_univ_succ]
    simp [Pi.sub_apply, centralVacuum, Fin.succ_ne_zero, hφ0]
    have hreal : ((a⁻¹ : ℝ) : ℂ) - 1 = ((a⁻¹ - 1 : ℝ) : ℂ) := by
      simp only [Complex.ofReal_sub, Complex.ofReal_one]
    rw [← Complex.ofReal_inv, hreal, Complex.normSq_ofReal]
    simp only [div_eq_mul_inv, one_mul] at hφnorm ⊢
    nlinarith
  rw [hdist]
  calc
    _ = 2 * (a - 1) / a := by field_simp [ha0.ne']
    _ ≤ 2 * (a - 1) := div_le_self (by linarith) ha
    _ ≤ a ^ 2 - 1 := by nlinarith [sq_nonneg (a - 1)]
    _ = _ := by rw [Real.sq_sqrt (zero_le_one.trans hZ)]

/-- A fixed bound for the excess in the partition sum when the squared drive
is at most A times the squared contact strength. -/
def centralVacuumFactor (D : ℕ) (f : ℕ → ℂ) (A : ℝ) : ℝ :=
  ∑ r : Fin D, A ^ (r.val + 1) / centralProduct f (r.val + 1)

theorem centralVacuumFactor_nonneg (D : ℕ) (f : ℕ → ℂ) {A : ℝ} (hA : 0 ≤ A) :
    0 ≤ centralVacuumFactor D f A :=
  Finset.sum_nonneg fun _ _ =>
    div_nonneg (pow_nonneg hA _) (Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _)

private theorem centralPartition_excess_le (D : ℕ) (f : ℕ → ℂ) {x A τ : ℝ}
    (hx : 0 ≤ x) (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hdrive : x ≤ A * τ ^ 2) :
    centralPartition D f x - 1 ≤ centralVacuumFactor D f A * τ ^ 2 := by
  have hτsq : τ ^ 2 ≤ 1 := by nlinarith
  have hxA : x ≤ A := hdrive.trans (mul_le_of_le_one_right hA hτsq)
  unfold centralPartition centralVacuumFactor
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, centralProduct, Finset.range_zero, Finset.prod_empty,
    div_one, Fin.val_succ, add_sub_cancel_left, Finset.sum_mul]
  refine Finset.sum_le_sum fun r _ => ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (Finset.prod_nonneg fun q _ => Complex.normSq_nonneg (f q))
  rw [pow_succ x, pow_succ A]
  simpa only [mul_assoc] using
    mul_le_mul (pow_le_pow_left₀ hx hxA r.val) hdrive hx (pow_nonneg hA r.val)

theorem centralState_vacuum_sq_bound (D : ℕ) (f : ℕ → ℂ) (z : ℂ) {A τ : ℝ}
    (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (hz : Complex.normSq z ≤ A * τ ^ 2) :
    vecNormSq (centralState D f z - centralVacuum D) ≤ centralVacuumFactor D f A * τ ^ 2 :=
  (centralState_vacuum_sq_le D f z).trans
    (centralPartition_excess_le D f (Complex.normSq_nonneg z) hA hτ hτ₁ hz)

attribute [local irreducible] centralLadder centralTerminalCorrection centralState

/-- The state in sector j at contact strength τ. -/
def mediatorSectorState (τ : ℝ) (j : Fin medD) : Fin (medD + 1) → ℂ :=
  centralState medD (centralLadder medD) (mediatorDrive τ j)

theorem mediatorSectorState_norm (τ : ℝ) (j : Fin medD) :
    vecNormSq (mediatorSectorState τ j) = 1 :=
  centralState_norm _ _ _

/-- The cluster recurrence isometry W_c. -/
def mediatorCode (τ : ℝ) : Isometry (medD * (medD + 1)) medD :=
  sectorIsometry (mediatorSectorState τ) (mediatorSectorState_norm τ)

/-- The sector-preserving vacuum isometry J_c. -/
def mediatorVacuum : Isometry (medD * (medD + 1)) medD :=
  sectorIsometry (fun _ => centralVacuum medD) (fun _ => centralVacuum_norm _)

/-- The cluster interior-row comparison L_c. -/
def mediatorComparison (τ : ℝ) : Matrix (Fin (medD * (medD + 1))) (Fin (medD * (medD + 1))) ℂ :=
  sectorDirectSum (fun j => centralComparison medD (centralLadder medD) (mediatorDrive τ j))

/-- The corrected physical cluster on the parent code S_c. -/
def mediatorSquare (τ : ℝ) : Matrix (Fin (medD * (medD + 1))) (Fin (medD * (medD + 1))) ℂ :=
  sectorDirectSum (fun j => centralPhysical medD (centralLadder medD) (mediatorDrive τ j)
    (centralTerminalCorrection medD))

theorem mediatorComparison_kills_code (τ : ℝ) : mediatorComparison τ * (mediatorCode τ).mat = 0 := by
  change sectorDirectSum _ * sectorColumns (mediatorSectorState τ) = 0
  rw [sectorDirectSum_mul_columns]
  have hz : (fun j : Fin medD => (centralComparison medD (centralLadder medD) (mediatorDrive τ j)).mulVec
      (mediatorSectorState τ j)) = 0 := by
    funext j
    exact centralState_in_kernel medD (centralLadder medD) (mediatorDrive τ j)
      (fun _ hr => centralLadder_ne_zero hr)
  rw [hz]
  unfold sectorColumns
  ext i j
  let e : Fin medD × Fin (medD + 1) ≃ Fin (medD * (medD + 1)) := finProdFinEquiv
  change (if (e.symm i).1 = j then (0 : ℂ) else 0) = 0
  split <;> rfl

theorem mediatorComparison_le_square (τ : ℝ) :
    matLe (mediatorComparison τ) (mediatorSquare τ) :=
  sectorDirectSum_le (mediatorPhysical_dominates τ)

/-- A positive gap holds uniformly over all sectors above the cluster recurrence code. -/
theorem mediatorCode_uniformGap :
    ∃ γ > (0 : ℝ), ∀ τ : ℝ, 0 ≤ τ → τ ≤ γ / 35 →
      matLe ((γ : ℂ) • (mediatorCode τ).perpProj) (mediatorComparison τ) := by
  obtain ⟨g, hg, hgap⟩ := centralComparison_4096_uniformGap
  refine ⟨g / 2, by positivity, fun τ hτ hτ₀ => ?_⟩
  apply sectorDirectSum_gap _ (mediatorSectorState τ) (mediatorSectorState_norm τ)
  · intro j
    apply Matrix.isHermitian_conjTranspose_mul_self
  · intro j
    exact centralState_in_kernel _ _ _ (fun _ hr => centralLadder_ne_zero hr)
  · intro j ψ hψ
    exact hgap τ (mediatorDrive τ j) hτ (by linarith) ((mediatorDrive_normSq_le τ j).trans
      (by nlinarith [sq_nonneg τ])) ψ hψ

/-- For the same small-drive interval the recurrence isometry gives exactly the kernel. -/
theorem mediatorCode_uniformKernel :
    ∃ γ > (0 : ℝ), ∀ τ : ℝ, 0 ≤ τ → τ ≤ γ / 35 →
      ∀ ψ, (mediatorComparison τ).mulVec ψ = 0 ↔
        ∃ v, (mediatorCode τ).mat.mulVec v = ψ := by
  obtain ⟨γ, hγ, hgap⟩ := mediatorCode_uniformGap
  exact ⟨γ, hγ, fun τ hτ hτ₀ ψ => kernel_eq_range_of_gap _ _ hγ
    (mediatorComparison_kills_code τ) (hgap τ hτ hτ₀) ψ⟩

/-- In the spectral operator norm the recurrence code approaches its vacuum embedding linearly. -/
theorem mediatorCode_vacuum_bound (τ : ℝ) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    opNorm ((mediatorCode τ).mat - mediatorVacuum.mat) ≤
      Real.sqrt (centralVacuumFactor medD (centralLadder medD) 18) * τ := by
  let C := centralVacuumFactor medD (centralLadder medD) 18
  have hC : 0 ≤ C := centralVacuumFactor_nonneg _ _ (by norm_num)
  have hscale : Real.sqrt (C * τ ^ 2) = Real.sqrt C * τ := by
    rw [Real.sqrt_mul hC, Real.sqrt_sq hτ]
  change opNorm (sectorColumns (mediatorSectorState τ) - sectorColumns (fun _ => centralVacuum medD)) ≤
    Real.sqrt C * τ
  rw [sectorColumns_sub, ← hscale]
  exact sectorColumns_opNorm_le (by decide)
    (fun j => mediatorSectorState τ j - centralVacuum medD) (C * τ ^ 2)
    (fun j => centralState_vacuum_sq_bound _ _ _ (by norm_num) hτ hτ₁ (mediatorDrive_normSq_le τ j))

private theorem innerVec_diagonal_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d ψ : ι → ℂ) :
    innerVec ψ ((Matrix.diagonal d).mulVec ψ) = ∑ i, d i * (Complex.normSq (ψ i) : ℂ) := by
  unfold innerVec
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_diagonal, Complex.normSq_eq_conj_mul_self]
  change star (ψ i) * (d i * ψ i) = d i * (star (ψ i) * ψ i)
  ring

private theorem matLe_diagonal_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (lo hi : ℝ) (hlo : ∀ i, lo ≤ (d i).re) (hhi : ∀ i, (d i).re ≤ hi) :
    matLe ((lo : ℂ) • 1) (Matrix.diagonal d) ∧ matLe (Matrix.diagonal d) ((hi : ℂ) • 1) := by
  have hdiag (ψ : ι → ℂ) : rayleigh (Matrix.diagonal d) ψ =
      ∑ i, (d i).re * Complex.normSq (ψ i) := by
    rw [rayleigh, innerVec_diagonal_mulVec, Complex.re_sum]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  have hscalar (c : ℝ) (ψ : ι → ℂ) : rayleigh ((c : ℂ) • 1) ψ =
      ∑ i, c * Complex.normSq (ψ i) := by
    rw [rayleigh_real_smul, show rayleigh (1 : Matrix ι ι ℂ) ψ = vecNormSq ψ from by
      rw [rayleigh, Matrix.one_mulVec, vecNormSq], vecNormSq_sum_normSq, Finset.mul_sum]
  constructor
  · intro ψ
    rw [hdiag, hscalar]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hlo i) (Complex.normSq_nonneg _)
  · intro ψ
    rw [hdiag, hscalar]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hhi i) (Complex.normSq_nonneg _)

/-- Fixed coefficient in the compressed terminal energy estimate. -/
def mediatorEnergyFactor : ℝ :=
  (centralTerminalCorrection medD + 18) * 18 ^ medD / centralProduct (centralLadder medD) medD

theorem mediatorSquare_compress_bounds (τ : ℝ) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    matLe 0 (compress (mediatorCode τ) (mediatorSquare τ)) ∧
      matLe (compress (mediatorCode τ) (mediatorSquare τ))
        (((mediatorEnergyFactor * τ ^ (2 * medD) : ℝ) : ℂ) • 1) := by
  unfold mediatorCode mediatorSquare
  rw [sectorDirectSum_compress]
  have hlo (j : Fin medD) :
      0 ≤ rayleigh (centralPhysical medD (centralLadder medD) (mediatorDrive τ j)
        (centralTerminalCorrection medD)) (mediatorSectorState τ j) := by
    have hzero : rayleigh (centralComparison medD (centralLadder medD) (mediatorDrive τ j))
        (mediatorSectorState τ j) = 0 := by
      unfold rayleigh mediatorSectorState
      rw [centralState_in_kernel _ _ _ (fun _ hr => centralLadder_ne_zero hr)]
      simp [innerVec]
    simpa only [hzero] using mediatorPhysical_dominates τ j (mediatorSectorState τ j)
  have hhi (j : Fin medD) :
      rayleigh (centralPhysical medD (centralLadder medD) (mediatorDrive τ j)
        (centralTerminalCorrection medD)) (mediatorSectorState τ j) ≤
        mediatorEnergyFactor * τ ^ (2 * medD) :=
    mediatorPhysical_terminalBound τ hτ hτ₁ j
  simpa only [Complex.ofReal_zero, zero_smul] using
    matLe_diagonal_bounds _ 0 _ hlo hhi

/-- A rescaled lookup-table diagonal, with its uniquely determined top rung. -/
def centralControlDiagonal {D : ℕ} (f : ℕ → ℂ) (ratio : Fin D → ℝ)
    (h : ℝ) (u : Fin D → ℝ) : Fin (D + 1) → ℝ :=
  let d (r : Fin D) := (centralProduct f r / h ^ r.val) * u r
  Fin.lastCases (-(∑ r, ratio r * d r)) d

private theorem centralControl_expectation {D : ℕ} (f : ℕ → ℂ) (ratio : Fin D → ℝ)
    (z : Fin D → ℂ) (h : ℝ) (u : Fin D → ℝ) (j : Fin D) :
    innerVec (centralState D f (z j))
      ((Matrix.diagonal (fun k => (centralControlDiagonal f ratio h u k : ℂ))).mulVec
        (centralState D f (z j))) = (centralExpectedTable f ratio z h u j : ℂ) := by
  rw [innerVec_diagonal_mulVec]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
  apply congrArg Complex.ofReal
  rw [Fin.sum_univ_castSucc]
  simp only [centralControlDiagonal, Fin.lastCases_castSucc, Fin.lastCases_last, centralExpectedTable]
  rw [neg_mul, ← sub_eq_add_neg, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  ring

/-- The diagonal table operator acts only on the mediator occupation in each sector. -/
def mediatorTableOperator (τ : ℝ) (u : Fin medD → ℝ) :
    Matrix (Fin (medD * (medD + 1))) (Fin (medD * (medD + 1))) ℂ :=
  sectorDirectSum (fun _ => Matrix.diagonal (fun k =>
    (centralControlDiagonal (centralLadder medD) mediatorRatio (τ ^ 2) u k : ℂ)))

theorem mediatorCode_table_compression (τ : ℝ) (u : Fin medD → ℝ) :
    compress (mediatorCode τ) (mediatorTableOperator τ u) =
      Matrix.diagonal (fun j =>
        (centralExpectedTable (centralLadder medD) mediatorRatio (mediatorDrive τ) (τ ^ 2) u j : ℂ)) := by
  unfold mediatorCode mediatorTableOperator
  rw [sectorDirectSum_compress]
  apply congrArg Matrix.diagonal
  funext j
  exact centralControl_expectation (centralLadder medD) mediatorRatio (mediatorDrive τ) (τ ^ 2) u j

/-- The exact diagonal table is obtained by compressing a single mediator control. -/
theorem mediatorCode_table_synthesis :
    ∃ h₀ > (0 : ℝ), ∀ τ : ℝ, τ ^ 2 ∈ Set.Ioo 0 h₀ → ∀ g : Fin medD → ℝ,
      ∃ u, compress (mediatorCode τ) (mediatorTableOperator τ u) =
        Matrix.diagonal (fun j => (g j : ℂ)) := by
  obtain ⟨h₀, hh₀, htable⟩ := mediatorTable_synthesis
  refine ⟨h₀, hh₀, fun τ hτ g => ?_⟩
  obtain ⟨u, hu, _⟩ := htable τ hτ g
  refine ⟨u, ?_⟩
  rw [mediatorCode_table_compression, hu]

private theorem mediatorRatio_eq_hyperplane (r : Fin medD) :
    mediatorHyperplaneWeight r.castSucc / mediatorHyperplaneWeight (Fin.last medD) = mediatorRatio r := by
  change ((-1 : ℝ) ^ r.val * elemSymm medD medWeights r.val) /
    ((-1 : ℝ) ^ medD * elemSymm medD medWeights medD) = _
  rw [elemSymm_eq_listElemSymm, elemSymm_eq_listElemSymm]
  rfl

private theorem neg_weighted_sum_div {ι : Type*} [Fintype ι] (weight d : ι → ℝ) (e : ℝ) :
    -(∑ r, weight r * d r) / e = -(∑ r, (weight r / e) * d r) := by
  rw [neg_div]
  apply congrArg Neg.neg
  simp only [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ => by ring

attribute [local irreducible] mediatorHyperplaneWeight mediatorRatio

/-- Every rescaled lookup-table diagonal lifts to single-qubit longitudinal
fields on the physical mediator. -/
theorem mediatorTable_longitudinal_lift (τ : ℝ) (u : Fin medD → ℝ) :
    ∃ (c₀ : ℝ) (c : Fin medD → ℝ),
      compress (W_aux medWeights medWeights_spec.1) (auxLongitudinalFields c₀ c) =
        Matrix.diagonal (fun k =>
          (centralControlDiagonal (centralLadder medD) mediatorRatio (τ ^ 2) u k : ℂ)) := by
  let d (r : Fin medD) := centralProduct (centralLadder medD) r / (τ ^ 2) ^ r.val * u r
  have h := mediatorDiagonal_lift d
  dsimp only at h
  have htop : -(∑ r : Fin medD, mediatorHyperplaneWeight r.castSucc * d r) /
      mediatorHyperplaneWeight (Fin.last medD) = -(∑ r, mediatorRatio r * d r) := by
    rw [neg_weighted_sum_div (fun r : Fin medD => mediatorHyperplaneWeight r.castSucc) d,
      ← show (fun r : Fin medD => mediatorHyperplaneWeight r.castSucc /
        mediatorHyperplaneWeight (Fin.last medD)) = mediatorRatio from
        funext mediatorRatio_eq_hyperplane]
  rw [htop] at h
  exact h

/-- For sufficiently small nonzero drive, physical fields realize the requested
diagonal after both parent and recurrence compression. -/
theorem mediatorCode_physical_table_synthesis :
    ∃ h₀ > (0 : ℝ), ∀ τ : ℝ, τ ^ 2 ∈ Set.Ioo 0 h₀ → ∀ g : Fin medD → ℝ,
      ∃ (u : Fin medD → ℝ) (c₀ : ℝ) (c : Fin medD → ℝ),
        compress (W_aux medWeights medWeights_spec.1) (auxLongitudinalFields c₀ c) =
          Matrix.diagonal (fun k =>
            (centralControlDiagonal (centralLadder medD) mediatorRatio (τ ^ 2) u k : ℂ)) ∧
        compress (mediatorCode τ) (mediatorTableOperator τ u) =
          Matrix.diagonal (fun j => (g j : ℂ)) := by
  obtain ⟨h₀, hh₀, htable⟩ := mediatorCode_table_synthesis
  refine ⟨h₀, hh₀, fun τ hτ g => ?_⟩
  obtain ⟨u, hu⟩ := htable τ hτ g
  obtain ⟨c₀, c, hc⟩ := mediatorTable_longitudinal_lift τ u
  exact ⟨u, c₀, c, hc, hu⟩

/-- Flattening the pair of auxiliary occupation numbers and the mediator rung. -/
def mediatorSectorIndex :
    ((Fin 64 × Fin 64) × Fin (medD + 1)) ≃ Fin (medD * (medD + 1)) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

private theorem mediatorSectorIndex_reindex (A : Fin medD → Matrix (Fin (medD + 1)) (Fin (medD + 1)) ℂ) :
    Matrix.reindex mediatorSectorIndex mediatorSectorIndex
      (sectorMatrix (fun p : Fin 64 × Fin 64 => A (finProdFinEquiv p))) = sectorDirectSum A := by
  ext i j
  let p : Fin 64 × Fin 64 ≃ Fin medD := finProdFinEquiv
  let e : Fin medD × Fin (medD + 1) ≃ Fin (medD * (medD + 1)) := finProdFinEquiv
  let x := e.symm i
  let y := e.symm j
  change (if p.symm x.1 = p.symm y.1 then A (p (p.symm x.1)) x.2 y.2 else 0) =
    (if x.1 = y.1 then A x.1 x.2 y.2 else 0)
  simp only [p.symm.injective.eq_iff, Equiv.apply_symm_apply]

/-- The matrix compared to the assembled recurrence code is the actual parent-space
compression of the two physical bonds and the three sets of fields. -/
theorem mediatorSquare_cluster_realization (τ : ℝ) :
    ∃ (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)),
      Matrix.reindex mediatorSectorIndex mediatorSectorIndex
        (mediatorClusterEncodingᴴ * mediatorClusterOperator τ left right center *
          mediatorClusterEncoding) = mediatorSquare τ := by
  obtain ⟨left, right, center, h⟩ := mediatorCluster_sector_compression τ
  refine ⟨left, right, center, ?_⟩
  rw [h]
  exact mediatorSectorIndex_reindex (fun j => centralPhysical medD (centralLadder medD)
    (mediatorDrive τ j) (centralTerminalCorrection medD))


/-- A fixed choice of physical field vectors realizes the mediator square with a uniform norm bound. -/
theorem mediatorSquare_cluster_realization_uniform :
    ∃ (B : ℝ) (left right : ℝ × (Fin 63 → ℝ)) (center : ℝ × (Fin medD → ℝ)), 0 < B ∧
      ∀ τ : ℝ, 0 ≤ τ → τ ≤ 1 →
        let S := mediatorClusterOperator τ (τ ^ 2 • left) (τ ^ 2 • right) center
        Matrix.reindex mediatorSectorIndex mediatorSectorIndex
          (mediatorClusterEncodingᴴ * S * mediatorClusterEncoding) = mediatorSquare τ ∧
          S.IsHermitian ∧ opNorm S ≤ B := by
  obtain ⟨left, right, center, h⟩ := mediatorCluster_sector_compression_uniform
  obtain ⟨B, hB, hBound⟩ := mediatorClusterOperator_scaled_norm_bound left right center
  refine ⟨B, left, right, center, hB, fun τ hτ hτ₁ => ⟨?_, ?_, hBound τ hτ hτ₁⟩⟩
  · rw [h τ]
    exact mediatorSectorIndex_reindex (fun j => centralPhysical medD (centralLadder medD) (mediatorDrive τ j)
      (centralTerminalCorrection medD))
  · exact mediatorClusterOperator_isHermitian _ _ _ _

private abbrev AuxIndex := Fin (2 ^ 63)
private abbrev MediatorIndex := Fin (2 ^ medD)

/-- Physical lookup-table fields act on the mediator with identity on the outer blocks. -/
def mediatorPhysicalControl (c₀ : ℝ) (c : Fin medD → ℝ) :
    Matrix ((AuxIndex × AuxIndex) × MediatorIndex) ((AuxIndex × AuxIndex) × MediatorIndex) ℂ :=
  ((1 : Matrix AuxIndex AuxIndex ℂ) ⊗ₖ (1 : Matrix AuxIndex AuxIndex ℂ)) ⊗ₖ auxLongitudinalFields c₀ c

attribute [local irreducible] W_aux

theorem mediatorPhysicalControl_parent_compression (c₀ : ℝ) (c : Fin medD → ℝ)
    (A : Matrix (Fin (medD + 1)) (Fin (medD + 1)) ℂ)
    (hA : compress (W_aux medWeights medWeights_spec.1) (auxLongitudinalFields c₀ c) = A) :
    Matrix.reindex mediatorSectorIndex mediatorSectorIndex
      (mediatorClusterEncodingᴴ * mediatorPhysicalControl c₀ c * mediatorClusterEncoding) =
        sectorDirectSum (fun _ : Fin medD => A) := by
  have hA' : matrixPullback (W_aux medWeights medWeights_spec.1).mat (auxLongitudinalFields c₀ c) = A := by
    rw [matrixPullback_eq_compress (W_aux medWeights medWeights_spec.1)]
    exact hA
  have hcompress : mediatorClusterEncodingᴴ * mediatorPhysicalControl c₀ c * mediatorClusterEncoding =
      sectorMatrix (fun _ : Fin 64 × Fin 64 => A) := by
    rw [← matrixPullback_eq_mul]
    simp only [mediatorClusterEncoding, mediatorPhysicalControl, matrixPullback_kronecker,
      matrixPullback_isometry_one, hA']
    rw [Matrix.one_kronecker_one]
    ext ⟨i, r⟩ ⟨j, s⟩
    simp only [Matrix.kronecker_apply, Matrix.one_apply, sectorMatrix, Matrix.of_apply,
      ite_mul, one_mul, zero_mul]
  rw [hcompress]
  exact mediatorSectorIndex_reindex (fun _ => A)

/-- Physical fields give exactly the requested table after parent compression
and compression to the full 4096-dimensional recurrence code. -/
theorem mediatorCluster_table_synthesis :
    ∃ h₀ > (0 : ℝ), ∀ τ : ℝ, τ ^ 2 ∈ Set.Ioo 0 h₀ → ∀ g : Fin medD → ℝ,
      ∃ (c₀ : ℝ) (c : Fin medD → ℝ),
        compress (mediatorCode τ)
          (Matrix.reindex mediatorSectorIndex mediatorSectorIndex
            (mediatorClusterEncodingᴴ * mediatorPhysicalControl c₀ c * mediatorClusterEncoding)) =
          Matrix.diagonal (fun j => (g j : ℂ)) := by
  obtain ⟨h₀, hh₀, htable⟩ := mediatorCode_physical_table_synthesis
  refine ⟨h₀, hh₀, fun τ hτ g => ?_⟩
  obtain ⟨u, c₀, c, hp, hc⟩ := htable τ hτ g
  refine ⟨c₀, c, ?_⟩
  rw [mediatorPhysicalControl_parent_compression c₀ c _ hp]
  exact hc

end
end QMA1D
