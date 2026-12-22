import QMA1D.MediatorTableBounds
import QMA1D.SiteProductPerturbation
import QMA1D.SitePenaltyBounds
import QMA1D.PartialSiteCompression

/-! Products of disjoint mediator clusters with a passive data register. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

/-- The passive register is at `none` and every `some e` indexes a mediator cluster. -/
abbrev MediatorFiber (Data : Type) (d : ℕ) {E : Type*} : Option E → Type
  | none => Data
  | some _ => Fin d

instance {Data : Type} {E : Type*} [Fintype Data] {d : ℕ} (j : Option E) :
    Fintype (MediatorFiber Data d j) := by cases j <;> infer_instance

instance {Data : Type} {E : Type*} [DecidableEq Data] {d : ℕ} (j : Option E) :
    DecidableEq (MediatorFiber Data d j) := by cases j <;> infer_instance

instance {Data : Type} {E : Type*} [Nonempty Data] {d : ℕ} [NeZero d] (j : Option E) :
    Nonempty (MediatorFiber Data d j) := by cases j <;> infer_instance

abbrev MediatorConfigurations (Data : Type) (E : Type*) (d : ℕ) :=
  ∀ j : Option E, MediatorFiber Data d j

variable {Data : Type} {E : Type*} [Fintype Data] [DecidableEq Data] [Fintype E] [DecidableEq E]

def mediatorFactorCode (τ : ℝ) :
    (j : Option E) → Matrix (MediatorFiber Data (medD * (medD + 1)) j) (MediatorFiber Data medD j) ℂ
  | none => (1 : Matrix Data Data ℂ)
  | some _ => (mediatorCode τ).mat

def mediatorFactorVacuum :
    (j : Option E) → Matrix (MediatorFiber Data (medD * (medD + 1)) j) (MediatorFiber Data medD j) ℂ
  | none => (1 : Matrix Data Data ℂ)
  | some _ => mediatorVacuum.mat

abbrev mediatorProductCode (τ : ℝ) :=
  siteTensor (mediatorFactorCode (Data := Data) (E := E) τ)

abbrev mediatorProductVacuum :=
  siteTensor (mediatorFactorVacuum (Data := Data) (E := E))

theorem mediatorFactorCode_isometry (τ : ℝ) (j : Option E) :
    (mediatorFactorCode (Data := Data) τ j)ᴴ * mediatorFactorCode (Data := Data) τ j = 1 := by
  cases j
  · simp [mediatorFactorCode]
  · exact (mediatorCode τ).is_iso

theorem mediatorFactorVacuum_isometry (j : Option E) :
    (mediatorFactorVacuum (Data := Data) j)ᴴ * mediatorFactorVacuum (Data := Data) j = 1 := by
  cases j
  · simp [mediatorFactorVacuum]
  · exact mediatorVacuum.is_iso

def mediatorFiberOperator {d : ℕ} (A : E → Matrix (Fin d) (Fin d) ℂ) :
    (j : Option E) → Matrix (MediatorFiber Data d j) (MediatorFiber Data d j) ℂ
  | none => (0 : Matrix Data Data ℂ)
  | some e => A e

/-- Insert each cluster operator with identity on every spectator factor. -/
def mediatorLifts {d : ℕ} (A : E → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (MediatorConfigurations Data E d) (MediatorConfigurations Data E d) ℂ :=
  ∑ e, liftSite (Option.some e) (A e)

private theorem mediator_liftSite_zero (d : ℕ) (j : Option E) :
    liftSite (ι := MediatorFiber Data d) j 0 = 0 := by
  rw [liftSite_eq_reindex, Matrix.zero_kronecker]
  rfl

theorem mediatorLifts_eq_sum {d : ℕ} (A : E → Matrix (Fin d) (Fin d) ℂ) :
    mediatorLifts (Data := Data) A =
      ∑ j, liftSite j (mediatorFiberOperator (Data := Data) A j) := by
  unfold mediatorLifts
  rw [Fintype.sum_option]
  change _ = liftSite (ι := MediatorFiber Data d) none 0 + _
  rw [mediator_liftSite_zero, zero_add]
  rfl

omit [Fintype Data] in
theorem mediatorLifts_isHermitian {d : ℕ} (A : E → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ e, (A e).IsHermitian) : (mediatorLifts (Data := Data) A).IsHermitian := by
  unfold mediatorLifts
  apply isSelfAdjoint_sum
  intro e _
  exact liftSite_isHermitian (Option.some e) (hA e)

theorem mediatorLifts_matLe {d : ℕ} (A B : E → Matrix (Fin d) (Fin d) ℂ)
    (hA : ∀ e, (A e).IsHermitian) (hB : ∀ e, (B e).IsHermitian) (h : ∀ e, matLe (A e) (B e)) :
    matLe (mediatorLifts (Data := Data) A) (mediatorLifts (Data := Data) B) := by
  intro v
  unfold mediatorLifts
  rw [rayleigh_finset_sum, rayleigh_finset_sum]
  exact Finset.sum_le_sum (fun e _ => liftSite_matLe (Option.some e) (hA e) (hB e) (h e) v)

theorem mediatorLifts_norm_le [Nonempty Data] {d : ℕ} [NeZero d]
    (A : E → Matrix (Fin d) (Fin d) ℂ) {b : ℝ} (h : ∀ e, opNorm (A e) ≤ b) :
    opNorm (mediatorLifts (Data := Data) A) ≤ (Fintype.card E : ℝ) * b := by
  unfold mediatorLifts
  refine (operatorNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : E, b := Finset.sum_le_sum fun e _ =>
      (liftSite_norm_le (ι := MediatorFiber Data d) (Option.some e) (A e)).trans (h e)
    _ = _ := by simp

attribute [local irreducible] mediatorCode mediatorVacuum mediatorComparison mediatorSquare

set_option maxRecDepth 32768 in
theorem mediatorLifts_compression (τ : ℝ)
    (A : E → Matrix (Fin (medD * (medD + 1))) (Fin (medD * (medD + 1))) ℂ) :
    matrixPullback (mediatorProductCode (Data := Data) (E := E) τ) (mediatorLifts (Data := Data) A) =
      mediatorLifts (Data := Data) (fun e => compress (mediatorCode τ) (A e)) := by
  unfold mediatorLifts
  rw [map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [matrixPullback_liftSite _ (mediatorFactorCode_isometry (Data := Data) τ)]
  simp only [mediatorFactorCode, matrixPullback_eq_compress]

set_option maxRecDepth 8192 in
theorem mediatorLifts_action_norm_le [Nonempty Data] (τ : ℝ)
    (A : E → Matrix (Fin (medD * (medD + 1))) (Fin (medD * (medD + 1))) ℂ) {b : ℝ}
    (h : ∀ e, opNorm (A e * (mediatorCode τ).proj) ≤ b) :
    opNorm (mediatorLifts (Data := Data) A * mediatorProductCode (Data := Data) (E := E) τ) ≤
      (Fintype.card E : ℝ) * b := by
  rw [mediatorLifts, Matrix.sum_mul]
  refine (operatorNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : E, b := by
      refine Finset.sum_le_sum fun e _ => ?_
      refine (liftSite_action_norm_le _ (mediatorFactorCode_isometry (Data := Data) τ) _ _).trans ?_
      change opNorm (A e * (mediatorCode τ).mat) ≤ b
      rw [← operatorNorm_mul_isometric_proj_eq _ _ (mediatorCode τ).is_iso]
      exact h e
    _ = _ := by simp

theorem mediatorComparison_isHermitian (τ : ℝ) : (mediatorComparison τ).IsHermitian := by
  unfold mediatorComparison
  exact sectorDirectSum_isHermitian fun _ => Matrix.isHermitian_conjTranspose_mul_self _

theorem mediatorSquare_isHermitian (τ : ℝ) : (mediatorSquare τ).IsHermitian := by
  unfold mediatorSquare
  apply sectorDirectSum_isHermitian
  intro j
  unfold centralPhysical
  refine (Matrix.isHermitian_conjTranspose_mul_self _).add ?_
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  funext i
  simp only [Pi.star_apply]
  split
  · exact Complex.conj_ofReal _
  · exact star_zero _

attribute [local irreducible] centralTerminalCorrection centralLadder centralProduct

set_option maxRecDepth 8192 in
private theorem mediatorEnergyFactor_nonneg : 0 ≤ mediatorEnergyFactor := by
  unfold mediatorEnergyFactor
  have h := centralTerminalCorrection_4096_gt
  have hC : 0 ≤ centralTerminalCorrection medD + 18 := by linarith only [h]
  exact div_nonneg (mul_nonneg hC (pow_nonneg (by norm_num : (0 : ℝ) ≤ 18) medD))
    (centralProduct_pos (f := centralLadder medD) (D := medD) (fun _ hr => centralLadder_ne_zero hr)).le

set_option maxRecDepth 32768 in
theorem mediatorLifts_terminal_norm [Nonempty Data] (τ : ℝ) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) :
    opNorm (matrixPullback (mediatorProductCode (Data := Data) (E := E) τ)
      (mediatorLifts (Data := Data) (fun _ : E => mediatorSquare τ))) ≤
        (Fintype.card E : ℝ) * (mediatorEnergyFactor * τ ^ 8192) := by
  rw [mediatorLifts_compression]
  apply mediatorLifts_norm_le
  intro e
  obtain ⟨hl, hh⟩ := mediatorSquare_compress_bounds τ hτ hτ₁
  exact opNorm_le_of_matLe_scalar (mul_nonneg mediatorEnergyFactor_nonneg (pow_nonneg hτ _))
    (compress_hermitian _ (mediatorSquare_isHermitian τ)) hl hh

set_option maxRecDepth 8192 in
theorem mediatorLifts_gap_of_cluster_gap (τ γ : ℝ) (hγ : 0 ≤ γ)
    (hgap : matLe ((γ : ℂ) • (mediatorCode τ).perpProj) (mediatorComparison τ)) :
    let W := mediatorProductCode (Data := Data) (E := E) τ
    let L := mediatorLifts (Data := Data) (fun _ : E => mediatorComparison τ)
    matLe ((γ : ℂ) • (1 - W * Wᴴ)) L ∧ matrixPullback W L = 0 := by
  let F := mediatorFactorCode (Data := Data) (E := E) τ
  let W := siteTensor F
  let L := mediatorFiberOperator (Data := Data) (fun _ : E => mediatorComparison τ)
  let P := fun j => F j * (F j)ᴴ
  have hP (j : Option E) : (P j).IsHermitian := by
    change (F j * (F j)ᴴ)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hPP (j : Option E) : P j * P j = P j := by
    have hF : (F j)ᴴ * F j = 1 := mediatorFactorCode_isometry (Data := Data) τ j
    change (F j * (F j)ᴴ) * (F j * (F j)ᴴ) = F j * (F j)ᴴ
    rw [← Matrix.mul_assoc (F j * (F j)ᴴ), Matrix.mul_assoc (F j) (F j)ᴴ (F j),
      hF, Matrix.mul_one]
  have hproj : selectedSiteProjector Finset.univ P = W * Wᴴ := by
    simp only [selectedSiteProjector, Finset.mem_univ, ite_true, W, siteTensor_conjTranspose,
      siteTensor_mul, P]
  have hLocal (j : Option E) : (L j - (γ : ℂ) • (1 - P j)).PosSemidef := by
    cases j
    · simp [L, P, F, mediatorFiberOperator, mediatorFactorCode, Matrix.PosSemidef.zero]
    · apply posSemidef_sub_of_matLe ((Matrix.isHermitian_one.sub (hP _)).smul (Complex.conj_ofReal γ))
        (mediatorComparison_isHermitian τ)
      exact hgap
  constructor
  · have h := sitePenalty_gap Finset.univ L P hγ hP hPP (fun j _ => hLocal j)
    rw [hproj] at h
    rw [mediatorLifts_eq_sum]
    exact h
  · rw [mediatorLifts_compression]
    have hzero : compress (mediatorCode τ) (mediatorComparison τ) = 0 := by
      unfold compress
      rw [Matrix.mul_assoc, mediatorComparison_kills_code, Matrix.mul_zero]
    simp only [hzero, mediatorLifts, mediator_liftSite_zero, Finset.sum_const_zero]

set_option maxRecDepth 8192 in
theorem mediatorLifts_uniform_gap :
    ∃ γ > (0 : ℝ), ∀ τ : ℝ, 0 ≤ τ → τ ≤ γ / 35 →
      let W := mediatorProductCode (Data := Data) (E := E) τ
      let L := mediatorLifts (Data := Data) (fun _ : E => mediatorComparison τ)
      matLe ((γ : ℂ) • (1 - W * Wᴴ)) L ∧ matrixPullback W L = 0 := by
  obtain ⟨γ, hγ, hgap⟩ := mediatorCode_uniformGap
  exact ⟨γ, hγ, fun τ hτ ht => mediatorLifts_gap_of_cluster_gap τ γ hγ.le (hgap τ hτ ht)⟩

end
end QMA1D
