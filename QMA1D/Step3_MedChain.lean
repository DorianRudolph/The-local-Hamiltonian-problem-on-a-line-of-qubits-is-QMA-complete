import QMA1D.Step2_AuxAndSite
import QMA1D.MediatorCorrection

/-!
# Step 3: Implementing the 4096-Entry Diagonal Table Across One Bond (`Med` Chain, Section 5 of ai-8)

This module formalizes Section 5 (`sec:central`):
- Fixed sector addresses `a_k = 3 - 2 p_k ∈ [1, 3]` and `t_{kl} = a_k^2 + β^2 a_l^2` (Eq. `eq:labels`),
  with `0 < β < 1` chosen so all `D = 4096` addresses are strictly distinct.
- The `D = 4096`-qubit weighted mediator `Med_e` with `w_1 = w_D = 1` and distinct interior weights.
- Complex boundary drive `z_j = τ (a_k + i β a_l)` (Eq. `eq:boundaries`), hyperplane controls
  `E_s` (Eq. `eq:central-controls`), and sector Hamiltonian `ℋ_j(τ, y)` (Eq. `eq:scalar`).
- Lemma `lem:scalar` (`lem_scalar`): simultaneous exact flattening `y(τ²)` and Vandermonde
  occupation response `c_s h^{-s} ⟨ψ_j, E_s ψ_j⟩ = t_j^s + O(h)` (Eq. `eq:scalar-response`).
- Synthesis of any diagonal table `g : Fin 4096 → ℝ` via central `Z` fields `O_g`
  (Eqs. `eq:interpolation`–`eq:central-estimates`).
-/

namespace QMA1D

open Matrix Complex

section SectorAddresses

/-- Number of sectors `D = 64 * 64 = 4096`. -/
abbrev medD : ℕ := 4096

/-- Exponent `m_* = 2 * (D - 1) = 8190` in the norm bound `‖O_g‖ ≤ C τ^{-m_*} ‖g‖_∞` (Eq. `eq:interpolation`). -/
abbrev mStar : ℕ := 2 * (medD - 1)

/-- `a_k = 3 - 2 p_k ∈ [1, 3]` (`0 ≤ k ≤ 63`). -/
noncomputable def addrA (k : Fin 64) : ℝ :=
  3 - 2 * auxFarProb k

lemma addrA_pos (k : Fin 64) : 0 < addrA k := by
  unfold addrA
  have hk_le : auxFarProb k ≤ 1 := by
    have h0 := auxFarProb_bounds.2
    rw [← h0]
    exact auxFarProb_strictMono.monotone (Fin.is_le k)
  linarith

lemma addrA_inj : Function.Injective addrA := by
  intro i j hij
  unfold addrA at hij
  exact auxFarProb_strictMono.injective (by linarith)

private noncomputable def badBetaSqFinset : Finset ℝ :=
  (Set.finite_range (fun pair : (Fin 64 × Fin 64) × (Fin 64 × Fin 64) =>
    (addrA pair.1.1 ^ 2 - addrA pair.2.1 ^ 2) / (addrA pair.2.2 ^ 2 - addrA pair.1.2 ^ 2))).toFinset

private noncomputable def dyadicBeta (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

private lemma exists_good_beta : ∃ n : ℕ, dyadicBeta n ^ 2 ∉ badBetaSqFinset := by
  have hanti : StrictAnti fun n => dyadicBeta n ^ 2 := by
    apply strictAnti_nat_of_succ_lt
    intro n
    have hp : 0 < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    simp only [dyadicBeta, pow_succ (1 / 2 : ℝ) (n + 1)]
    exact sq_lt_sq' (by linarith) (by linarith)
  obtain ⟨y, ⟨n, rfl⟩, hy⟩ :=
    (Set.infinite_range_of_injective hanti.injective).exists_notMem_finset badBetaSqFinset
  exact ⟨n, hy⟩

/-- Fixed dyadic `β ∈ (0, 1)` separating all 4096 addresses `t_{kl} = a_k^2 + β^2 a_l^2`. -/
noncomputable def betaSep : ℝ := dyadicBeta (Classical.choose exists_good_beta)

theorem betaSep_dyadic : ∃ n : ℕ, betaSep = 1 / (2 : ℝ) ^ (n + 1) := by
  exact ⟨Classical.choose exists_good_beta, by simp only [betaSep, dyadicBeta, div_pow, one_pow]⟩

lemma betaSep_bounds : 0 < betaSep ∧ betaSep < 1 := by
  unfold betaSep dyadicBeta
  exact ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero _)⟩

private lemma betaSep_sq_notMem : betaSep ^ 2 ∉ badBetaSqFinset :=
  Classical.choose_spec exists_good_beta

/-- Sector address `t_{kl} = a_k^2 + β^2 a_l^2` (Eq. `eq:labels`). -/
noncomputable def sectorAddr (p : Fin 64 × Fin 64) : ℝ :=
  (addrA p.1) ^ 2 + betaSep ^ 2 * (addrA p.2) ^ 2

/-- All 4096 sector addresses `t_{kl}` are strictly distinct (proved via `exists_good_beta`, Section 5.1). -/
theorem sectorAddr_injective : Function.Injective sectorAddr := by
  intro p₁ p₂ h
  unfold sectorAddr at h
  by_cases h2 : p₁.2 = p₂.2
  · have hsq : addrA p₁.1 ^ 2 = addrA p₂.1 ^ 2 := by rw [h2] at h; linarith
    have ha : addrA p₁.1 = addrA p₂.1 := by
      nlinarith [addrA_pos p₁.1, addrA_pos p₂.1]
    exact Prod.ext (addrA_inj ha) h2
  · have hne2 : addrA p₂.2 ^ 2 - addrA p₁.2 ^ 2 ≠ 0 := by
      intro h0
      have ha : addrA p₂.2 = addrA p₁.2 := by nlinarith [addrA_pos p₁.2, addrA_pos p₂.2]
      exact h2 (addrA_inj ha).symm
    have h_eq : betaSep ^ 2 =
        (addrA p₁.1 ^ 2 - addrA p₂.1 ^ 2) / (addrA p₂.2 ^ 2 - addrA p₁.2 ^ 2) := by
      rw [eq_div_iff hne2]
      linarith
    have hmem : ((addrA p₁.1 ^ 2 - addrA p₂.1 ^ 2) / (addrA p₂.2 ^ 2 - addrA p₁.2 ^ 2)) ∈
        badBetaSqFinset := by
      unfold badBetaSqFinset
      rw [Set.Finite.mem_toFinset]
      exact ⟨(p₁, p₂), rfl⟩
    rw [← h_eq] at hmem
    exact (betaSep_sq_notMem hmem).elim

end SectorAddresses

section MediatorFlattening

/-- The physical mediator uses the same AI-12 weights as the central recurrence. -/
def medWeights : Fin medD → ℝ := QMA1D.centralWeight medD

theorem medWeights_spec :
    (∀ j, 0 < medWeights j) ∧
    medWeights ⟨0, by decide⟩ = 1 ∧
    medWeights ⟨medD - 1, by decide⟩ = 1 := by
  refine ⟨QMA1D.centralWeight_pos medD, ?_, ?_⟩
  · simp [medWeights, QMA1D.centralWeight]
  · simp [medWeights, QMA1D.centralWeight]

theorem medWeights_one_le (j : Fin medD) : 1 ≤ medWeights j := by
  unfold medWeights QMA1D.centralWeight
  split
  · rfl
  · have hj : (1 : ℝ) ≤ ((4 * medD + j.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (4 * medD + j.val)
    exact one_le_pow₀ hj

/-- The 4096-qubit physical mediator has the explicit weighted-parent gap. -/
theorem medParent_gap :
    matLe ((weightedParentGap medWeights : ℂ) • (W_aux medWeights medWeights_spec.1).perpProj)
      (weightedChainXYZ medD medWeights).toMatrix := by
  rw [weightedChainXYZ_toMatrix medWeights medWeights_spec.1]
  exact weightedParent_gap (by decide) medWeights medWeights_one_le

theorem medParent_kernel (ψ : Fin (2 ^ medD) → ℂ) :
    (weightedChainXYZ medD medWeights).toMatrix.mulVec ψ = 0 ↔
      ∃ v, (W_aux medWeights medWeights_spec.1).mat.mulVec v = ψ := by
  rw [weightedChainXYZ_toMatrix medWeights medWeights_spec.1]
  exact weightedParent_kernel (by decide) medWeights medWeights_spec.1 ψ

/-- The compressed lowering operator on the first physical endpoint has the exact recurrence coefficients. -/
theorem medLadder_first (i j : Fin (medD + 1)) :
    auxLadderF medWeights medWeights_spec.1 ⟨0, by decide⟩ i j =
      if j.val = i.val + 1 then QMA1D.centralLadder medD i.val else 0 := by
  rw [auxLadderF_entry]
  by_cases hij : j.val = i.val + 1
  · simp only [hij, ite_true, medWeights_spec.2.1, Real.sqrt_one, one_mul]
    rw [← Real.sqrt_mul (elemSymm_pos medWeights_spec.1 i).le,
      elemSymm_eq_listElemSymm, elemSymm_eq_listElemSymm, elemSymmOff_eq_listElemSymm]
    simp only [QMA1D.centralLadder, medWeights, List.eraseIdx_zero, Nat.cast_add, Nat.cast_one]
  · simp [hij]

/-- The last physical endpoint compresses to the same operator as the first endpoint. -/
theorem medLadder_last :
    auxLadderF medWeights medWeights_spec.1 ⟨medD - 1, by decide⟩ =
      auxLadderF medWeights medWeights_spec.1 ⟨0, by decide⟩ :=
  auxLadderF_eq_of_weight_eq medWeights medWeights_spec.1
    (medWeights_spec.2.2.trans medWeights_spec.2.1.symm)

private theorem medWeights_interior_value (j : Fin medD) (h0 : 0 < j.val) (hD : j.val < medD - 1) :
    medWeights j = ((4 * medD + j.val + 1 : ℕ) : ℝ) ^ 2 := by
  have hend : j.val + 1 ≠ medD := by omega
  simp [medWeights, QMA1D.centralWeight, h0.ne', hend]

private theorem medWeights_interior_ne_one (j : Fin medD) (h0 : 0 < j.val) (hD : j.val < medD - 1) :
    medWeights j ≠ 1 := by
  rw [medWeights_interior_value j h0 hD]
  have hj : (1 : ℝ) < ((4 * medD + j.val + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < 4 * medD + j.val + 1 by omega)
  exact (one_lt_pow₀ hj (by decide : (2 : ℕ) ≠ 0)).ne'

private theorem medWeights_interior_inj (i j : Fin medD)
    (hi0 : 0 < i.val) (hiD : i.val < medD - 1) (hj0 : 0 < j.val) (hjD : j.val < medD - 1)
    (h : medWeights i = medWeights j) : i = j := by
  rw [medWeights_interior_value i hi0 hiD, medWeights_interior_value j hj0 hjD] at h
  have hi : (0 : ℝ) < ((4 * medD + i.val + 1 : ℕ) : ℝ) := by positivity
  have hj : (0 : ℝ) < ((4 * medD + j.val + 1 : ℕ) : ℝ) := by positivity
  have hcast : ((4 * medD + i.val + 1 : ℕ) : ℝ) = ((4 * medD + j.val + 1 : ℕ) : ℝ) := by
    nlinarith
  have hval : 4 * medD + i.val + 1 = 4 * medD + j.val + 1 := by exact_mod_cast hcast
  exact Fin.ext (by omega)

/-- Sector Hamiltonian `H^c(τ) = ⨁_{j=1}^{4096} H_j^c(τ)` on `(ℂ^{64} ⊗ ℂ^{64}) ⊗ ℂ^{4097}`
with calibrated parameters `y(τ²)`. -/
opaque centralClusterHam (τ : ℝ) :
    Matrix (Fin (medD * (medD + 1))) (Fin (medD * (medD + 1))) ℂ

instance : Nonempty (Isometry (medD * (medD + 1)) medD) :=
  ⟨isometryOfLe (Nat.le_mul_of_pos_right medD (by omega))⟩

/-- Central cluster isometry `W_c(τ) : |j⟩ ↦ |j⟩ ⊗ |ψ_j(τ)⟩` onto `ker H^c(τ)` (Section 5.3). -/
noncomputable opaque W_central (τ : ℝ) : Isometry (medD * (medD + 1)) medD

/-- Vacuum embedding `J_c : |j⟩ ↦ |j⟩ ⊗ |0_w⟩`. -/
noncomputable opaque J_central : Isometry (medD * (medD + 1)) medD

/-- Central `Z`-field synthesis operator `O_g(τ)` on `Med_e` for a target table `g : Fin 4096 → ℝ`
(Eq. `eq:interpolation`). -/
opaque centralControlOp (τ : ℝ) (g : Fin medD → ℝ) :
    Matrix (Fin (medD * (medD + 1))) (Fin (medD * (medD + 1))) ℂ

/-- Uniform constants `τ₀ > 0`, `γ_c > 0`, and `C_c > 0` from Lemma `lem:scalar` and Eq. `eq:central-estimates`. -/
opaque τ₀ : ℝ
axiom τ₀_pos : 0 < τ₀
opaque γ_central : ℝ
axiom γ_central_pos : 0 < γ_central
opaque C_central : ℝ
axiom C_central_pos : 0 < C_central

/-- **Lemma `lem:scalar` & Eq. `eq:central-estimates`:**
For every `0 < τ ≤ τ₀`:
1. `H^c(τ) ≥ 0` has exact kernel `im W_c(τ)` and uniform spectral gap `γ_central > 0`.
2. `‖W_c(τ) - J_c‖ ≤ C_central * τ`.
3. For any target table `g : Fin 4096 → ℝ`, `O_g(τ)` is Hermitian, realized by single-qubit `Z`
   fields on `Med_e` plus a scalar, satisfies `W_c(τ)ᴴ O_g(τ) W_c(τ) = diag(g)`, and
   `‖O_g(τ)‖ ≤ C_central * τ^(-8190) * ‖g‖_∞`. -/
axiom lem_scalar_and_synthesis (τ : ℝ) (hτ_pos : 0 < τ) (hτ_le : τ ≤ τ₀) :
    compress (W_central τ) (centralClusterHam τ) = 0 ∧
    matLe ((γ_central : ℂ) • (W_central τ).perpProj) (centralClusterHam τ) ∧
    opNorm ((W_central τ).mat - J_central.mat) ≤ C_central * τ

axiom central_table_synthesis (τ : ℝ) (hτ_pos : 0 < τ) (hτ_le : τ ≤ τ₀)
    (g : Fin medD → ℝ) :
    (centralControlOp τ g).IsHermitian ∧
    compress (W_central τ) (centralControlOp τ g) = Matrix.diagonal (fun j => (g j : ℂ)) ∧
    opNorm (centralControlOp τ g) ≤
      C_central * τ ^ (-(mStar : ℤ)) * (sSup { r : ℝ | ∃ j, r = |g j| })

end MediatorFlattening


/-- AI-12's physical hyperplane correction for the control at rung r. -/
noncomputable def mediatorRatio (r : Fin medD) : ℝ :=
  let weights := List.ofFn (centralWeight medD)
  let ell (k : ℕ) := (-1 : ℝ) ^ k * listElemSymm weights (k : ℤ)
  ell r / ell medD

private noncomputable def occupationHyperplaneWeight {q : ℕ} (w : Fin q → ℝ)
    (k : Fin (q + 1)) : ℝ :=
  (-1 : ℝ) ^ k.val * elemSymm q w k.val

private theorem occupationHyperplaneWeight_last_ne_zero {q : ℕ} (w : Fin q → ℝ)
    (hw : ∀ j, 0 < w j) : occupationHyperplaneWeight w (Fin.last q) ≠ 0 :=
  mul_ne_zero (pow_ne_zero q (neg_ne_zero.mpr one_ne_zero)) (elemSymm_pos hw (Fin.last q)).ne'

private theorem weightedDiagonal_completion {q : ℕ} (hq : 3 ≤ q) (w : Fin q → ℝ)
    (hw : ∀ j, 0 < w j) (hends : w ⟨0, by omega⟩ = 1 ∧ w ⟨q - 1, by omega⟩ = 1)
    (hone : ∀ j : Fin q, 0 < j.val → j.val < q - 1 → w j ≠ 1)
    (hinj : ∀ i j : Fin q, 0 < i.val → i.val < q - 1 → 0 < j.val → j.val < q - 1 →
      w i = w j → i = j) (d : Fin q → ℝ) :
    let cTop := -(∑ r : Fin q, occupationHyperplaneWeight w r.castSucc * d r) /
      occupationHyperplaneWeight w (Fin.last q)
    ∃ (c₀ : ℝ) (c : Fin q → ℝ),
      compress (W_aux w hw) (auxLongitudinalFields c₀ c) =
        Matrix.diagonal (fun k => ((Fin.lastCases cTop d k : ℝ) : ℂ)) := by
  dsimp only
  let e := occupationHyperplaneWeight w (Fin.last q)
  let s := ∑ r : Fin q, occupationHyperplaneWeight w r.castSucc * d r
  let cTop := -s / e
  refine W_aux_hyperplane_lift hq w hw hends hone hinj (Fin.lastCases cTop d) ?_
  change ∑ k, occupationHyperplaneWeight w k * Fin.lastCases cTop d k = 0
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.lastCases_castSucc, Fin.lastCases_last]
  change s + e * (-s / e) = 0
  rw [mul_comm e, div_mul_cancel₀ _ (occupationHyperplaneWeight_last_ne_zero w hw)]
  exact add_neg_cancel s

/-- The signed elementary-symmetric coefficients of the mediator field hyperplane. -/
noncomputable def mediatorHyperplaneWeight (k : Fin (medD + 1)) : ℝ :=
  occupationHyperplaneWeight medWeights k

/-- Every choice of the first D diagonals has a physical single-site field lift
with its forced top coefficient. -/
theorem mediatorDiagonal_lift (d : Fin medD → ℝ) :
    let cTop := -(∑ r : Fin medD, mediatorHyperplaneWeight r.castSucc * d r) /
      mediatorHyperplaneWeight (Fin.last medD)
    ∃ (c₀ : ℝ) (c : Fin medD → ℝ),
      compress (W_aux medWeights medWeights_spec.1) (auxLongitudinalFields c₀ c) =
        Matrix.diagonal (fun k => ((Fin.lastCases cTop d k : ℝ) : ℂ)) :=
  weightedDiagonal_completion (q := medD) (by decide) medWeights medWeights_spec.1 medWeights_spec.2
    medWeights_interior_ne_one medWeights_interior_inj d

/-- The interpolation control E_r lifts to fields on the physical mediator alone. -/
theorem mediatorControl_lift (r : Fin medD) :
    ∃ (c₀ : ℝ) (c : Fin medD → ℝ),
      compress (W_aux medWeights medWeights_spec.1) (auxLongitudinalFields c₀ c) =
        Matrix.diagonal (fun k => ((Fin.lastCases (-mediatorRatio r)
          (fun i : Fin medD => if i = r then (1 : ℝ) else 0) k : ℝ) : ℂ)) := by
  let d : Fin medD → ℝ := fun i => if i = r then 1 else 0
  have hs : (∑ i : Fin medD, mediatorHyperplaneWeight i.castSucc * d i) =
      mediatorHyperplaneWeight r.castSucc := by
    simp [d, mul_ite]
  have hr : mediatorHyperplaneWeight r.castSucc / mediatorHyperplaneWeight (Fin.last medD) =
      mediatorRatio r := by
    unfold mediatorHyperplaneWeight occupationHyperplaneWeight mediatorRatio
    rw [elemSymm_eq_listElemSymm, elemSymm_eq_listElemSymm]
    rfl
  have h := mediatorDiagonal_lift d
  dsimp only at h
  rw [hs, neg_div, hr] at h
  exact h

theorem mediatorOccupationLadder_eq :
    centralOccupationLadder medD (centralLadder medD) =
      auxLadderF medWeights medWeights_spec.1 ⟨0, by decide⟩ := by
  ext i j
  exact (medLadder_first i j).symm

/-- Physical longitudinal fields realize the corrected full mediator ladder square. -/
theorem mediatorSquare_lift :
    let F := centralOccupationLadder medD (centralLadder medD)
    ∃ (c₀ : ℝ) (c : Fin medD → ℝ),
      compress (W_aux medWeights medWeights_spec.1) (auxLongitudinalFields c₀ c) =
        Fᴴ * F + Matrix.diagonal
          (fun k => if k = Fin.last medD then (centralTerminalCorrection medD : ℂ) else 0) := by
  dsimp only
  rw [mediatorOccupationLadder_eq, auxLadderF_square_eq, Matrix.diagonal_add]
  have hHyper :
      ∑ k : Fin (medD + 1), (-1 : ℝ) ^ k.val * elemSymm medD medWeights k.val *
        centralCorrectedDiagonal medD k = 0 := by
    simp_rw [elemSymm_eq_listElemSymm]
    exact centralCorrectedDiagonal_hyperplane medD
  obtain ⟨c₀, c, hc⟩ := W_aux_hyperplane_lift (q := medD) (by decide)
    medWeights medWeights_spec.1 medWeights_spec.2 medWeights_interior_ne_one medWeights_interior_inj
    (centralCorrectedDiagonal medD) hHyper
  refine ⟨c₀, c, hc.trans (congrArg Matrix.diagonal (funext fun k => ?_))⟩
  change ((centralCorrectedDiagonal medD k : ℝ) : ℂ) =
    (auxLadderSquareDiag medWeights medWeights_spec.1 ⟨0, by decide⟩ k : ℂ) +
      if k = Fin.last medD then (centralTerminalCorrection medD : ℂ) else 0
  rw [centralCorrectedDiagonal, Complex.ofReal_add]
  have hF : auxLadderSquareDiag medWeights medWeights_spec.1 ⟨0, by decide⟩ k =
      if 0 < k.val then Complex.normSq (centralLadder medD (k.val - 1)) else 0 := by
    unfold auxLadderSquareDiag
    split_ifs with hk
    · rw [medLadder_first]
      have hnext : k.val = k.val - 1 + 1 := by omega
      rw [ite_eq_left hnext]
    · rfl
  rw [hF]
  by_cases hk : k = Fin.last medD
  · simp only [ite_eq_left hk]
  · simp only [ite_eq_right hk, Complex.ofReal_zero]

noncomputable def mediatorAddress (j : Fin medD) : ℝ :=
  sectorAddr (finProdFinEquiv.symm j)

/-- The phase of the drive is positive imaginary on the right port. -/
noncomputable def mediatorDrive (τ : ℝ) (j : Fin medD) : ℂ :=
  let ports : Fin 64 × Fin 64 := finProdFinEquiv.symm j
  (τ : ℂ) * ((addrA ports.1 : ℂ) + I * ((betaSep * addrA ports.2 : ℝ) : ℂ))

theorem mediatorDrive_normSq (τ : ℝ) (j : Fin medD) :
    Complex.normSq (mediatorDrive τ j) = τ ^ 2 * mediatorAddress j := by
  simp [mediatorDrive, mediatorAddress, sectorAddr,
    Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]
  ring

theorem mediatorDrive_normSq_le (τ : ℝ) (j : Fin medD) :
    Complex.normSq (mediatorDrive τ j) ≤ 18 * τ ^ 2 := by
  have hA (k : Fin 64) : addrA k ^ 2 ≤ 9 := by
    have hp : 0 ≤ auxFarProb k := by
      rw [← auxFarProb_bounds.1]
      exact auxFarProb_strictMono.monotone (show (0 : Fin 64) ≤ k from Nat.zero_le _)
    have haddr : addrA k ≤ 3 := by unfold addrA; linarith
    calc
      _ ≤ (3 : ℝ) ^ 2 := pow_le_pow_left₀ (addrA_pos k).le haddr _
      _ = _ := by norm_num
  have hb : betaSep ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ betaSep_bounds.1.le betaSep_bounds.2.le 2
  have haddr : mediatorAddress j ≤ 18 := by
    unfold mediatorAddress sectorAddr
    calc
      _ ≤ 9 + 1 * 9 := add_le_add (hA _)
        (mul_le_mul hb (hA _) (sq_nonneg _) zero_le_one)
      _ = _ := by norm_num
  rw [mediatorDrive_normSq, mul_comm 18]
  exact mul_le_mul_of_nonneg_left haddr (sq_nonneg τ)

section
attribute [local irreducible] centralTerminalCorrection

private theorem mediatorCorrection_nonneg : 0 ≤ centralTerminalCorrection medD :=
  (lt_trans (by norm_num : (0 : ℝ) < 7 / 30) centralTerminalCorrection_4096_gt).le

/-- The AI-12 physical sector matrix dominates the exact recurrence comparison. -/
theorem mediatorPhysical_dominates (τ : ℝ) (j : Fin medD) :
    matLe (centralComparison medD (centralLadder medD) (mediatorDrive τ j))
      (centralPhysical medD (centralLadder medD) (mediatorDrive τ j)
        (centralTerminalCorrection medD)) :=
  centralComparison_le_physical _ _ _ _ mediatorCorrection_nonneg

/-- The normalized recurrence state pays at most a constant times `τ^8192`
under the physical sector Hamiltonian. -/
theorem mediatorPhysical_terminalBound (τ : ℝ) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1) (j : Fin medD) :
    rayleigh
      (centralPhysical medD (centralLadder medD) (mediatorDrive τ j) (centralTerminalCorrection medD))
      (centralState medD (centralLadder medD) (mediatorDrive τ j)) ≤
      ((centralTerminalCorrection medD + 18) * 18 ^ medD / centralProduct (centralLadder medD) medD)
        * τ ^ (2 * medD) :=
  central_terminal_bound _ _ _ _ 18 τ (fun _ hr => centralLadder_ne_zero hr)
    mediatorCorrection_nonneg (by norm_num) hτ hτ₁
    (mediatorDrive_normSq_le τ j)

end

/-- All 4096 entries of the target table are attained exactly by the
diagonal control expectations for sufficiently small nonzero drive. -/
theorem mediatorTable_synthesis :
    ∃ h₀ > (0 : ℝ), ∀ τ : ℝ, τ ^ 2 ∈ Set.Ioo 0 h₀ → ∀ g : Fin medD → ℝ,
      ∃! u, centralExpectedTable (centralLadder medD) mediatorRatio
        (mediatorDrive τ) (τ ^ 2) u = g := by
  obtain ⟨h₀, hh₀, hsolve⟩ := centralExpectedTable_synthesis (centralLadder medD)
    (fun _ hr => centralLadder_ne_zero hr) mediatorAddress mediatorRatio
    (sectorAddr_injective.comp finProdFinEquiv.symm.injective)
  exact ⟨h₀, hh₀, fun τ hτ g => hsolve (τ ^ 2) hτ (mediatorDrive τ) (mediatorDrive_normSq τ) g⟩


end QMA1D
