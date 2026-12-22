import QMA1D.PartIILongitudinalProgram
import QMA1D.ReferenceRotatedXYZ

/-! A common fixed-exchange output background for all longitudinal inputs. -/

namespace QMA1D

open Matrix

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Add an input-dependent longitudinal field to a fixed source background. -/
def xyzAddLongitudinal {m : ℕ} (H : XYZChain (m + 1)) (u : Fin (m + 1) → ℝ) : XYZChain (m + 1) :=
  { H with field := fun i a => H.field i a + if a = .Z then u i else 0 }

private theorem sourceXYZLocalTerms_longitudinal {m : ℕ} (H : XYZChain (m + 1)) (u : Fin (m + 1) → ℝ)
    (i : Fin (m + 1)) :
    referenceXYZLocalTerms (xyzAddLongitudinal H u) i =
      referenceXYZLocalTerms H i + (u i : ℂ) • pauliZ := by
  simp only [referenceXYZLocalTerms, xyzAddLongitudinal, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single PauliAxis.Z]
  · simp [pauliMat]
  · intro a _ ha
    simp [ha]
  · simp

theorem referenceLogicalHamiltonian_add_longitudinal {m : ℕ} (H : XYZChain (m + 1))
    (U : Matrix (Fin 2) (Fin 2) ℂ) (u : Fin (m + 1) → ℝ) :
    referenceLogicalHamiltonian (referenceRotatedXYZInteractions H U) (referenceRotatedXYZLocalTerms H U) +
      referenceLogicalLongitudinal U u =
    referenceLogicalHamiltonian (referenceRotatedXYZInteractions (xyzAddLongitudinal H u) U)
      (referenceRotatedXYZLocalTerms (xyzAddLongitudinal H u) U) := by
  have hField (i : Fin (m + 1)) :
      referenceRotatedXYZLocalTerms (xyzAddLongitudinal H u) U i =
        referenceRotatedXYZLocalTerms H U i + (u i : ℂ) • rotatedLogicalPauli U .Z := by
    unfold referenceRotatedXYZLocalTerms
    rw [sourceXYZLocalTerms_longitudinal, map_add, map_smul]
    change _ + (u i : ℂ) • ((Uᴴ)ᴴ * pauliZ * Uᴴ) = _
    rw [Matrix.conjTranspose_conjTranspose]
    rfl
  let J := referenceRotatedXYZInteractions H U
  have hJ : referenceRotatedXYZInteractions (xyzAddLongitudinal H u) U = J := rfl
  rw [hJ]
  simp only [referenceLogicalHamiltonian, referenceLogicalLongitudinal, hField, referenceLogicalField_add,
    referenceLogicalField_smul, Finset.sum_add_distrib, add_assoc]
  rfl

set_option maxHeartbeats 2600000 in
/-- Every fixed source background admits one output family. Within that family, only the Z
fields on the first core spins can change with the longitudinal input. -/
theorem partII_longitudinal_reduction_from_chart
    (hChart : ∀ t : Fin 9 → ℝ, ‖t‖ ≤ responseChartTargetScale →
      ∃ v, responseChartBox v ∧ responseQuadratic (responseGramForms responsePhysicalGram) v = t) :
    ∃ cstar : ℚ, 0 < cstar ∧ ∀ {m : ℕ} (Hbg : XYZChain (m + 1)), Hbg.scalar = 0 →
      (∀ e a, |Hbg.exchange e a| ≤ 1) → (∀ i a, |Hbg.field i a| ≤ 1) →
      ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∃ build : (Fin (m + 1) → ℝ) → XYZChain (referenceChainLength m),
          (∀ u, (∀ i, |u i| ≤ 1) → ∃ ω : ℚ,
            PartIIOutputSpec (Emin (xyzAddLongitudinal Hbg u).toMatrix)
              ((cstar : ℝ) * δ^2 / (m + 1 : ℝ)^6) δ (build u) ω) ∧
          (∀ u v q a, (∀ i, q ≠ referenceLongitudinalSite i ∨ a ≠ .Z) →
            (build u).field q a = (build v).field q a) := by
  obtain ⟨U, μ, κ, hU, hκ, hAxis⟩ := referenceCore_z_logical_axis
  obtain ⟨M, hM, hBg⟩ := partII_field_program_from_chart hChart
  let σ : ℝ := responseChartTargetScale
  have hσ : 0 ≤ σ := by norm_num [σ, responseChartTargetScale]
  have hM' : 0 < M + σ / |κ| := add_pos_of_pos_of_nonneg hM (div_nonneg hσ (abs_nonneg _))
  obtain ⟨cstar, hcstar, hOutput⟩ := partII_uniform_output_of_field_program _ hM'
  refine ⟨cstar, hcstar, ?_⟩
  intro m Hbg hScalar hEx hF δ hδ hδ₁
  let J := referenceRotatedXYZInteractions Hbg U
  let S := referenceRotatedXYZLocalTerms Hbg U
  obtain ⟨P⟩ := hBg J (referenceRotatedXYZInteractions_norm_le Hbg U hU hEx)
    S (referenceRotatedXYZLocalTerms_isHermitian Hbg U) (referenceRotatedXYZLocalTerms_norm_le Hbg U hU hF)
  obtain ⟨ε, bits, hRounded⟩ := hOutput (m := m) hδ hδ₁
  let v (u : Fin (m + 1) → ℝ) (i : Fin (m + 1)) := σ * u i / κ
  let h := ε • P.drive + ε^2 • P.controls
  let O (u : Fin (m + 1) → ℝ) :=
    xyzRoundFields bits (referenceOutputXYZ m (h + referenceLongitudinalCoefficients (ε^2 • v u)))
  refine ⟨O, ?_, ?_⟩
  · intro u hu
    let Pu := partIIFieldProgram_add_longitudinal hM.le P U μ κ hκ hAxis u hu
    obtain ⟨ω, hω⟩ := hRounded Pu
    have hFields : ε • Pu.drive + ε^2 • Pu.controls =
        h + referenceLongitudinalCoefficients (ε^2 • v u) := by
      change ε • P.drive + ε^2 • (P.controls + referenceLongitudinalCoefficients (v u)) = _
      simp only [h, smul_add, referenceLongitudinalCoefficients_smul, add_assoc]
    have hE : Emin (referenceLogicalHamiltonian J S + referenceLogicalLongitudinal U u) =
        Emin (xyzAddLongitudinal Hbg u).toMatrix := by
      change Emin (referenceLogicalHamiltonian (referenceRotatedXYZInteractions Hbg U)
        (referenceRotatedXYZLocalTerms Hbg U) + referenceLogicalLongitudinal U u) = _
      rw [referenceLogicalHamiltonian_add_longitudinal]
      exact referenceLogicalHamiltonian_rotated_xyz_energy (xyzAddLongitudinal Hbg u) hScalar U hU
    refine ⟨ω, ?_⟩
    change PartIIOutputSpec (Emin (xyzAddLongitudinal Hbg u).toMatrix)
      ((cstar : ℝ) * δ^2 / (m + 1 : ℝ)^6) δ
      (xyzRoundFields bits (referenceOutputXYZ m (h + referenceLongitudinalCoefficients (ε^2 • v u)))) ω
    rw [← hFields, ← hE]
    exact hω
  · intro u v' q a hq
    exact (referenceRoundedOutput_longitudinal_support h (ε^2 • v u) bits q a hq).trans
      (referenceRoundedOutput_longitudinal_support h (ε^2 • v v') bits q a hq).symm

end

end QMA1D
