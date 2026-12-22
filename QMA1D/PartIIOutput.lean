import QMA1D.ReferenceRoundedOutput
import QMA1D.ReferenceFieldSize
import QMA1D.ReferenceLogicalEnergy
import QMA1D.UniformPartIIScale
import QMA1D.DyadicBitBounds
import QMA1D.ResponseChart

/-! The bounded second-order field program yields a rational fixed-exchange output. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Convert a single-spin field array to the unpermuted reference coordinates. -/
def referenceBlockFieldMatrix {m : ℕ} (h : ReferencePhysicalFields m) :
    Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ :=
  (referenceOrderMatrix m).symm (referenceFieldMatrix m h)

theorem referenceBlockFieldMatrix_isHermitian {m : ℕ} (h : ReferencePhysicalFields m) :
    (referenceBlockFieldMatrix h).IsHermitian := by
  have hP (q : Fin (referenceChainLength m)) (a : PauliAxis) :
      (embedSite q (pauliMat a)).IsHermitian := by
    rw [← liftSite_eq_embedSite]
    exact liftSite_isHermitian q (pauliMat_isHermitian a)
  have hFields : (referenceFieldMatrix m h).IsHermitian := by
    apply Matrix.IsHermitian.ext
    intro x y
    change (star ((∑ q : Fin (referenceChainLength m), ∑ a : PauliAxis,
      (h q a : ℂ) • embedSite q (pauliMat a)) y x)) =
      (∑ q : Fin (referenceChainLength m), ∑ a : PauliAxis,
        (h q a : ℂ) • embedSite q (pauliMat a)) x y
    simp only [Matrix.sum_apply, star_sum]
    exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun a _ =>
      ((hP q a).smul (Complex.conj_ofReal _)).apply x y
  exact hFields.submatrix (referenceBlockConfig m).symm

theorem referenceBlockFieldMatrix_norm_le {m : ℕ} (h : ReferencePhysicalFields m) :
    ‖referenceBlockFieldMatrix h‖ ≤ referenceFieldSize h := by
  let e := referenceBlockConfig m
  change ‖Matrix.reindex e e (referenceFieldMatrix m h)‖ ≤ _
  rw [← operatorNorm_eq_l2, operatorNorm_reindex, operatorNorm_eq_l2]
  exact referenceFieldMatrix_norm_le h

/-- The two physical field arrays that program the low-energy Hamiltonian. -/
structure PartIIFieldProgram {m : ℕ} (M : ℝ)
    (K : Matrix (ReferenceLogicalState m) (ReferenceLogicalState m) ℂ) where
  drive : ReferencePhysicalFields m
  controls : ReferencePhysicalFields m
  shift : ℝ
  drive_bound : referenceFieldSize drive ≤ M * (m + 1)
  controls_bound : referenceFieldSize controls ≤ M * (m + 1)
  first_order : referenceChainProjector m * referenceBlockFieldMatrix drive * referenceChainProjector m = 0
  second_order : matrixPullback (referenceGroundEncoding m)
      (referenceBlockFieldMatrix controls -
        referenceBlockFieldMatrix drive * referenceChainReducedResolvent m * referenceBlockFieldMatrix drive) =
    (responseChartTargetScale : ℂ) • K + (shift : ℂ) • 1

/-- Guarantees of the scalarless output, with eigenvalues counted with multiplicity. -/
structure PartIIOutputSpec {m : ℕ} (Ein α δ : ℝ) (H : XYZChain (referenceChainLength m))
    (ω : ℚ) : Prop where
  scalar_zero : H.scalar = 0
  exchange_word : ∀ e a, H.exchange e a = fixedPhysicalExchange e.val a
  fields_rational : ∀ q a, ∃ r : ℚ, H.field q a = (r : ℝ)
  local_field_length : ∀ q, Real.sqrt (∑ a, (H.field q a)^2) < 2
  energy_budget : |Emin H.toMatrix - (ω : ℝ) - α * Ein| ≤ 3 * α * δ / 16
  energy_error : |Emin H.toMatrix - (ω : ℝ) - α * Ein| < α * δ / 4
  band : ∃ lo hi : ℝ, (1 / 32 : ℝ) < hi - lo ∧
    eigenvalueMultiset_band (realEigenvalueMultiset H.toMatrix_isHermitian) (2^(m+1)) lo hi
  common_dyadic_mesh : ∃ bits : ℕ, (∃ z : ℤ, ω = (z : ℚ) / 2^bits) ∧
    ∀ q a, ∃ z : ℤ, H.field q a = (z : ℝ) / 2^bits

private theorem referenceChainLength_pos (m : ℕ) : 0 < (referenceChainLength m : ℝ) := by
  exact_mod_cast (show 0 < referenceChainLength m by unfold referenceChainLength; omega)

private theorem partII_exists_rounding_bits (m : ℕ) {tol margin : ℝ} (htol : 0 < tol) (hmargin : 0 < margin) :
    ∃ bits : ℕ, 1 / (2 : ℝ)^bits ≤ tol ∧
      3 * (referenceChainLength m : ℝ) / (2 : ℝ)^bits ≤ tol ∧ 3 / (2 : ℝ)^bits ≤ margin := by
  let N := (referenceChainLength m : ℝ)
  have hN : 0 < N := referenceChainLength_pos m
  obtain ⟨q, hq, hMin⟩ := exists_rat_btwn
    (lt_min htol (lt_min (div_pos htol (by positivity : 0 < 3 * N))
      (div_pos hmargin (by norm_num : (0 : ℝ) < 3))))
  let bits := sufficientDyadicBits 0 q
  have hMesh : 1 / (2 : ℝ)^bits ≤ (q : ℝ) := by
    have h : 1 / (2 : ℚ)^bits ≤ q := sufficientDyadicBits_mesh 0 (Rat.cast_pos.mp hq)
    simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h
  have hMeshOp : 1 / (2 : ℝ)^bits ≤ tol / (3 * N) :=
    hMesh.trans (hMin.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hMeshField : 1 / (2 : ℝ)^bits ≤ margin / 3 :=
    hMesh.trans (hMin.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨bits, hMesh.trans (hMin.le.trans (min_le_left _ _)), ?_, ?_⟩
  · have hh := (le_div_iff₀ (by positivity : 0 < 3 * N)).mp hMeshOp
    convert hh using 1 <;> ring
  · have hh := (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hMeshField
    convert hh using 1 <;> ring

/-- The output bounds tolerate controlled coefficient errors on a common dyadic mesh. -/
def partIIProgramScale (c₀ δ : ℚ) (m : ℕ) : ℚ := c₀*(1/2^90)*δ/(m+1 : ℚ)^3

def partIIEnergyScale (c₀ : ℚ) : ℚ := c₀^2*(1/2^90)^3

theorem partII_uniform_near_output_of_field_program_scale (M : ℝ) (hM : 0 < M) :
    ∃ c₀ : ℚ, 0<c₀ ∧ ∀ {m : ℕ} {δ : ℝ}, 0<δ → δ≤1 →
      let ε := (c₀ : ℝ)*responseChartTargetScale*δ/(m+1 : ℝ)^3
      let α := (partIIEnergyScale c₀ : ℝ)*δ^2/(m+1 : ℝ)^6
      ∀ bits : ℕ,
        1/(2 : ℝ)^bits≤α*δ/16 →
        3*(referenceChainLength m : ℝ)/(2 : ℝ)^bits≤α*δ/16 →
        3/(2 : ℝ)^bits≤(2-Real.sqrt 3)/4 →
        ∀ {K : Matrix (ReferenceLogicalState m) (ReferenceLogicalState m) ℂ}
          (P : PartIIFieldProgram M K) (R : XYZChain (referenceChainLength m)) (r : ℚ),
          let O := referenceOutputXYZ m (ε • P.drive + ε^2 • P.controls)
          R.scalar=0 →
          (∀ e a, R.exchange e a=fixedPhysicalExchange e.val a) →
          (∃ z : ℤ, r=(z : ℚ)/2^bits) →
          (∀ q a, ∃ z : ℤ, R.field q a=(z : ℝ)/2^bits) →
          opNorm (R.toMatrix-O.toMatrix)≤α*δ/16 →
          |ε^2*P.shift-referenceUnitShift m-(r : ℝ)|≤α*δ/16 →
          (∀ q, Real.sqrt (∑ a, (R.field q a)^2)≤
            Real.sqrt (∑ a, (O.field q a)^2)+(2-Real.sqrt 3)/4) →
          PartIIOutputSpec (Emin K) α δ R r := by
  have hσ : 0 < responseChartTargetScale := by norm_num [responseChartTargetScale]
  have hσ₁ : responseChartTargetScale ≤ 1 := by norm_num [responseChartTargetScale]
  have hg : 0 < referenceChainGap := lt_trans (by norm_num) referenceChainGap_gt
  let τ : ℝ := 2 - Real.sqrt 3
  have hτ : 0 < τ := sub_pos.mpr ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num))
  obtain ⟨c₀, hc₀, hScale⟩ := partII_uniform_rational_scale hσ hσ₁ hg hM hτ
  refine ⟨c₀,hc₀,fun {m δ} hδ hδ₁ => ?_⟩
  let n : ℝ := (m : ℝ) + 1
  let ε := (c₀ : ℝ) * responseChartTargetScale * δ / n^3
  let α := ε^2 * responseChartTargetScale
  let L : ℝ := M * n
  have hn : 1 ≤ n := le_add_of_nonneg_left (Nat.cast_nonneg m)
  obtain ⟨hε, hε₁, hα, hαform, hSmall, hRoundGap, hCubic⟩ := hScale hδ hδ₁ hn
  have hαscale : α = (partIIEnergyScale c₀ : ℝ) * δ^2 / n^6 := by
    change α = (c₀ : ℝ)^2 * responseChartTargetScale^3 * δ^2 / n^6 at hαform
    rw [hαform]
    simp only [partIIEnergyScale, responseChartTargetScale, Rat.cast_mul, Rat.cast_pow, Rat.cast_div,
      Rat.cast_one, Rat.cast_ofNat]
  dsimp only
  rw [← hαscale]
  intro bits _ _ _ K P R r hScalar hExchange hMeshR hMeshField hOpRound hScalarRound hFieldRoundSize
  let O := referenceOutputXYZ m (ε • P.drive+ε^2 • P.controls)
  let V₁ := referenceBlockFieldMatrix P.drive
  let V₂ := referenceBlockFieldMatrix P.controls
  let V := (ε : ℂ) • V₁ + ((ε^2 : ℝ) : ℂ) • V₂
  let h := ε • P.drive + ε^2 • P.controls
  have hFieldEq : referenceFieldMatrix m h = referenceOrderMatrix m V := by
    change referenceFieldMatrix m (ε • P.drive + ε^2 • P.controls) =
      referenceOrderMatrix m ((ε : ℂ) • V₁ + ((ε^2 : ℝ) : ℂ) • V₂)
    simp only [map_add, map_smul, V₁, V₂, referenceBlockFieldMatrix, LinearEquiv.apply_symm_apply,
      RCLike.real_smul_eq_coe_smul (K := ℂ)] <;> rfl
  have hFieldSize : referenceFieldSize h ≤ 2 * ε * L := by
    have hε₂ : ε^2 ≤ ε := by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)]
    calc
      _ ≤ referenceFieldSize (ε • P.drive) + referenceFieldSize (ε^2 • P.controls) :=
        referenceFieldSize_add_le _ _
      _ = ε * referenceFieldSize P.drive + ε^2 * referenceFieldSize P.controls := by
        rw [referenceFieldSize_smul, referenceFieldSize_smul, abs_of_nonneg hε.le, abs_of_nonneg (sq_nonneg _)]
      _ ≤ ε * L + ε^2 * L :=
        add_le_add (mul_le_mul_of_nonneg_left P.drive_bound hε.le)
          (mul_le_mul_of_nonneg_left P.controls_bound (sq_nonneg _))
      _ ≤ _ := by
        have hh := mul_le_mul_of_nonneg_right hε₂ (show 0 ≤ L by dsimp only [L]; positivity)
        linarith
  have hVnorm : ‖V‖ ≤ 2 * ε * L := by
    have hh := referenceFieldMatrix_norm_le h
    rw [hFieldEq] at hh
    change ‖Matrix.reindex (referenceBlockConfig m).symm (referenceBlockConfig m).symm V‖ ≤ _ at hh
    rw [← operatorNorm_eq_l2, operatorNorm_reindex, operatorNorm_eq_l2] at hh
    exact hh.trans hFieldSize
  have hV : V.IsHermitian :=
    ((referenceBlockFieldMatrix_isHermitian P.drive).smul (Complex.conj_ofReal ε)).add
      ((referenceBlockFieldMatrix_isHermitian P.controls).smul (Complex.conj_ofReal (ε^2)))
  have hEnergy := referenceChain_effective_energy_estimate V₁ V₂
    (referenceBlockFieldMatrix_isHermitian _) (referenceBlockFieldMatrix_isHermitian _) P.first_order
    K hσ.le P.second_order hε.le hε₁ (show 0 ≤ L by dsimp only [L]; positivity)
    ((referenceBlockFieldMatrix_norm_le _).trans P.drive_bound)
    ((referenceBlockFieldMatrix_norm_le _).trans P.controls_bound)
    (hSmall.trans ((min_le_left _ _).trans (by linarith)))
  let ω := ε^2 * P.shift - referenceUnitShift m
  have hEnergyO : |Emin O.toMatrix - ω - α * Emin K| ≤ α * δ / 16 := by
    have hEq : Emin O.toMatrix - ω - α * Emin K =
        Emin (referenceChainH0 m + V) - (α * Emin K + ε^2 * P.shift) := by
      rw [referenceOutputXYZ_energy h V hFieldEq]
      dsimp only [ω]
      ring
    rw [hEq]
    exact hEnergy.trans hCubic
  have hFieldRound : |Emin R.toMatrix - Emin O.toMatrix| ≤ α * δ / 16 := by
    letI : NeZero (2^referenceChainLength m) := ⟨by positivity⟩
    exact (emin_sub_abs_le_opNorm _ _).trans hOpRound
  have hBudget : |Emin R.toMatrix - (r : ℝ) - α * Emin K| ≤ 3 * α * δ / 16 := by
    let a := Emin R.toMatrix - Emin O.toMatrix
    let b := Emin O.toMatrix - ω - α * Emin K
    let c := ω - (r : ℝ)
    rw [show Emin R.toMatrix - (r : ℝ) - α * Emin K = a + b + c by dsimp only [a, b, c]; ring]
    calc
      _ ≤ |a| + |b| + |c| := (abs_add_le ..).trans (add_le_add (abs_add_le ..) (le_refl _))
      _ ≤ α * δ / 16 + α * δ / 16 + α * δ / 16 := add_le_add (add_le_add hFieldRound hEnergyO) hScalarRound
      _ = _ := by ring
  have hFinalEnergy : |Emin R.toMatrix - (r : ℝ) - α * Emin K| < α * δ / 4 :=
    hBudget.trans_lt (by linarith [mul_pos hα hδ])
  have hBand := referenceOutputXYZ_near_band h V hV hFieldEq R
    (v := referenceChainGap / 4)
    (by linarith [hVnorm.trans (hSmall.trans (min_le_left _ _)),hOpRound.trans hRoundGap])
    (by linarith)
  refine ⟨hScalar,hExchange,?_ ,fun q => ?_,hBudget,hFinalEnergy,?_ ,⟨bits,hMeshR,hMeshField⟩⟩
  · intro q a
    obtain ⟨z,hz⟩ := hMeshField q a
    exact ⟨(z : ℚ)/2^bits,by simpa only [Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat] using hz⟩
  · have hField : Real.sqrt (∑ a, (O.field q a)^2) ≤ Real.sqrt 3 + referenceFieldSize h :=
      referenceGaugedXYZ_field_length_le h q
    have hSmallField := hFieldSize.trans (hSmall.trans (min_le_right _ _))
    exact (hFieldRoundSize q).trans_lt ((add_le_add (hField.trans (add_le_add (le_refl _) hSmallField))
      (le_refl _)).trans_lt (by dsimp only [τ] at hτ ⊢; linarith only [hτ]))
  · refine ⟨_,_,?_ ,hBand⟩
    linarith [referenceChainGap_gt]

/-- A common grid works for all nearby outputs at the chosen scale. -/
theorem partII_uniform_near_output_of_field_program (M : ℝ) (hM : 0 < M) :
    ∃ cstar : ℚ, 0 < cstar ∧ ∀ {m : ℕ} {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∃ (ε : ℝ) (bits : ℕ),
        let α := (cstar : ℝ)*δ^2/(m+1 : ℝ)^6
        1/(2 : ℝ)^bits≤α*δ/16 ∧
        3*(referenceChainLength m : ℝ)/(2 : ℝ)^bits≤α*δ/16 ∧
        3/(2 : ℝ)^bits≤(2-Real.sqrt 3)/4 ∧
        ∀ {K : Matrix (ReferenceLogicalState m) (ReferenceLogicalState m) ℂ}
          (P : PartIIFieldProgram M K) (R : XYZChain (referenceChainLength m)) (r : ℚ),
          let O := referenceOutputXYZ m (ε • P.drive + ε^2 • P.controls)
          R.scalar=0 →
          (∀ e a, R.exchange e a=fixedPhysicalExchange e.val a) →
          (∃ z : ℤ, r=(z : ℚ)/2^bits) →
          (∀ q a, ∃ z : ℤ, R.field q a=(z : ℝ)/2^bits) →
          opNorm (R.toMatrix-O.toMatrix)≤α*δ/16 →
          |ε^2*P.shift-referenceUnitShift m-(r : ℝ)|≤α*δ/16 →
          (∀ q, Real.sqrt (∑ a, (R.field q a)^2)≤
            Real.sqrt (∑ a, (O.field q a)^2)+(2-Real.sqrt 3)/4) →
          PartIIOutputSpec (Emin K) α δ R r := by
  obtain ⟨c₀,hc₀,hScale⟩ := partII_uniform_near_output_of_field_program_scale M hM
  let cstar := partIIEnergyScale c₀
  refine ⟨cstar,by dsimp only [cstar,partIIEnergyScale]; positivity,fun {m δ} hδ hδ₁ => ?_⟩
  let ε := (c₀ : ℝ)*responseChartTargetScale*δ/(m+1 : ℝ)^3
  let α := (cstar : ℝ)*δ^2/(m+1 : ℝ)^6
  have hα : 0<α := by dsimp only [α,cstar,partIIEnergyScale]; push_cast; positivity
  have hτ : 0<2-Real.sqrt 3 := sub_pos.mpr ((Real.sqrt_lt' (by norm_num : (0 : ℝ)<2)).mpr (by norm_num))
  obtain ⟨bits,hBits,hOp,hField⟩ := partII_exists_rounding_bits m
    (show 0<α*δ/16 by positivity) (show 0<(2-Real.sqrt 3)/4 by positivity)
  refine ⟨ε,bits,hBits,hOp,hField,?_⟩
  exact hScale (m := m) hδ hδ₁ bits hBits hOp hField

/-- The scale and rounding grid can be fixed before choosing the source Hamiltonian or its fields. -/
theorem partII_uniform_output_of_field_program (M : ℝ) (hM : 0 < M) :
    ∃ cstar : ℚ, 0 < cstar ∧ ∀ {m : ℕ} {δ : ℝ}, 0 < δ → δ ≤ 1 →
      ∃ (ε : ℝ) (bits : ℕ), ∀ {K : Matrix (ReferenceLogicalState m) (ReferenceLogicalState m) ℂ}
        (P : PartIIFieldProgram M K), ∃ ω : ℚ,
          PartIIOutputSpec (Emin K) ((cstar : ℝ) * δ^2 / (m + 1 : ℝ)^6) δ
            (xyzRoundFields bits (referenceOutputXYZ m (ε • P.drive + ε^2 • P.controls))) ω := by
  obtain ⟨cstar,hC,hUniform⟩ := partII_uniform_near_output_of_field_program M hM
  refine ⟨cstar,hC,fun {m δ} hδ hδ₁ => ?_⟩
  obtain ⟨ε,bits,hScalar,hOp,hField,hNear⟩ := hUniform (m := m) hδ hδ₁
  refine ⟨ε,bits,fun {K} P => ?_⟩
  let O := referenceOutputXYZ m (ε • P.drive + ε^2 • P.controls)
  let omega := ε^2*P.shift-referenceUnitShift m
  let r := roundDyadic bits omega
  refine ⟨r,hNear P (xyzRoundFields bits O) r rfl (fun _ _ => rfl) ?_ ?_ ?_ ?_ ?_⟩
  · exact ⟨⌊(2 : ℝ)^bits*omega⌋,rfl⟩
  · intro q a
    refine ⟨⌊(2 : ℝ)^bits*O.field q a⌋,?_⟩
    change (roundDyadic bits (O.field q a) : ℝ)=_
    simp only [roundDyadic,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
  · exact (xyzRoundFields_opNorm_error bits O).trans hOp
  · exact (abs_sub_comm ..).trans_le ((roundDyadic_error bits omega).trans hScalar)
  · intro q
    exact (xyzRoundFields_length_le O bits q).trans (add_le_add (le_refl _) hField)

/-- The rounded fixed-exchange output of a bounded field program. -/
theorem partII_output_of_field_program (M : ℝ) (hM : 0 < M) :
    ∃ cstar : ℚ, 0 < cstar ∧ ∀ {m : ℕ}
      {K : Matrix (ReferenceLogicalState m) (ReferenceLogicalState m) ℂ},
      PartIIFieldProgram M K → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 →
        ∃ (H : XYZChain (referenceChainLength m)) (ω : ℚ),
          PartIIOutputSpec (Emin K) ((cstar : ℝ) * δ^2 / (m + 1 : ℝ)^6) δ H ω := by
  obtain ⟨cstar, hcstar, hUniform⟩ := partII_uniform_output_of_field_program M hM
  refine ⟨cstar, hcstar, ?_⟩
  intro m K P δ hδ hδ₁
  obtain ⟨ε, bits, hOutput⟩ := hUniform (m := m) hδ hδ₁
  obtain ⟨ω, hω⟩ := hOutput P
  exact ⟨_, ω, hω⟩

/-- Convert the rounded energy certificate into a rational decision instance. -/
theorem PartIIOutputSpec.decision_thresholds {m : ℕ} {Ein α a b : ℝ}
    {H : XYZChain (referenceChainLength m)} {ω : ℚ}
    (hH : PartIIOutputSpec Ein α (b - a) H ω) (hα : 0 < α) (hab : a < b) :
    ∃ T : ℚ × ℚ,
      (Ein ≤ a → Emin H.toMatrix ≤ (T.1 : ℝ)) ∧
      (b ≤ Ein → (T.2 : ℝ) ≤ Emin H.toMatrix) ∧
      α * (b - a) / 2 ≤ (T.2 : ℝ) - (T.1 : ℝ) := by
  have h : 0 < α * (b - a) / 32 := div_pos (mul_pos hα (sub_pos.mpr hab)) (by norm_num)
  obtain ⟨bits, hBits, _, _⟩ := partII_exists_rounding_bits m h h
  refine ⟨partIIDecisionThresholds bits (ω : ℝ) α a b, ?_⟩
  exact partIIDecisionThresholds_spec bits hα hab hBits hH.energy_budget

end

end QMA1D
