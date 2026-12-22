import QMA1D.RationalLongitudinalCompiler
import QMA1D.RationalRotatedBackground
import QMA1D.RationalCoreAxisContraction
import QMA1D.ReferenceLogicalError
import QMA1D.PartIILongitudinalReduction

/-! A rational compilation of the paper's fixed longitudinal family. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 2600000
set_option maxRecDepth 8192

def partIILongitudinalBackgroundTol (δ : ℚ) (m C : ℕ) : ℚ := δ/(7680*(m+1 : ℚ)*(C+1 : ℚ))

def partIICompileXYZLongitudinal {m : ℕ} (b : Bool) (Crot prot : ℕ) (c₀ δ : ℚ) (C p₀ : ℕ)
    (Hbg : RationalXYZChain (m+1)) (u : Fin (m+1) → ℚ) : RationalXYZChain (referenceChainLength m) × ℚ :=
  let p := sufficientDyadicBits prot (partIILongitudinalBackgroundTol δ m Crot)
  let R := referenceCoreZRotationContractRat b Crot p
  let d := δ/2
  let bits := partIIOutputGrid c₀ d m
  let Q := partIIComputedLongitudinalCoefficients c₀ d C p₀ (referenceRotatedInteractionsRat Hbg R)
    (referenceRotatedLocalTermsRat Hbg R) u
  (⟨0,fun e => fixedPhysicalExchangeRat e.val,fun q a => roundNearestDyadicRat bits (Q.1 q a)⟩,
    roundNearestDyadicRat bits Q.2)

theorem partIICompileXYZLongitudinal_support {m : ℕ} (b : Bool) (Crot prot : ℕ) (c₀ δ : ℚ) (C p₀ : ℕ)
    (Hbg : RationalXYZChain (m+1)) (u v : Fin (m+1) → ℚ) (q : Fin (referenceChainLength m)) (a : PauliAxis)
    (h : ∀ i, q≠referenceLongitudinalSite i ∨ a≠.Z) :
    (partIICompileXYZLongitudinal b Crot prot c₀ δ C p₀ Hbg u).1.field q a=
      (partIICompileXYZLongitudinal b Crot prot c₀ δ C p₀ Hbg v).1.field q a := by
  exact congrArg (roundNearestDyadicRat (partIIOutputGrid c₀ (δ/2) m))
    (partIIComputedLongitudinalCoefficients_support c₀ (δ/2) C p₀ _ _ u v q a h)

noncomputable section

private theorem PartIIOutputSpec.shiftInput_half {m : ℕ} {E F α δ : ℝ} (hα : 0<α) (hδ : 0<δ)
    {H : XYZChain (referenceChainLength m)} {ω : ℚ}
    (h : PartIIOutputSpec E α (δ/2) H ω) (hE : |E-F|≤δ/32) : PartIIOutputSpec F α δ H ω := by
  have hErr : |Emin H.toMatrix-(ω : ℝ)-α*F|≤α*δ/8 := by
    rw [show Emin H.toMatrix-(ω : ℝ)-α*F=(Emin H.toMatrix-(ω : ℝ)-α*E)+α*(E-F) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_nonneg hα.le]
    exact (add_le_add h.energy_budget (mul_le_mul_of_nonneg_left hE hα.le)).trans_eq (by ring)
  have hP := mul_pos hα hδ
  exact ⟨h.scalar_zero,h.exchange_word,h.fields_rational,h.local_field_length,
    hErr.trans (by linarith only [hP]),hErr.trans_lt (by linarith only [hP]),h.band,h.common_dyadic_mesh⟩

private theorem partIILongitudinalBackgroundTol_error {δ : ℚ} (hδ : 0<δ) (m C p₀ : ℕ) :
    let p := sufficientDyadicBits p₀ (partIILongitudinalBackgroundTol δ m C)
    10*(m+1 : ℝ)*(24*(C : ℝ)/(2 : ℝ)^p)≤(δ : ℝ)/32 := by
  intro p
  have hTol : 0<partIILongitudinalBackgroundTol δ m C := by unfold partIILongitudinalBackgroundTol; positivity
  have h := (Rat.cast_le (K := ℝ)).mpr (sufficientDyadicBits_mesh p₀ hTol)
  change ((1/(2 : ℚ)^p : ℚ) : ℝ)≤(partIILongitudinalBackgroundTol δ m C : ℝ) at h
  simp only [partIILongitudinalBackgroundTol,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,
    Rat.cast_one,Rat.cast_mul,Rat.cast_add] at h
  let m' := (m+1 : ℝ)
  let C' := (C : ℝ)
  calc
    _ = (240*m'*C')*(1/(2 : ℝ)^p) := by dsimp only [m',C']; ring
    _ ≤ (240*m'*C')*((δ : ℝ)/(7680*m'*(C'+1))) := mul_le_mul_of_nonneg_left h (by dsimp only [m',C']; positivity)
    _ ≤ (240*m'*(C'+1))*((δ : ℝ)/(7680*m'*(C'+1))) := by
      have hδR : 0<(δ : ℝ) := Rat.cast_pos.mpr hδ
      dsimp only [m',C']
      gcongr; linarith
    _ = _ := by dsimp only [m',C']; field_simp; ring

theorem partIICompileXYZLongitudinal_output :
    ∃ (b : Bool) (Crot prot : ℕ) (c₀ : ℚ) (C p₀ : ℕ), 0<c₀ ∧
      ∀ {m : ℕ} {δ : ℚ}, 0<δ → δ≤1 →
        ∀ Hbg : RationalXYZChain (m+1), Hbg.scalar=0 → (∀ e a, |Hbg.exchange e a|≤1) →
          (∀ i a, |Hbg.field i a|≤1) → ∀ u : Fin (m+1) → ℚ, (∀ i, |u i|≤1) →
            let O := partIICompileXYZLongitudinal b Crot prot c₀ δ C p₀ Hbg u
            let K := xyzAddLongitudinal Hbg.interpret (fun i => (u i : ℝ))
            PartIIOutputSpec (Emin K.toMatrix) ((partIIEnergyScale (c₀/2) : ℝ)*(δ : ℝ)^2/(m+1 : ℝ)^6)
              (δ : ℝ) O.1.interpret O.2 := by
  obtain ⟨c₀,C,p₀,b,U,hc₀,hU,hUR,h⟩ := partIIComputedLongitudinalCoefficients_output
  obtain ⟨Crot,prot,hR⟩ := referenceCoreZRotationContractRat_error U hU hUR
  refine ⟨b,Crot,prot,c₀,C,p₀,hc₀,?_⟩
  intro m δ hδ hδ₁ Hbg hS hEx hF u hu O K
  let p := sufficientDyadicBits prot (partIILongitudinalBackgroundTol δ m Crot)
  let R := referenceCoreZRotationContractRat b Crot p
  let J := referenceRotatedInteractionsRat Hbg R
  let F := referenceRotatedLocalTermsRat Hbg R
  let d := δ/2
  let bits := partIIOutputGrid c₀ d m
  let Q := partIIComputedLongitudinalCoefficients c₀ d C p₀ J F u
  let s : Fin (m+1) → ℝ := fun i => (u i : ℝ)
  let T := referenceLogicalHamiltonian (fun e a => (J e a : ℝ)) (fun i => (F i).map gaussianRatComplex)
  let E := 24*(Crot : ℝ)/(2 : ℝ)^p
  let α := (partIIEnergyScale c₀ : ℝ)*(d : ℝ)^2/(m+1 : ℝ)^6
  have hP : prot≤p := sufficientDyadicBits_ge _ _
  obtain ⟨hR₀,hR₁⟩ := hR p hP
  have hE : 0≤E := by dsimp only [E]; positivity
  have hδR : 0<(δ : ℝ) := Rat.cast_pos.mpr hδ
  have hd : 0<d := div_pos hδ (by norm_num)
  have hd₁ : d≤1 := (div_le_div_of_nonneg_right hδ₁ (by norm_num)).trans (by norm_num)
  have hJL := referenceRotatedInteractionsRat_bounds Hbg R U hR₀ hU hEx
  have hFL := referenceRotatedLocalTermsRat_bounds Hbg R U hR₀ hU hF
  have hJR (e a) : |(J e a : ℝ)-referenceRotatedXYZInteractions Hbg.interpret U e a|≤E := by
    refine ((hJL e).2 a).trans ((mul_le_mul_of_nonneg_left hR₁ (by norm_num : (0 : ℝ)≤12)).trans_eq ?_)
    unfold E
    ring
  have hFR (i) : opNorm ((F i).map gaussianRatComplex-referenceRotatedXYZLocalTerms Hbg.interpret U i)≤E := by
    rw [operatorNorm_eq_l2]
    refine ((hFL i).2.2).trans ((mul_le_mul_of_nonneg_left hR₁ (by norm_num : (0 : ℝ)≤6)).trans ?_)
    unfold E
    rw [← mul_div_assoc,← mul_assoc]
    norm_num
    have hC : 0≤(Crot : ℝ)/(2 : ℝ)^p := by positivity
    rw [mul_div_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by norm_num) hC
  have hGap := (referenceLogicalHamiltonian_energy_error (fun e a => (J e a : ℝ))
    (referenceRotatedXYZInteractions Hbg.interpret U) (fun i => (F i).map gaussianRatComplex)
    (referenceRotatedXYZLocalTerms Hbg.interpret U) (referenceLogicalLongitudinal U s) hE hJR hFR).trans
      (partIILongitudinalBackgroundTol_error hδ m Crot prot)
  have hKS : K.scalar=0 := by
    change (Hbg.scalar : ℝ)=0
    rw [hS,Rat.cast_zero]
  rw [referenceLogicalHamiltonian_add_longitudinal,referenceLogicalHamiltonian_rotated_xyz_energy K hKS U hU] at hGap
  have hOut := h hd hd₁ J F (fun e => (hJL e).1) (fun i => ⟨(hFL i).1,(hFL i).2.1⟩) u hu
  have hO : O.1.interpret=partIIRationalRoundedXYZ m bits Q.1 := by
    simp only [O,partIICompileXYZLongitudinal,partIIRationalRoundedXYZ,RationalXYZChain.interpret,
      Rat.cast_zero,fixedPhysicalExchangeRat_exact,p,R,J,F,d,bits,Q]
  have hAlpha : 0<α := by
    have hC : 0<(partIIEnergyScale c₀ : ℝ) := Rat.cast_pos.mpr (by unfold partIIEnergyScale; positivity)
    have hdR : 0<(d : ℝ) := Rat.cast_pos.mpr hd
    unfold α
    positivity
  have hScale : α=(partIIEnergyScale (c₀/2) : ℝ)*(δ : ℝ)^2/(m+1 : ℝ)^6 := by
    simp only [α,d,partIIEnergyScale,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat]
    ring
  have hOut' : PartIIOutputSpec (Emin (T+referenceLogicalLongitudinal U s)) α (d : ℝ)
      (partIIRationalRoundedXYZ m bits Q.1) O.2 := hOut
  have hdR : (d : ℝ)=(δ : ℝ)/2 := by simp only [d,Rat.cast_div,Rat.cast_ofNat]
  rw [hdR] at hOut'
  rw [hO,← hScale]
  exact PartIIOutputSpec.shiftInput_half hAlpha hδR hOut' hGap

end
end QMA1D
