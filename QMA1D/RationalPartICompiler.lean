import QMA1D.RationalPathPhysicalEnergy
import QMA1D.RationalPathMediator
import QMA1D.XYZCoefficientNorm
import QMA1D.PathNormalization

/-! A rational coefficient program for Part I, with a uniform normalizer and promise thresholds. -/

namespace QMA1D

open Matrix

structure PartIRationalParameters where
  tableBound : ℚ
  sitePrecision : ℚ
  siteDrive : ℚ
  siteGram : ℚ
  siteStride : ℕ
  siteExtra : ℕ
  contactExtra : ℕ
  siteNorm : ℚ
  mediatorDrive : ℚ
  mediatorAxis : ℚ
  mediatorReadNorm : ℚ
  mediatorSquareNorm : ℚ
  parentGap : ℚ
  parentNorm : ℚ

def PartIRationalParameters.positiveScales (p : PartIRationalParameters) : Prop :=
  0<p.tableBound ∧ 0<p.siteDrive ∧ 0<p.siteNorm ∧ 0<p.mediatorDrive ∧
  0<p.mediatorReadNorm ∧ 0<p.mediatorSquareNorm ∧ 0<p.parentGap ∧ 0<p.parentNorm

def partIRationalCompute {n : ℕ} (p : PartIRationalParameters) (hn : 2≤n) (δ : ℚ)
    (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat) : RationalXYZChain (nPath n) × ℚ :=
  let η := δ/64
  let t := (rationalPathSiteScales n p.siteDrive η).1
  let s := (rationalPathSiteScales n p.siteDrive η).2
  let prec := rationalPathSiteBits n η t s p.sitePrecision
  let Q := rationalPathSiteTables H t s p.siteGram p.siteStride p.siteExtra p.contactExtra prec
  let τ := rationalPathMediatorDrive n p.mediatorDrive η t s p.tableBound p.siteNorm
  let u := rationalPathMediatorSolution p.mediatorAxis τ Q
  let M := rationalPathPerturbationBudget n t s τ p.tableBound p.siteNorm p.mediatorReadNorm p.mediatorSquareNorm
  let Δ := rationalParentPenalty p.parentGap M η
  let R := rationalPathXYZ (show 1≤n by omega) Δ t s τ p.mediatorAxis u
  let bits := sufficientDyadicBits 0 (η/(xyzCoefficientCount (nPath n) : ℚ))
  let bound := 1+max 0 ((Δ : ℚ)*(n : ℚ)*p.parentNorm+M)
  (R.roundDown bits,(2 : ℚ)^ceilDyadicExponent bound)

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option exponentiation.threshold 8192

private theorem roundDyadicRat_bound (p : ℕ) {x B : ℚ} (h : |(x : ℝ)|+1≤(B : ℝ)) :
    |(roundDyadicRat p x : ℝ)|≤(B : ℝ) := by
  have he := roundDyadic_error p (x : ℝ)
  rw [← roundDyadicRat_eq] at he
  have h₁ : 1/(2 : ℝ)^p≤1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have ht := abs_add_le ((roundDyadicRat p x : ℝ)-(x : ℝ)) (x : ℝ)
  rw [sub_add_cancel] at ht
  exact ht.trans ((add_le_add (he.trans h₁) le_rfl).trans (by rwa [add_comm]))

theorem partIRationalCompute_spec :
    ∃ p : PartIRationalParameters, p.positiveScales ∧ ∀ (inp : HNNInput) {δ : ℚ}, (δ : ℝ)=inp.δ →
      ∀ H : Fin (inp.n-1) → Matrix (Fin 64) (Fin 64) GaussianRat,
        (∀ e, (H e).map gaussianRatComplex=inp.bond e) →
        let Q := (partIRationalCompute p inp.hn δ H).1
        let B := (partIRationalCompute p inp.hn δ H).2
        1≤B ∧ |Emin Q.interpret.toMatrix-Emin inp.totalHamiltonian| < inp.δ/4 ∧
        |(Q.scalar : ℝ)|≤(B : ℝ) ∧ (∀ e a, |(Q.exchange e a : ℝ)|≤(B : ℝ)) ∧
        (∀ i a, |(Q.field i a : ℝ)|≤(B : ℝ)) := by
  obtain ⟨G,C,c,μ,stride,extra,contact,hG,hC,hc,hμ,hStride,hSite⟩ := rationalPathSiteTables_computed_energy
  obtain ⟨Csite,Cr,cMed,β,hCsite,hCr,hcMed,hβ,hMed⟩ := rationalPathMediator_energy
  obtain ⟨B,Cphys,γ,CpNorm,hB,hCphys,hγ,hCpNorm,hPhys⟩ := rationalPathXYZ_energy
  let Cp := max Csite Cphys
  let p : PartIRationalParameters := ⟨G,C,c,μ,stride,extra,contact,Cp,cMed,β,Cr,B,γ,CpNorm⟩
  refine ⟨p,⟨hG,hc,hCsite.trans_le (le_max_left _ _),hcMed,hCr,hB,hγ,hCpNorm⟩,?_⟩
  intro inp δ hδ H hH Q D
  have hδ₀ : 0<δ := Rat.cast_pos.mp (by rw [hδ]; exact inp.hδ_pos)
  have hδ₁ : δ≤1 := by
    apply (Rat.cast_le (K := ℝ)).mp
    rw [hδ,Rat.cast_one]
    exact inp.hδ_le
  let η := δ/64
  have hη : 0<η := div_pos hδ₀ (by norm_num)
  have hη₁ : η≤1 := (div_le_div_of_nonneg_right hδ₁ (by norm_num)).trans (by norm_num)
  let t := (rationalPathSiteScales inp.n c η).1
  let s := (rationalPathSiteScales inp.n c η).2
  obtain ⟨hs,hs₁⟩ := rationalDrive_pos_le_one (x := c*η/(inp.n : ℚ)^2)
  have ht : 0<t := pow_pos hs _
  have hts : t≤s := (pow_le_pow_of_le_one hs.le hs₁ (by decide : 1≤253)).trans_eq (pow_one _)
  let g := rationalPathSiteTables H t s μ stride extra contact (rationalPathSiteBits inp.n η t s C)
  let τ := rationalPathMediatorDrive inp.n cMed η t s G Cp
  let u := rationalPathMediatorSolution β τ g
  have hτ : 0<τ := (rationalDrive_pos_le_one).1
  have hτ₁ : τ≤1 := (rationalDrive_pos_le_one).2
  obtain ⟨hg,hSiteLo,hSiteHi⟩ := hSite inp hη hη₁ H hH
  obtain ⟨hNorm,hMedLo,hMedHi⟩ :=
    hMed inp.hn hη hη₁ ht hts hs₁ hG (le_max_left _ _) g hg
  obtain ⟨hPhysLo,hPhysHi,hPhysNorm⟩ :=
    hPhys inp.hn ht hts hs₁ hτ hτ₁ hβ hη hG (le_max_right _ _) hCr u hNorm
  let M := rationalPathPerturbationBudget inp.n t s τ G Cp Cr B
  let Δ := rationalParentPenalty γ M η
  let F := rationalPathXYZ (show 1 ≤ inp.n from (by decide : 1≤2).trans inp.hn) Δ t s τ β u
  let bits := sufficientDyadicBits 0 (η/(xyzCoefficientCount (nPath inp.n) : ℚ))
  have hQ : Q=F.roundDown bits := rfl
  have hCount : 0<xyzCoefficientCount (nPath inp.n) := by unfold xyzCoefficientCount; omega
  have hCountQ : 0<(xyzCoefficientCount (nPath inp.n) : ℚ) := Nat.cast_pos.mpr hCount
  have hMesh := (Rat.cast_le (K := ℝ)).mpr (sufficientDyadicBits_mesh 0 (div_pos hη hCountQ))
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast] at hMesh
  change 1/(2 : ℝ)^bits≤(η : ℝ)/(xyzCoefficientCount (nPath inp.n) : ℝ) at hMesh
  have hRound := xyzChainRound_energy bits F.interpret
  rw [← RationalXYZChain.interpret_roundDown,← hQ,← mul_one_div] at hRound
  have hRoundMesh : (xyzCoefficientCount (nPath inp.n) : ℝ)*(1/(2 : ℝ)^bits)≤(η : ℝ) := by
    rw [mul_comm]
    exact (le_div_iff₀ (Nat.cast_pos.mpr hCount)).mp hMesh
  have hE := abs_le.mp (hRound.trans hRoundMesh)
  let U := (Δ : ℚ)*(inp.n : ℚ)*CpNorm+M
  let b := 1+max 0 U
  have hb : 1≤b := by dsimp only [b]; linarith only [le_max_left (0 : ℚ) U]
  have hD : D=(2 : ℚ)^ceilDyadicExponent b := rfl
  have hbD := (ceilDyadicExponent_spec hb).1
  have hBD : (U : ℝ)+1≤(D : ℝ) := by
    have hu := (Rat.cast_le (K := ℝ)).mpr (le_max_right (0 : ℚ) U)
    have h := (Rat.cast_le (K := ℝ)).mpr (hD.symm ▸ hbD)
    simp only [b,Rat.cast_add,Rat.cast_one] at h
    linarith only [hu,h]
  have hU : opNorm F.interpret.toMatrix≤(U : ℝ) := by
    simpa only [U,Rat.cast_add,Rat.cast_mul,Rat.cast_natCast,mul_assoc,F,M,Δ] using hPhysNorm
  have hηR : (η : ℝ)=inp.δ/64 := by simp only [η,Rat.cast_div,Rat.cast_ofNat,hδ]
  have hEnergy : |Emin Q.interpret.toMatrix-Emin inp.totalHamiltonian| < inp.δ/4 := by
    have hz : 0 < inp.δ := inp.hδ_pos
    have hlo : Emin inp.totalHamiltonian-7*(η : ℝ)≤Emin Q.interpret.toMatrix := by
      linarith only [hSiteLo,hMedLo,hPhysLo,hE.1]
    have hhi : Emin Q.interpret.toMatrix≤Emin inp.totalHamiltonian+5*(η : ℝ) := by
      linarith only [hSiteHi,hMedHi,hPhysHi,hE.2]
    rw [hηR] at hlo hhi
    exact abs_lt.mpr ⟨by linarith only [hlo,hz],by linarith only [hhi,hz]⟩
  obtain ⟨hS,hJ,hF⟩ := xyzChain_coefficients_le_opNorm F.interpret
  refine ⟨hb.trans (hD.symm ▸ hbD),hEnergy,?_,?_,?_⟩
  · rw [hQ]
    exact roundDyadicRat_bound bits ((add_le_add (hS.trans hU) le_rfl).trans hBD)
  · intro e a
    rw [hQ]
    exact roundDyadicRat_bound bits ((add_le_add ((hJ e a).trans hU) le_rfl).trans hBD)
  · intro i a
    rw [hQ]
    exact roundDyadicRat_bound bits ((add_le_add ((hF i a).trans hU) le_rfl).trans hBD)

end
end QMA1D
