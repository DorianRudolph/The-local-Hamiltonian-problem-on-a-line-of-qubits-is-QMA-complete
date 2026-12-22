import QMA1D.RationalPathSitePrecision
import QMA1D.MediatorPathEnergy
import QMA1D.RationalMediatorReadout

/-! The second stage uses the same dyadic drive and solves the mediator lookup in rational arithmetic. -/

namespace QMA1D

open Matrix

def rationalPathMediatorDrive (n : ℕ) (c η t s G Cparent : ℚ) : ℚ :=
  let R := (n : ℚ)*(Cparent/t^127)
  let Gtab := G/(t^126*s^126)
  let r := 1+R+(n : ℚ)*max 1 Gtab
  floorDyadicScale (c*η/r^2)

def rationalPathMediatorTarget {n : ℕ} (g : Fin (n-1) → Fin 64 × Fin 64 → ℚ)
    (e : Fin (n-1)) (k : Fin medD) : ℚ :=
  let a := (finProdFinEquiv : Fin 64 × Fin 64 ≃ Fin medD).symm k
  g e (if pathSiteIsOdd (bondLeft e) then a else a.swap)

def rationalPathMediatorSolution {n : ℕ} (β τ : ℚ) (g : Fin (n-1) → Fin 64 × Fin 64 → ℚ)
    (e : Fin (n-1)) : Fin medD → ℚ :=
  mediatorTableRat β τ (rationalPathMediatorTarget g e)

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
set_option linter.constructorNameAsVariable false

theorem rationalPathMediatorTarget_exact {n : ℕ} (g : Fin (n-1) → Fin 64 × Fin 64 → ℚ)
    (e : Fin (n-1)) : (fun k => (rationalPathMediatorTarget g e k : ℝ))=
      pathMediatorReadout (fun e a => (g e a : ℝ)) e := rfl

attribute [local irreducible] rationalMediatorNormFactor mediatorReadoutNormFactor

theorem rationalPathMediator_energy :
    ∃ (Csite Cread c β : ℚ), 0<Csite ∧ 0<Cread ∧ 0<c ∧ (β : ℝ)=betaSep ∧
      ∀ {n : ℕ} (hn : 2≤n) {η t s G Cp : ℚ}, 0<η → η≤1 →
        0<t → t≤s → s≤1 → 0<G → Csite≤Cp →
        ∀ g : Fin (n-1) → Fin 64 × Fin 64 → ℚ,
        (∀ e a, |(g e a : ℝ)|≤(G : ℝ)/((t : ℝ)^(2*a.1.val)*(s : ℝ)^(2*a.2.val))) →
        let τ := rationalPathMediatorDrive n c η t s G Cp
        let u (e : Fin (n-1)) (r : Fin medD) := (rationalPathMediatorSolution β τ g e r : ℝ)
        let Gtab := (G : ℝ)/((t : ℝ)^126*(s : ℝ)^126)
        let S := pathSiteHamiltonian (t : ℝ) (s : ℝ) (fun e a => (g e a : ℝ))
        let A := pathMediatorHamiltonian hn (t : ℝ) (s : ℝ) (τ : ℝ) u
        (∀ e, opNorm (rationalMediatorTable (τ : ℝ) (u e))≤(Cread : ℝ)*Gtab/(τ : ℝ)^mStar) ∧
        Emin S-2*(η : ℝ)≤Emin A ∧ Emin A≤Emin S+2*(η : ℝ) := by
  obtain ⟨Cs,hCs,hSquares⟩ := SitePort.square_uniform_norm_bound
  obtain ⟨C,c,hC,hc,hMed⟩ := exists_path_mediator_energy_with_readout
  obtain ⟨j,hβ⟩ := betaSep_dyadic
  let β := (1 : ℚ)/(2 : ℚ)^(j+1)
  have hβR : (β : ℝ)=betaSep := by simp only [β,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,hβ]
  obtain ⟨Csite,hSite⟩ := exists_rat_gt Cs
  let K := rationalMediatorNormFactor*mediatorReadoutNormFactor
  obtain ⟨Cread,hRead⟩ := exists_rat_gt (max 1 K)
  have hSite₀ : 0<(Csite : ℝ) := hCs.trans hSite
  have hOne : (1 : ℝ)≤max 1 K := le_max_left _ _
  have hRead₀ : 0<(Cread : ℝ) := (zero_lt_one.trans_le hOne).trans hRead
  refine ⟨Csite,Cread,c,β,Rat.cast_pos.mp hSite₀,Rat.cast_pos.mp hRead₀,hc,hβR,?_⟩
  intro n hn η t s G Cp hη hη₁ ht hts hs₁ hG hCp g hg τ u Gtab S A
  have hT : 0<(t : ℝ) := Rat.cast_pos.mpr ht
  have hTS : (t : ℝ)≤(s : ℝ) := (Rat.cast_le (K := ℝ)).mpr hts
  have hS : 0<(s : ℝ) := hT.trans_le hTS
  have hS₁ : (s : ℝ)≤1 := (Rat.cast_le (K := ℝ)).mpr hs₁
  have hT₁ := hTS.trans hS₁
  have hCpR : Cs≤(Cp : ℝ) := hSite.le.trans ((Rat.cast_le (K := ℝ)).mpr hCp)
  have hCp₀ : 0<Cp := (Rat.cast_pos.mp hSite₀).trans_le hCp
  have hGR : 0<(G : ℝ) := Rat.cast_pos.mpr hG
  let R := (n : ℝ)*((Cp : ℝ)/(t : ℝ)^127)
  let r := pathMediatorBudget n R Gtab
  let gR (e : Fin (n-1)) (a : Fin 64 × Fin 64) := (g e a : ℝ)
  have hR : (∑ i : Fin n, opNorm (pathWeightedSiteSquare (t : ℝ) (s : ℝ) i))≤R :=
    pathWeightedSiteSquare_norm_sum_le hT hTS hS₁ (hCs.le.trans hCpR) fun p a ha ha₁ =>
      (hSquares p a ha ha₁).trans hCpR
  obtain ⟨k,v,hLo,hHi,hRadius,hTable,hBound,_,_,hEL,hEU⟩ :=
    hMed hn hT hT₁ hS hS₁ hGR.le hR (Rat.cast_pos.mpr hη) ((Rat.cast_le (K := ℝ)).mpr hη₁) gR hg
  let q : ℚ := 1+(n : ℚ)*(Cp/t^127)+(n : ℚ)*max 1 (G/(t^126*s^126))
  let x : ℚ := c*η/q^2
  have hq : 0<q := by dsimp only [q]; positivity
  have hx : 0<x := by dsimp only [x]; positivity
  have hqR : (q : ℝ)=r := by
    simp only [q,r,pathMediatorBudget,R,Gtab,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_natCast,Rat.cast_max]
  have hτ : (τ : ℝ)=(1/2 : ℝ)^k := by
    apply floorDyadicScale_matches hx
    · simp only [x,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,hqR,div_div]
      rw [mul_comm (r^2)]
      exact hLo
    · simpa only [x,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,hqR] using hHi
  have hτR : 0<(τ : ℝ) := hτ.symm ▸ pow_pos (by norm_num : (0 : ℝ)<1/2) k
  have hτ₁ : (τ : ℝ)≤1 := hτ.symm ▸ pow_le_one₀ (by norm_num : (0 : ℝ)≤1/2) (by norm_num)
  have hSafe : (τ : ℝ)^2≤mediatorReadoutRadius := hτ.symm ▸ hRadius
  have hu : u=v := by
    funext e
    apply mediatorReadout_injective (τ : ℝ) hτR hSafe
    have h := mediatorTableRat_solves β τ hβR (Rat.cast_pos.mp hτR) hSafe (rationalPathMediatorTarget g e)
    rw [rationalPathMediatorTarget_exact] at h
    change centralExpectedTable _ _ _ _ (u e)=pathMediatorReadout gR e at h
    rw [h,hτ]
    exact (hTable e).symm
  refine ⟨?_,?_⟩
  · intro e
    have hV : tableSup (u e)≤mediatorReadoutNormFactor*Gtab := by
      rw [hu]
      have hB := pathMediatorReadout_tableSup_le hT hT₁ hS hS₁ hGR.le gR hg e
      have hF : 0≤mediatorReadoutNormFactor := by
        unfold mediatorReadoutNormFactor
        exact mul_nonneg (mul_nonneg (by norm_num) (inverseVandermondeMass_nonneg _))
          (zero_le_one.trans (centralPartition_ge_one _ _ (by norm_num)))
      exact (hBound e).trans (mul_le_mul_of_nonneg_left hB hF)
    refine (rationalMediatorTable_norm (τ : ℝ) hτR hτ₁ (u e)).trans ?_
    apply div_le_div_of_nonneg_right _ (pow_nonneg hτR.le _)
    calc
      _ ≤ rationalMediatorNormFactor*(mediatorReadoutNormFactor*Gtab) :=
        mul_le_mul_of_nonneg_left hV rationalMediatorNormFactor_nonneg
      _ = K*Gtab := by dsimp only [K]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right 1 K).trans hRead.le)
        (div_nonneg hGR.le (mul_nonneg (pow_nonneg hT.le _) (pow_nonneg hS.le _)))
  · dsimp only [A]
    rw [hτ,hu]
    exact ⟨hEL,hEU⟩

end
end QMA1D
