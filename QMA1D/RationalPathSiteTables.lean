import QMA1D.PathSiteEnergy
import QMA1D.SiteRationalLookupPrecision
import QMA1D.ExactDyadicScales

/-! Read the odd-even source bond and compute the site-stage occupation lookup table. -/

namespace QMA1D

open Matrix
open scoped Kronecker

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def rationalPathBondTarget {n : ℕ} (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat)
    (e : Fin (n-1)) : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) GaussianRat :=
  let A := Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (H e)
  if pathSiteIsOdd (bondLeft e) then A else Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) A

def rationalPathSiteScales (n : ℕ) (c η : ℚ) : ℚ × ℚ :=
  let s := floorDyadicScale (c*η/(n : ℚ)^2)
  (s^253,s)

def rationalPathSiteTables {n : ℕ} (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat)
    (t s μ : ℚ) (stride extra contact p : ℕ) (e : Fin (n-1)) : Fin 64 × Fin 64 → ℚ :=
  siteScheduledLookup (pathOddPort e) (pathEvenPort e) t s μ stride extra contact p (rationalPathBondTarget H e)

noncomputable section

private theorem rationalPathBondTarget_exact (inp : HNNInput)
    (H : Fin (inp.n-1) → Matrix (Fin 64) (Fin 64) GaussianRat)
    (hH : ∀ e, (H e).map gaussianRatComplex=inp.bond e) (e : Fin (inp.n-1)) :
    (rationalPathBondTarget H e).map gaussianRatComplex=pathBondTarget inp e := by
  unfold rationalPathBondTarget pathBondTarget
  split <;> ext i j : 1
  · exact congrFun (congrFun (hH e) (finProdFinEquiv i)) (finProdFinEquiv j)
  · exact congrFun (congrFun (hH e) (finProdFinEquiv i.swap)) (finProdFinEquiv j.swap)

private theorem dyadicInterval_unique {x : ℝ} {a b : ℕ}
    (haL : x/2<(1/2 : ℝ)^a) (ha : (1/2 : ℝ)^a≤x)
    (hbL : x/2<(1/2 : ℝ)^b) (hb : (1/2 : ℝ)^b≤x) : a=b := by
  have h (u v : ℕ) (h : u<v) (hl : x/2<(1/2 : ℝ)^v) (hu : (1/2 : ℝ)^u≤x) : False := by
    have hh := pow_le_pow_of_le_one (by norm_num : (0 : ℝ)≤1/2) (by norm_num : (1/2 : ℝ)≤1) (Nat.succ_le_of_lt h)
    rw [pow_succ] at hh
    linarith only [hh,hl,hu]
  exact le_antisymm (le_of_not_gt (fun h' => h b a h' haL hb)) (le_of_not_gt (fun h' => h a b h' hbL ha))

theorem floorDyadicScale_matches {x : ℚ} {k : ℕ} (h : 0<x)
    (hL : (x : ℝ)/2<(1/2 : ℝ)^k) (hU : (1/2 : ℝ)^k≤(x : ℝ)) :
    (floorDyadicScale x : ℝ)=(1/2 : ℝ)^k := by
  let j := ceilDyadicExponent (1/x)
  have hJ : (floorDyadicScale x : ℝ)=(1/2 : ℝ)^j := by
    simp only [floorDyadicScale,j,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one]
  refine hJ.trans (congrArg (fun z : ℕ => (1/2 : ℝ)^z) ?_)
  by_cases hx : x≤1
  · obtain ⟨hl,hu⟩ := floorDyadicScale_spec h hx
    have hlR := (Rat.cast_lt (K := ℝ)).mpr hl
    have huR := (Rat.cast_le (K := ℝ)).mpr hu
    rw [hJ,Rat.cast_div,Rat.cast_ofNat] at hlR
    rw [hJ] at huR
    exact dyadicInterval_unique hlR huR hL hU
  · have hJ₀ : j=0 := by
      unfold j ceilDyadicExponent
      rw [if_pos (div_le_one_of_le₀ (le_of_not_ge hx) h.le)]
    have hp : (1/2 : ℝ)^k≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hun : (1 : ℝ)≤(x : ℝ) := (Rat.cast_le (K := ℝ)).mpr (le_of_not_ge hx)
    rw [hJ₀]
    exact dyadicInterval_unique (by rw [pow_zero]; linarith only [hL,hp]) (by rwa [pow_zero]) hL hU

/-- The rational lookup approximation follows the same staggered drives as the spectral proof. -/
theorem rationalPathSiteTables_energy :
    ∃ (C G : ℝ) (c μ : ℚ) (stride extra contact : ℕ), 0<C ∧ 0<G ∧ 0<c ∧ 0<μ ∧ 0<stride ∧
      ∀ (inp : HNNInput) {η : ℚ}, 0<η → η≤1 →
        ∀ H : Fin (inp.n-1) → Matrix (Fin 64) (Fin 64) GaussianRat,
          (∀ e, (H e).map gaussianRatComplex=inp.bond e) →
          let t := (rationalPathSiteScales inp.n c η).1
          let s := (rationalPathSiteScales inp.n c η).2
          ∃ g : Fin (inp.n-1) → Fin 64 × Fin 64 → ℝ,
            (∀ e a, |g e a|≤G/((t : ℝ)^(2*a.1.val)*(s : ℝ)^(2*a.2.val))) ∧
            (∀ p e a, |(rationalPathSiteTables H t s μ stride extra contact p e a : ℝ)-g e a|≤
              C*(1/2 : ℝ)^p*SitePort.scale (t : ℂ) a.1*SitePort.scale (s : ℂ) a.2) ∧
            Emin inp.totalHamiltonian-2*(η : ℝ)≤Emin (pathSiteHamiltonian (t : ℝ) (s : ℝ) g) ∧
            Emin (pathSiteHamiltonian (t : ℝ) (s : ℝ) g)≤Emin inp.totalHamiltonian+(η : ℝ) := by
  obtain ⟨C,r,μ,stride,extra,contact,hC,hr,hr₁,hμ,hStride,hSolve⟩ := siteScheduledLookup_error
  obtain ⟨D,r',hD,hr',_,hInv⟩ := siteExactMomentBasis_inverse_uniform
  let ρ := min r r'
  obtain ⟨G,c,hG,hc,hSite⟩ := exists_path_site_energy_at_cutoff ρ (lt_min hr hr')
  refine ⟨C,G,c,μ,stride,extra,contact,hC,hG,hc,hμ,hStride,?_⟩
  intro inp η hη hη₁ H hH t s
  have hηR : 0<(η : ℝ) := Rat.cast_pos.mpr hη
  have hηR₁ : (η : ℝ)≤1 := (Rat.cast_le (K := ℝ)).mpr hη₁
  obtain ⟨k,g,hLo,hUp,hSmall,hLocal,hGtab,_,hEnergy⟩ := hSite inp (η : ℝ) hηR hηR₁
  let x := c*η/(inp.n : ℚ)^2
  have hn : 0 < inp.n := (by decide : 0<2).trans_le inp.hn
  have hnQ : 0<(inp.n : ℚ) := Nat.cast_pos.mpr hn
  have hx : 0<x := by dsimp only [x]; positivity
  have hXR : (x : ℝ)=(c : ℝ)*(η : ℝ)/(inp.n : ℝ)^2 := by
    simp only [x,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast]
  have hS : (s : ℝ)=(1/2 : ℝ)^k := by
    apply floorDyadicScale_matches hx
    · rw [hXR,div_div,mul_comm ((inp.n : ℝ)^2)]
      exact hLo
    · rwa [hXR]
  have hT : (t : ℝ)=((1/2 : ℝ)^k)^253 := by
    change ((s^253 : ℚ) : ℝ)=_
    rw [Rat.cast_pow,hS]
  have hs : 0<s := Rat.cast_pos.mp (hS.symm ▸ pow_pos (by norm_num : (0 : ℝ)<1/2) k)
  have ht : 0<t := pow_pos hs _
  have hsρ : (s : ℝ)≤ρ := hS.symm ▸ hSmall
  have hs₁ : (s : ℝ)≤1 := hsρ.trans ((min_le_left _ _).trans hr₁)
  have htρ : (t : ℝ)≤ρ := (show (t : ℝ)≤(s : ℝ) by
    change ((s^253 : ℚ) : ℝ)≤_
    rw [Rat.cast_pow]
    exact (pow_le_pow_of_le_one (Rat.cast_nonneg.mpr hs.le) hs₁ (by decide : 1≤253)).trans_eq (pow_one _)).trans hsρ
  refine ⟨g,?_ ,?_ ,?_⟩
  · intro e a
    rw [hT,hS]
    exact hGtab e a
  · intro p e a
    let L := pathOddPort e
    let R := pathEvenPort e
    let K := pathBondTarget inp e
    let M := rationalPathBondTarget H e
    have hM : M.map gaussianRatComplex=K := rationalPathBondTarget_exact inp H hH e
    obtain ⟨f,hF,_,hApprox⟩ := hSolve L R t s ht hs (htρ.trans (min_le_left _ _)) (hsρ.trans (min_le_left _ _))
      M (by rw [hM]; exact pathBondTarget_isHermitian _ _) (by rw [hM]; exact pathBondTarget_norm_le _ _)
    have hnt : ‖(t : ℂ)‖≤r' := by
      rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_of_nonneg (Rat.cast_nonneg.mpr ht.le)]
      exact htρ.trans (min_le_right _ _)
    have hns : ‖(s : ℂ)‖≤r' := by
      rw [← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_of_nonneg (Rat.cast_nonneg.mpr hs.le)]
      exact hsρ.trans (min_le_right _ _)
    have hu := (hInv L (t : ℂ) hnt).1
    have hv := (hInv R (s : ℂ) hns).1
    have hG : matrixPullback (L.encoding (t : ℂ) ⊗ₖ R.encoding (s : ℂ)) (siteBondLookup L R (g e))=K := by
      rw [← Complex.ofReal_ratCast,← Complex.ofReal_ratCast,hT,hS]
      exact hLocal e
    have he : f a=g e a := by
      have hf := lookupSolution_scaledEntry (p := L) (q := R) (t := (t : ℂ)) (s := (s : ℂ))
        (by exact_mod_cast ht.ne') (by exact_mod_cast hs.ne') hu hv (hM ▸ hF) a.1 a.2
      have hg := lookupSolution_scaledEntry (p := L) (q := R) (t := (t : ℂ)) (s := (s : ℂ))
        (by exact_mod_cast ht.ne') (by exact_mod_cast hs.ne') hu hv hG a.1 a.2
      exact Complex.ofReal_injective (hf.symm.trans hg)
    rw [← he]
    exact hApprox p a
  · rw [hT,hS]
    exact hEnergy

end
end QMA1D
