import QMA1D.RationalPathSiteTables
import QMA1D.DyadicBitBounds

/-! A rational precision schedule preserves the site-stage energy and table bounds. -/

namespace QMA1D

open Matrix

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

def rationalPathSiteBits (n : ℕ) (η t s C : ℚ) : ℕ :=
  sufficientDyadicBits 0 (η*(t^126*s^126)/(C*(n : ℚ)))

noncomputable section

private theorem finite_emin_error {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (A B : Matrix ι ι ℂ) : |Emin A-Emin B|≤opNorm (A-B) := by
  let e := Fintype.equivFin ι
  letI : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  let F := Matrix.reindexLinearEquiv ℂ ℂ e e
  have he (A : Matrix ι ι ℂ) : Emin (F A)=Emin A := emin_reindex e A
  have hh := emin_sub_abs_le_opNorm (F A) (F B)
  rw [he A,he B,← map_sub F] at hh
  simpa only [F,Matrix.coe_reindexLinearEquiv,operatorNorm_reindex] using hh

private theorem pathBondOperator_sub {n : ℕ} (f g : Fin (n-1) → Fin 64 × Fin 64 → ℝ) :
    pathBondOperator f-pathBondOperator g=pathBondOperator (fun e a => f e a-g e a) := by
  unfold pathBondOperator
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  let L := liftSitePairLinear (ι := fun i : Fin n => (pathSitePort i).Index)
    (pathBondOdd e) (pathBondEven e) (pathBondOdd_ne_even e)
  have he (u : Fin 64 × Fin 64 → ℝ) : L (pathBondLookup e u)=
      liftSitePair (pathBondOdd e) (pathBondEven e) (pathBondOdd_ne_even e) (pathBondLookup e u) := rfl
  rw [← he,← he,← he,← map_sub]
  congr 1
  unfold pathBondLookup
  let E := Matrix.reindexLinearEquiv ℂ ℂ (pathBondPortEquiv e) (pathBondPortEquiv e)
  have hE (D : Matrix ((pathOddPort e).Index × (pathEvenPort e).Index)
      ((pathOddPort e).Index × (pathEvenPort e).Index) ℂ) :
      E D=Matrix.reindex (pathBondPortEquiv e) (pathBondPortEquiv e) D := rfl
  simp only [← hE,← map_sub E]
  congr 1
  simp only [siteBondLookup,← Matrix.diagonal_sub,Pi.sub_apply,Complex.ofReal_sub]

theorem pathSiteHamiltonian_table_error {n : ℕ} (t s : ℝ)
    (f g : Fin (n-1) → Fin 64 × Fin 64 → ℝ) {ε : ℝ} (hε : 0≤ε)
    (h : ∀ e a, |f e a-g e a|≤ε) :
    |Emin (pathSiteHamiltonian t s f)-Emin (pathSiteHamiltonian t s g)|≤(n : ℝ)*ε := by
  obtain ⟨C,hC,hNorm⟩ := path_bond_operator_norm_bounds
  have hh (e : Fin (n-1)) (a : Fin 64 × Fin 64) :
      |f e a-g e a|≤ε/((1 : ℝ)^(2*a.1.val)*(1 : ℝ)^(2*a.2.val)) := by simpa only [one_pow,one_mul,div_one] using h e a
  refine (finite_emin_error _ _).trans ?_
  rw [pathSiteHamiltonian,pathSiteHamiltonian,add_sub_add_left_eq_sub,pathBondOperator_sub]
  simpa only [one_pow,one_mul,div_one] using
    (hNorm (fun e a => f e a-g e a) hε zero_lt_one le_rfl zero_lt_one le_rfl hh).1

attribute [local irreducible] auxSiteLadder centralProduct

private theorem pathSiteScale_product_bound :
    ∃ B : ℝ, 0<B ∧ ∀ {t s : ℝ}, 0<t → t≤1 → 0<s → s≤1 → ∀ i j : Fin 64,
      SitePort.scale (t : ℂ) i*SitePort.scale (s : ℂ) j≤B/(t^126*s^126) := by
  let C := 1+∑ k : Fin 64, centralProduct auxSiteLadder k.val
  have hP (k : ℕ) : 0≤centralProduct auxSiteLadder k := by
    unfold centralProduct
    exact Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _
  have hMass : 0≤∑ k : Fin 64, centralProduct auxSiteLadder k.val :=
    Finset.sum_nonneg fun k _ => hP k.val
  have hC : 0<C := add_pos_of_pos_of_nonneg zero_lt_one hMass
  have hUpper (x : ℝ) (hx : 0<x) (hx₁ : x≤1) (k : Fin 64) : SitePort.scale (x : ℂ) k≤C/x^126 := by
    have hK : 2*k.val≤126 := by have := k.isLt; omega
    rw [SitePort.scale,Complex.normSq_ofReal,← sq,← pow_mul]
    refine (div_le_div_of_nonneg_right ?_ (pow_nonneg hx.le _)).trans
      (div_le_div_of_nonneg_left hC.le (pow_pos hx _) (pow_le_pow_of_le_one hx.le hx₁ hK))
    exact (Finset.single_le_sum (f := fun k : Fin 64 => centralProduct auxSiteLadder k.val)
      (fun _ _ => hP _) (Finset.mem_univ k)).trans (by dsimp only [C]; linarith)
  refine ⟨C^2,sq_pos_of_pos hC,?_⟩
  intro t s ht ht₁ hs hs₁ i j
  exact (mul_le_mul (hUpper t ht ht₁ i) (hUpper s hs hs₁ j) (SitePort.scale_nonneg ..)
    (div_nonneg hC.le (pow_nonneg ht.le _))).trans_eq (by ring)

theorem rationalDrive_pos_le_one {x : ℚ} : 0<floorDyadicScale x ∧ floorDyadicScale x≤1 := by
  unfold floorDyadicScale
  exact ⟨pow_pos (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem rationalPathSiteTables_computed_energy :
    ∃ (G C c μ : ℚ) (stride extra contact : ℕ), 0<G ∧ 0<C ∧ 0<c ∧ 0<μ ∧ 0<stride ∧
      ∀ (inp : HNNInput) {η : ℚ}, 0<η → η≤1 →
        ∀ H : Fin (inp.n-1) → Matrix (Fin 64) (Fin 64) GaussianRat,
          (∀ e, (H e).map gaussianRatComplex=inp.bond e) →
          let t := (rationalPathSiteScales inp.n c η).1
          let s := (rationalPathSiteScales inp.n c η).2
          let p := rationalPathSiteBits inp.n η t s C
          let q := rationalPathSiteTables H t s μ stride extra contact p
          (∀ e a, |(q e a : ℝ)|≤(G : ℝ)/((t : ℝ)^(2*a.1.val)*(s : ℝ)^(2*a.2.val))) ∧
          Emin inp.totalHamiltonian-3*(η : ℝ)≤Emin (pathSiteHamiltonian (t : ℝ) (s : ℝ) (fun e a => (q e a : ℝ))) ∧
          Emin (pathSiteHamiltonian (t : ℝ) (s : ℝ) (fun e a => (q e a : ℝ)))≤Emin inp.totalHamiltonian+2*(η : ℝ) := by
  obtain ⟨A,G₀,c,μ,stride,extra,contact,hA,hG₀,hc,hμ,hstride,hSite⟩ := rationalPathSiteTables_energy
  obtain ⟨B,hB,hScale⟩ := pathSiteScale_product_bound
  obtain ⟨C,hC⟩ := exists_rat_gt (A*B)
  obtain ⟨G,hG⟩ := exists_rat_gt (G₀+1)
  have hCR : 0<(C : ℝ) := (mul_pos hA hB).trans hC
  have hGR : 0<(G : ℝ) := (by linarith only [hG₀] : 0<G₀+1).trans hG
  refine ⟨G,C,c,μ,stride,extra,contact,Rat.cast_pos.mp hGR,Rat.cast_pos.mp hCR,hc,hμ,hstride,?_⟩
  intro inp η hη hη₁ H hH t s p q
  obtain ⟨g,hg,hApprox,hLo,hUp⟩ := hSite inp hη hη₁ H hH
  obtain ⟨hs,hs₁⟩ := rationalDrive_pos_le_one (x := c*η/(inp.n : ℚ)^2)
  have ht : 0<t := pow_pos hs _
  have ht₁ : t≤1 := pow_le_one₀ hs.le hs₁
  have hS : 0<(s : ℝ) := Rat.cast_pos.mpr hs
  have hT : 0<(t : ℝ) := Rat.cast_pos.mpr ht
  have hS₁ : (s : ℝ)≤1 := (Rat.cast_le (K := ℝ)).mpr hs₁
  have hT₁ : (t : ℝ)≤1 := (Rat.cast_le (K := ℝ)).mpr ht₁
  have hηR : 0<(η : ℝ) := Rat.cast_pos.mpr hη
  have hn : 0 < inp.n := (by decide : 0<2).trans_le inp.hn
  have hnR : 0<(inp.n : ℝ) := Nat.cast_pos.mpr hn
  let v : ℝ := (t : ℝ)^126*(s : ℝ)^126
  have hv : 0<v := by
    change 0<(t : ℝ)^126*(s : ℝ)^126
    exact mul_pos (pow_pos hT 126) (pow_pos hS 126)
  have hDen : 0<(C : ℝ)*(inp.n : ℝ) := mul_pos hCR hnR
  have hMesh : (1/2 : ℝ)^p≤(η : ℝ)*v/((C : ℝ)*(inp.n : ℝ)) := by
    have hTol : 0<η*(t^126*s^126)/(C*(inp.n : ℚ)) :=
      div_pos (mul_pos hη (mul_pos (pow_pos ht 126) (pow_pos hs 126)))
        (mul_pos (Rat.cast_pos.mp hCR) (Nat.cast_pos.mpr hn))
    have h := (Rat.cast_le (K := ℝ)).mpr (sufficientDyadicBits_mesh 0 hTol)
    simpa only [p,rationalPathSiteBits,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_ofNat,
      Rat.cast_natCast,div_pow,one_pow,v] using h
  have hErr (e : Fin (inp.n-1)) (a : Fin 64 × Fin 64) : |(q e a : ℝ)-g e a|≤(η : ℝ)/(inp.n : ℝ) := by
    refine (hApprox p e a).trans ?_
    rw [← Complex.ofReal_ratCast,← Complex.ofReal_ratCast, mul_assoc]
    have hE := hScale hT hT₁ hS hS₁ a.1 a.2
    have h0 := mul_nonneg (SitePort.scale_nonneg (t : ℝ) a.1) (SitePort.scale_nonneg (s : ℝ) a.2)
    calc
      _ ≤ (A*((η : ℝ)*v/((C : ℝ)*(inp.n : ℝ))))*(B/v) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hMesh hA.le) hE h0 (by positivity)
      _ = ((η : ℝ)/(inp.n : ℝ))*(A*B/(C : ℝ)) := by field_simp [hv.ne',hCR.ne',hnR.ne'] <;> ring
      _ ≤ _ := mul_le_of_le_one_right (div_nonneg hηR.le hnR.le) (div_le_one_of_le₀ hC.le hCR.le)
  refine ⟨?_,?_⟩
  · intro e a
    let d := (t : ℝ)^(2*a.1.val)*(s : ℝ)^(2*a.2.val)
    have hd : 0<d := by dsimp only [d]; positivity
    have hd₁ : d≤1 :=
      (mul_le_mul (pow_le_one₀ hT.le hT₁) (pow_le_one₀ hS.le hS₁) (pow_nonneg hS.le _) zero_le_one).trans_eq
        (one_mul 1)
    have hSmall : (η : ℝ)/(inp.n : ℝ)≤1/d := by
      have hηn : (η : ℝ)≤(inp.n : ℝ) := ((Rat.cast_le (K := ℝ)).mpr hη₁).trans (by exact_mod_cast hn)
      exact (div_le_one_of_le₀ hηn hnR.le).trans ((le_div_iff₀ hd).mpr (by simpa only [one_mul] using hd₁))
    have hq := abs_add_le ((q e a : ℝ)-g e a) (g e a)
    rw [sub_add_cancel] at hq
    refine hq.trans ((add_le_add ((hErr e a).trans hSmall) (hg e a)).trans ?_)
    rw [← add_div,add_comm]
    exact div_le_div_of_nonneg_right hG.le hd.le
  · have hε := pathSiteHamiltonian_table_error (t : ℝ) (s : ℝ) (fun e a => (q e a : ℝ)) g
      (div_nonneg hηR.le hnR.le) hErr
    rw [mul_comm,div_mul_cancel₀ _ hnR.ne'] at hε
    have hE := abs_le.mp hε
    exact ⟨by linarith only [hLo,hE.1],by linarith only [hUp,hE.2]⟩

end
end QMA1D
