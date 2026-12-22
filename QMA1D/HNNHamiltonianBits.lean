import QMA1D.HNNGateBits
import QMA1D.HNNGatePrecisionBits

/-! Reduced binary widths for the executable eight-state bond and threshold coefficients. -/

namespace QMA1D

open Matrix
open scoped Kronecker

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem hnnProjector_bits {ι : Type*} [DecidableEq ι] (test : ι → Bool) (x y : ι) :
    GaussianRatFitsBits 1 (hnnRationalProjector test x y) := by
  simp only [hnnRationalProjector,Matrix.diagonal_apply]
  split_ifs <;> first | exact GaussianRatFitsBits.one | exact GaussianRatFitsBits.zero

private theorem hnnTransition_bits (r : HNNRule) (G : Matrix (Fin 4) (Fin 4) GaussianRat)
    {p : ℕ} (hp : 1≤p) (hG : ∀ i j, GaussianRatFitsBits p (G i j)) (x y : HNNPairBasis) :
    GaussianRatFitsBits p (hnnRationalTransition r G x y) := by
  simp only [hnnRationalTransition,Matrix.of_apply]
  split_ifs <;> first | exact hG _ _ | exact GaussianRatFitsBits.one.mono hp | exact GaussianRatFitsBits.zero.mono hp

private theorem hnnPropagation_bits (w i : ℕ) (G : Matrix (Fin 4) (Fin 4) GaussianRat)
    {p : ℕ} (hp : 1≤p) (hG : ∀ i j, GaussianRatFitsBits p (G i j)) (x y : HNNPairBasis) :
    GaussianRatFitsBits (5+Fintype.card HNNRule*(p+p+2)) (hnnRationalPropagation w i G x y) := by
  simp only [hnnRationalPropagation,Matrix.add_apply,Matrix.sum_apply]
  have hSum := GaussianRatFitsBits.sum Finset.univ
    (fun r : HNNRule => (if r.atBond w i then -(hnnRationalTransition r G+(hnnRationalTransition r G)ᴴ) else 0) x y)
    (p+p+1) (fun r _ => by
      split
      · simp only [Matrix.neg_apply,Matrix.add_apply,Matrix.conjTranspose_apply]
        exact ((hnnTransition_bits r G hp hG x y).add (hnnTransition_bits r G hp hG y x).star).neg
      · exact GaussianRatFitsBits.zero.mono (by omega))
  refine ((hnnProjector_bits _ x y).add (hnnProjector_bits _ x y) |>.add hSum).mono ?_
  simp only [Finset.card_univ,show p+p+1+1=p+p+2 by omega]
  omega

private theorem hnnScaledProjector_bits {ι : Type*} [DecidableEq ι] (test : ι → Bool) (x y : ι)
    {D : ℚ} {q : ℕ} (hD : RatFitsBits q D) :
    GaussianRatFitsBits (q+1) ((gaussianRatScale D 1 • hnnRationalProjector test) x y) := by
  simp only [Matrix.smul_apply,smul_eq_mul,hnnRationalProjector,Matrix.diagonal_apply]
  split_ifs <;> simp only [mul_zero,mul_one]
  · exact GaussianRatFitsBits.one.scale hD
  · exact GaussianRatFitsBits.zero.mono (by omega)
  · exact GaussianRatFitsBits.zero.mono (by omega)

private theorem hnnPhysicalBond_bits (w i : ℕ) {D J : ℚ} {q p : ℕ} (G : Matrix (Fin 4) (Fin 4) GaussianRat)
    (hD : RatFitsBits q D) (hJ : RatFitsBits q J) (hp : 1≤p)
    (hG : ∀ x y, GaussianRatFitsBits p (G x y)) (x y : HNNPairBasis) :
    GaussianRatFitsBits (2*q+9+Fintype.card HNNRule*(p+p+2)) (hnnRationalPhysicalBond w i D J G x y) := by
  simp only [hnnRationalPhysicalBond,Matrix.add_apply]
  have hL := hnnScaledProjector_bits (fun v => !hnnAllowedPair (hnnBondPosition w i) (hnnPairLabel v)) x y hD
  simp only [Matrix.smul_apply,smul_eq_mul]
  have hSimple : gaussianRatScale J 1 * hnnRationalPropagation w i G x y =
      gaussianRatScale J (hnnRationalPropagation w i G x y) := by
    apply QuadraticAlgebra.ext <;> simp [gaussianRatScale,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
  rw [hSimple]
  exact (hL.add ((hnnPropagation_bits w i G hp hG x y).scale hJ)).mono (by omega)

private theorem hnnPhysicalSite_bits (L anc i : ℕ) {D J : ℚ} {q : ℕ}
    (hD : RatFitsBits q D) (hJ : RatFitsBits q J) (x y : HNNBasis) :
    GaussianRatFitsBits (3*q+7) (hnnRationalPhysicalSite L anc i D J x y) := by
  simp only [hnnRationalPhysicalSite,Matrix.add_apply]
  have hL : GaussianRatFitsBits (q+1)
      ((if i=0 then gaussianRatScale D 1 • hnnRationalProjector (fun x : HNNBasis => !hnnLeftAllowed x.label) else 0) x y) := by
    split
    · exact hnnScaledProjector_bits _ x y hD
    · exact GaussianRatFitsBits.zero.mono (by omega)
  have hR : GaussianRatFitsBits (q+3)
      ((if i+1=L then gaussianRatScale D 1 • hnnRationalProjector (fun x : HNNBasis => !hnnRightAllowed x.label) +
        hnnRationalProjector (fun x : HNNBasis => x == .active false) else 0) x y) := by
    split
    · rw [Matrix.add_apply]
      exact (hnnScaledProjector_bits _ x y hD).add (hnnProjector_bits _ x y)
    · exact GaussianRatFitsBits.zero.mono (by omega)
  have hIni : GaussianRatFitsBits (q+1)
      ((if i%2=0 ∧ i/2<anc then gaussianRatScale J 1 • hnnRationalProjector
        (fun x : HNNBasis => x == (if i==0 then .active true else .data true)) else 0) x y) := by
    split
    · exact hnnScaledProjector_bits _ x y hJ
    · exact GaussianRatFitsBits.zero.mono (by omega)
  have h := (hL.add hR).add hIni
  exact h.mono (by omega)

theorem hnnRationalGroupedBond_bits (w anc n : ℕ) {D J : ℚ} {q p : ℕ}
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) GaussianRat) (e : Fin (n+1))
    (hD : RatFitsBits q D) (hJ : RatFitsBits q J) (hp : 1≤p)
    (hG : ∀ x y, GaussianRatFitsBits p (gate e x y)) (x y : Fin 64) :
    GaussianRatFitsBits (8*q+25+Fintype.card HNNRule*(p+p+2)) (hnnRationalGroupedBond w anc n D J gate e x y) := by
  unfold hnnRationalGroupedBond
  simp only [Matrix.submatrix_apply,Matrix.add_apply]
  generalize (finProdFinEquiv (m := 8) (n := 8)).symm x = x'
  generalize (finProdFinEquiv (m := 8) (n := 8)).symm y = y'
  have hE := hnnPhysicalBond_bits w e.val (gate e) hD hJ hp hG
    ((hnnBasisIndexEquiv.symm.prodCongr hnnBasisIndexEquiv.symm) x')
    ((hnnBasisIndexEquiv.symm.prodCongr hnnBasisIndexEquiv.symm) y')
  have hL : GaussianRatFitsBits (3*q+7)
      (((hnnRationalPhysicalSite (n+2) anc e.val D J).submatrix hnnBasisOfIndex hnnBasisOfIndex ⊗ₖ 1) x' y') := by
    simp only [Matrix.kroneckerMap_apply,Matrix.submatrix_apply,Matrix.one_apply]
    split
    · rw [mul_one]
      exact hnnPhysicalSite_bits _ _ _ hD hJ _ _
    · rw [mul_zero]
      exact GaussianRatFitsBits.zero.mono (by omega)
  have hR : GaussianRatFitsBits (3*q+7)
      ((if e=Fin.last n then 1 ⊗ₖ (hnnRationalPhysicalSite (n+2) anc (n+1) D J).submatrix hnnBasisOfIndex hnnBasisOfIndex else 0) x' y') := by
    split
    · simp only [Matrix.kroneckerMap_apply,Matrix.submatrix_apply,Matrix.one_apply]
      split
      · rw [one_mul]
        exact hnnPhysicalSite_bits _ _ _ hD hJ _ _
      · rw [zero_mul]
        exact GaussianRatFitsBits.zero.mono (by omega)
    · exact GaussianRatFitsBits.zero.mono (by omega)
  exact ((hE.add hL).add hR).mono (by omega)

private theorem hnnNat_lt_two_pow_of_polynomial {x C L k : ℕ} (h : x≤C*L^k) :
    x<2^(C.log2+1+k*(L.log2+1)) := by
  have hL : L^k≤(2^(L.log2+1))^k := Nat.pow_le_pow_left Nat.lt_log2_self.le k
  calc
    x ≤ C*(2^(L.log2+1))^k := h.trans (Nat.mul_le_mul_left C hL)
    _ < 2^(C.log2+1)*(2^(L.log2+1))^k :=
      Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by positivity)
    _ = _ := by
      rw [← pow_mul,Nat.mul_comm (L.log2+1),← pow_add]

private theorem hnnClockScanLimit_poly (L : ℕ) (hL : 1≤L) : hnnClockScanLimit L+1≤14*L^3 := by
  have h₀ : 1≤L^3 := one_le_pow₀ hL
  have h₁ := Nat.pow_le_pow_right hL (by decide : 1≤3)
  have h₂ := Nat.pow_le_pow_right hL (by decide : 2≤3)
  rw [pow_one] at h₁
  unfold hnnClockScanLimit
  calc
    _ = 4*L^3+3*L^2+4*L+3 := by ring
    _ ≤ 4*L^3+3*L^3+4*L^3+3*L^3 := by omega
    _ = _ := by ring

/-- The gate schedule, local penalties, and thresholds have logarithmic width in the clock length. -/
theorem hnnCompileDyadicEncoding_bits : ∃ C : ℕ, ∀ {w : ℕ} (hw : 2≤w)
    (anc : ℕ) (g : FiniteAdjacentCircuit w),
    let L := 2*w*(g.length+1)
    let N := (hnnCompiledClockTrace w (g.length+1)).length+1
    let b := C*(L.log2+1)
    (∀ e x y, GaussianRatFitsBits b (hnnCompileDyadicBond hw anc g e x y)) ∧
    RatFitsBits b (hnnCompileRationalThresholds L N).1 ∧ RatFitsBits b (hnnCompileRationalThresholds L N).2 := by
  obtain ⟨C₁,hC₁,hNorm⟩ := hnnCompileNormalizer_poly
  let C₀ := ⌈C₁⌉₊
  let D := 24*224794360001^2*14+2*224794360001+1
  let J := 1960000
  let G := 48*14*114688*1960000*2
  let Q := max D J
  let R := Fintype.card HNNRule
  refine ⟨8*(Q.log2+18)+25+R*(2*(G.log2+12)+2)+(C₀.log2+19)+64,?_⟩
  intro w hw anc g L N W
  let l := L.log2+1
  have hl : 1≤l := by omega
  have hL : 2≤L := (by omega : 2≤2*w).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos g.length))
  have hN : N≤hnnClockScanLimit L+1 := Nat.succ_le_succ (hnnCompiledClockTrace_length_le w (g.length+1))
  let q := Q.log2+1+17*l
  let p := G.log2+2+10*l
  let u := C₀.log2+2+17*l
  have hQ : q≤(Q.log2+18)*l := by dsimp only [q]; nlinarith only [hl, Nat.mul_le_mul_left (Q.log2+1) hl]
  have hP : p≤(G.log2+12)*l := by dsimp only [p]; nlinarith only [hl, Nat.mul_le_mul_left (G.log2+2) hl]
  have hU : u≤(C₀.log2+19)*l := by dsimp only [u]; nlinarith only [hl, Nat.mul_le_mul_left (C₀.log2+2) hl]
  obtain ⟨hJ,_,hD⟩ := hnnCompileWeights_poly L N (by omega) hN
  have hD' : hnnCompileParentWeight L N≤Q*L^17 := hD.trans (Nat.mul_le_mul_right _ (le_max_left _ _))
  have hJ' : hnnCompilePropagationWeight L≤Q*L^17 :=
    hJ.trans (Nat.mul_le_mul (le_max_right _ _) (Nat.pow_le_pow_right (by omega) (by decide)))
  have hDq : RatFitsBits q (hnnCompileParentWeight L N : ℚ) :=
    ratFitsBits_natCast _ (hnnNat_lt_two_pow_of_polynomial hD') (by dsimp only [q]; omega)
  have hJq : RatFitsBits q (hnnCompilePropagationWeight L : ℚ) :=
    ratFitsBits_natCast _ (hnnNat_lt_two_pow_of_polynomial hJ') (by dsimp only [q]; omega)
  have hGate : hnnCompileGatePrecision L N+1≤p := by
    have h := hnnCompileGatePrecision_bound (by omega : 0<L) (by dsimp only [N]; omega) hN
    unfold p G l
    omega
  let B := hnnCompileNormalizer L N
  let e := ceilDyadicExponent (hnnCompileBondBudget L N)
  have hB : (2^e : ℕ)≤C₀*L^17 := by
    apply (Nat.cast_le (α := ℚ)).mp
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    change B≤(C₀ : ℚ)*(L : ℚ)^17
    exact (hNorm L N (by omega) hN).trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity))
  have hBwidth := (pow_right_strictMono₀ (by decide : 1<(2 : ℕ))).lt_iff_lt.mp
    (hnnNat_lt_two_pow_of_polynomial hB)
  have hBU : RatFitsBits u (2*B) := by
    change RatFitsBits u (2*2^e)
    rw [← pow_succ']
    exact ratFitsBits_mono (by unfold u; omega) (ratFitsBits_two_pow (e+1))
  have hBne : (2*B : ℚ)≠0 := by unfold B hnnCompileNormalizer; positivity
  have hBig : 8*q+25+R*(p+p+2)+u≤W := by
    have h₁ := Nat.mul_le_mul_left 8 hQ
    have h₂ := Nat.mul_le_mul_left R (show p+p+2≤(2*(G.log2+12)+2)*l by
      rw [Nat.add_mul,Nat.mul_assoc,two_mul]; omega)
    have h₃ : 25≤25*l := by omega
    have h₄ : 64≤64*l := by omega
    change 8*q+25+R*(p+p+2)+u≤(8*(Q.log2+18)+25+R*(2*(G.log2+12)+2)+(C₀.log2+19)+64)*l
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc R]
    omega
  refine ⟨?_,?_⟩
  · intro j x y
    unfold hnnCompileDyadicBond
    simp only [Matrix.smul_apply,smul_eq_mul]
    have hScale (a : ℚ) (z : GaussianRat) : gaussianRatScale a 1*z=gaussianRatScale a z := by
      apply QuadraticAlgebra.ext <;> simp [gaussianRatScale,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
        QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]
    rw [hScale]
    let gates (i : Fin ((L-2)+1)) := hnnDyadicGateSchedule g (hnnCompileGatePrecision L N) (Fin.cast (by omega) i)
    have hG : ∀ i j', GaussianRatFitsBits p (gates j i j') := fun i j' =>
      (hnnDyadicGateSchedule_bits g _ _ i j').mono hGate
    have hLocal := hnnRationalGroupedBond_bits w anc (L-2) gates j hDq hJq (by dsimp only [p]; omega) hG x y
    have hW : u+(8*q+25+R*(p+p+2))≤W := by omega
    exact (hLocal.scale (ratFitsBits_inv hBU hBne)).mono hW
  · have hNsmall := hN.trans (hnnClockScanLimit_poly L (by omega))
    let b := (14 : ℕ).log2+1+3*l
    have hNq : RatFitsBits b (N : ℚ) :=
      ratFitsBits_natCast _ (hnnNat_lt_two_pow_of_polynomial hNsmall) (by dsimp only [b]; omega)
    have hn : (N : ℚ)≠0 := Nat.cast_ne_zero.mpr (by dsimp only [N]; omega)
    have hRat (a d : ℚ) (k₁ k₂ : ℕ) (ha : RatFitsBits k₁ a) (hd : RatFitsBits k₂ d) (hd₀ : d≠0) :
        RatFitsBits (b+k₁+k₂) (a/(d*(N : ℚ))) :=
      ratFitsBits_mono (by omega) (ratFitsBits_div ha (ratFitsBits_mul hd hNq) (mul_ne_zero hd₀ hn))
    have hη := hRat 1 48 1 7 (by unfold RatFitsBits; decide) (by unfold RatFitsBits; decide) (by decide)
    have ha := hRat 1 3 1 3 (by unfold RatFitsBits; decide) (by unfold RatFitsBits; decide) (by decide)
    have hb := hRat 5 12 4 5 (by unfold RatFitsBits; decide) (by unfold RatFitsBits; decide) (by decide)
    have hW : 2*b+18+u≤W := by
      have hh : 2*b+18≤32*l := by dsimp only [b]; change 2*(3+1+3*l)+18≤32*l; omega
      change 2*b+18+u≤(8*(Q.log2+18)+25+R*(2*(G.log2+12)+2)+(C₀.log2+19)+64)*l
      rw [Nat.add_mul,Nat.add_mul]
      omega
    have hSa := ratFitsBits_div (ratFitsBits_add ha hη) hBU hBne
    have hSb := ratFitsBits_div (ratFitsBits_add hb (ratFitsBits_neg hη)) hBU hBne
    change RatFitsBits W ((1/(3*(N : ℚ))+1/(48*(N : ℚ)))/(2*B)) ∧
      RatFitsBits W ((5/(12*(N : ℚ))-1/(48*(N : ℚ)))/(2*B))
    have hWa : ((b+1+3)+(b+1+7)+1)+u≤W := by omega
    have hWb : ((b+4+5)+(b+1+7)+1)+u≤W := by omega
    exact ⟨ratFitsBits_mono hWa hSa,by simpa only [sub_eq_add_neg] using ratFitsBits_mono hWb hSb⟩

end QMA1D
