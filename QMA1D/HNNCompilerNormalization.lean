import QMA1D.HNNCompilerMargin
import QMA1D.ExactDyadicScales

/-! A computable power-of-two normalization for the explicit circuit Hamiltonian. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator Kronecker

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def hnnCompileBondBudget (length duration : ℕ) : ℕ :=
  4096*(5*hnnCompileParentWeight length duration+114692*hnnCompilePropagationWeight length+2)

def hnnCompileNormalizer (length duration : ℕ) : ℚ :=
  (2 : ℚ)^ceilDyadicExponent (hnnCompileBondBudget length duration)

private theorem hnnCompileBondBudget_pos (L N : ℕ) : 1≤hnnCompileBondBudget L N := by
  have h : 1≤5*hnnCompileParentWeight L N+114692*hnnCompilePropagationWeight L+2 :=
    (by decide : 1≤2).trans (Nat.le_add_left _ _)
  exact h.trans (Nat.le_mul_of_pos_left _ (by decide))

noncomputable section

private theorem hnnProjector_entry_bound {ι : Type*} [DecidableEq ι] (test : ι → Bool) (x y : ι) :
    ‖hnnLocalProjector test x y‖≤1 := by
  by_cases h : x=y
  · subst y
    cases ht : test x <;> simp [hnnLocalProjector,ht]
  · simp [hnnLocalProjector,Matrix.diagonal_apply_ne _ h]

private theorem hnnPhysicalSite_entry_bound (length ancillas i : ℕ) (D J : ℝ)
    (hD : 0≤D) (hJ : 0≤J) (x y : HNNBasis) :
    ‖hnnPhysicalSiteBlock length ancillas i D J x y‖≤2*D+J+1 := by
  have hScale (p : HNNBasis → Bool) (a : ℝ) (ha : 0≤a) : ‖(a : ℂ)*hnnLocalProjector p x y‖≤a := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_right ha (hnnProjector_entry_bound p x y)
  let L : Complex := if i=0 then (D : ℂ)*hnnLeftPenaltyProjector x y else 0
  let R : Complex := if i+1=length then (D : ℂ)*hnnRightPenaltyProjector x y+hnnRejectProjector x y else 0
  let I : Complex := if i%2=0 ∧ i/2<ancillas then (J : ℂ)*hnnAncillaProjector (i==0) x y else 0
  have hL : ‖L‖≤D := by
    dsimp only [L]
    split
    · exact hScale _ D hD
    · simpa only [norm_zero] using hD
  have hR : ‖R‖≤D+1 := by
    dsimp only [R]
    split
    · exact (norm_add_le _ _).trans (add_le_add (hScale _ D hD) (hnnProjector_entry_bound _ _ _))
    · simpa only [norm_zero] using add_nonneg hD zero_le_one
  have hI : ‖I‖≤J := by
    dsimp only [I]
    split
    · exact hScale _ J hJ
    · simpa only [norm_zero] using hJ
  have hApply : hnnPhysicalSiteBlock length ancillas i D J x y=L+R+I := by
    simp only [hnnPhysicalSiteBlock,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,L,R,I]
    split_ifs <;> rfl
  rw [hApply]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))).trans
    ((add_le_add (add_le_add hL hR) hI).trans_eq (by ring))

private theorem hnnPhysicalBond_entry_bound (width i : ℕ) (D J : ℝ)
    (hD : 0≤D) (hJ : 0≤J) (G : Matrix (Fin 4) (Fin 4) ℂ) (hG : Gᴴ*G=1) (x y : HNNPairBasis) :
    ‖hnnPhysicalBondBlock width i D J G x y‖≤D+114690*J := by
  have hB (x y : HNNPairBasis) : ‖hnnPropagationBondBlock width i G x y‖≤114690 := by
    letI : Nonempty HNNPairBasis := ⟨(.dead,.dead)⟩
    exact ((matrix_entry_norm_le_operatorNorm _ x y).trans_eq (operatorNorm_eq_l2 _)).trans
      (hnnPropagationBondBlock_norm_le width i G hG)
  simp only [hnnPhysicalBondBlock,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hD]
    exact mul_le_of_le_one_right hD (hnnProjector_entry_bound _ _ _)
  · rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hJ,mul_comm (114690:ℝ)]
    exact mul_le_mul_of_nonneg_left (hB x y) hJ

theorem hnnGroupedHamiltonianBlock_budget (width ancillas n : ℕ) (D J : ℝ)
    (hD : 0≤D) (hJ : 0≤J) (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hG : ∀ i, (gate i)ᴴ*gate i=1) (e : Fin (n+1)) :
    opNorm (hnnGroupedHamiltonianBlock width ancillas n D J J gate e)≤4096*(5*D+114692*J+2) := by
  have hSite (i : ℕ) (x y : Fin 8) :
      ‖hnnHamiltonianSiteBlock (n+2) ancillas i D J x y‖≤2*D+J+1 :=
    hnnPhysicalSite_entry_bound (n+2) ancillas i D J hD hJ _ _
  have hBond (x y : Fin 8 × Fin 8) :
      ‖hnnHamiltonianBondBlock width e.val D J (gate e) x y‖≤D+114690*J :=
    hnnPhysicalBond_entry_bound width e.val D J hD hJ (gate e) (hG e) _ _
  have hEye (x y : Fin 8) : ‖(1 : Matrix (Fin 8) (Fin 8) ℂ) x y‖≤1 := by
    by_cases h : x=y <;> simp [Matrix.one_apply,h]
  rw [show (4096 : ℝ)=Fintype.card (Fin 64)*Fintype.card (Fin 64) by norm_num]
  apply operatorNorm_le_card_mul_entry_bound
  intro x y
  let i := (finProdFinEquiv (m := 8) (n := 8)).symm x
  let j := (finProdFinEquiv (m := 8) (n := 8)).symm y
  let B := hnnHamiltonianBondBlock width e.val D J (gate e) i j
  let L := (hnnHamiltonianSiteBlock (n+2) ancillas e.val D J ⊗ₖ 1) i j
  let T := (if e=Fin.last n then 1 ⊗ₖ hnnHamiltonianSiteBlock (n+2) ancillas (n+1) D J else 0) i j
  change ‖B+L+T‖≤_
  have hL : ‖L‖≤2*D+J+1 := by
    dsimp only [L]
    rw [Matrix.kronecker_apply,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hEye _ _)).trans (hSite _ _ _)
  have hT : ‖T‖≤2*D+J+1 := by
    dsimp only [T]
    split
    · rw [Matrix.kronecker_apply,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hEye _ _)).trans (hSite _ _ _)
    · simp only [Matrix.zero_apply,norm_zero]
      positivity
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))).trans
    ((add_le_add (add_le_add (hBond i j) hL) hT).trans_eq (by ring))

theorem hnnCompileNormalizer_poly :
    ∃ C : ℚ, 0<C ∧ ∀ L N : ℕ, 1≤L → N≤hnnClockScanLimit L+1 →
      hnnCompileNormalizer L N ≤ C*(L : ℚ)^17 := by
  let D : ℕ := 24*224794360001^2*14+2*224794360001+1
  let C : ℕ := 2*4096*(5*D+114692*1960000+2)
  refine ⟨C,by dsimp only [C]; positivity,fun L N hL hN => ?_⟩
  have hK : 1≤hnnCompileBondBudget L N := hnnCompileBondBudget_pos L N
  have hSpec := (ceilDyadicExponent_spec (q := hnnCompileBondBudget L N) (by exact_mod_cast hK)).2
  have hNat : 2*hnnCompileBondBudget L N≤C*L^17 := by
    obtain ⟨hJ,_,hD⟩ := hnnCompileWeights_poly L N hL hN
    have hJ' : hnnCompilePropagationWeight L≤1960000*L^17 :=
      hJ.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (by decide)))
    have h₂ : 2≤2*L^17 := by
      simpa only [mul_one] using Nat.mul_le_mul_left 2 (one_le_pow₀ hL (n := 17))
    unfold hnnCompileBondBudget
    calc
      _ ≤ 2*(4096*(5*(D*L^17)+114692*(1960000*L^17)+2*L^17)) := by gcongr
      _ = _ := by dsimp only [C]; ring
  exact hSpec.le.trans (by exact_mod_cast hNat)

theorem hnnCompiledVerifier_normalized {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (ancillas : ℕ) (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hGate : ∀ i, (gate i)ᴴ*gate i=1) :
    let H := hnnCompiledVerifier hw hr ancillas gate
    let B := hnnCompileNormalizer (2*width*rounds) ((hnnCompiledClockTrace width rounds).length+1)
    ∃ K : HNNInput, K.n=2*width*rounds ∧
      (Emin K.totalHamiltonian≤K.a ↔ Emin H.toMatrix≤H.a) ∧
      (K.b≤Emin K.totalHamiltonian ↔ H.b≤Emin H.toMatrix) ∧
      1/(168*((2*width*rounds : ℕ) : ℝ)^3*(B : ℝ))≤K.δ := by
  let L := 2*width*rounds
  let N := (hnnCompiledClockTrace width rounds).length+1
  let H := hnnCompiledVerifier hw hr ancillas gate
  let B := hnnCompileNormalizer L N
  let D := hnnCompileParentWeight L N
  let J := hnnCompilePropagationWeight L
  have hK : 1≤hnnCompileBondBudget L N := hnnCompileBondBudget_pos L N
  have hR : (hnnCompileBondBudget L N : ℚ)≤B :=
    (ceilDyadicExponent_spec (by exact_mod_cast hK)).1
  have hB' : (hnnCompileBondBudget L N : ℝ)≤(B : ℝ) := by exact_mod_cast hR
  have hB : 1≤(B : ℝ) := (show (1 : ℝ)≤(hnnCompileBondBudget L N : ℝ) by exact_mod_cast hK).trans hB'
  have hD : 0≤(D : ℝ) := Nat.cast_nonneg _
  have hJ : 0≤(J : ℝ) := Nat.cast_nonneg _
  have hLocal : ∀ e, opNorm (H.bond e)≤(hnnCompileBondBudget L N : ℝ) := by
    change ∀ e, opNorm ((hnnCompiledVerifier hw hr ancillas gate).bond e)≤_
    rw [hnnCompiledVerifier_integer_parameters]
    intro e
    unfold hnnRawHamiltonianAt hnnRawHamiltonian
    dsimp only
    refine (hnnGroupedHamiltonianBlock_budget width ancillas (L-2) D J hD hJ _
      (fun i => hGate _) e).trans_eq ?_
    unfold hnnCompileBondBudget
    push_cast
    rfl
  have hGap := (hnnCompiledVerifier_raw_gap hw hr ancillas gate).2
  have hGapUpper : H.b-H.a≤(B : ℝ) := by
    refine le_trans ?_ hB
    rw [hGap.1]
    have hN : 1≤((hnnCompiledClockTrace width rounds).length+1 : ℝ) :=
      le_add_of_nonneg_left (Nat.cast_nonneg _)
    exact div_le_one_of_le₀ (by linarith only [hN]) (by positivity)
  let K := normalizeRawHNN H B hB (fun e => (hLocal e).trans hB') hGapUpper
  have hSpec := normalizeRawHNN_promises H B hB (fun e => (hLocal e).trans hB') hGapUpper
  have hBpos : 0<(B : ℝ) := zero_lt_one.trans_le hB
  refine ⟨K,(hnnCompiledVerifier_raw_gap hw hr ancillas gate).1,hSpec.1,hSpec.2.1,?_⟩
  rw [hSpec.2.2]
  change 1/(168*(L : ℝ)^3*(B : ℝ))≤(H.b-H.a)/(B : ℝ)
  calc
    _ = (1/(168*(L : ℝ)^3))/(B : ℝ) := (div_div _ _ _).symm
    _ ≤ _ := div_le_div_of_nonneg_right hGap.2 hBpos.le

end
end QMA1D
