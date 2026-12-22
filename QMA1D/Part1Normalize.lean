import QMA1D.Part1Promise
import QMA1D.CslibXYZRecords
import QMA1D.RationalPartIHandoff

/-! Normalize arbitrary binary rational coefficients for the dyadic verifier. -/

namespace QMA1D.Part1

open PromiseStatement Turing.MultiTapeTM
open scoped Polynomial

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def coefficientScale (p : ℕ[X]) (l : ℕ) : ℕ := 2*(p.eval l+1)

def verifierGapBound (p : ℕ[X]) (l : ℕ) : ℕ := 2*(coefficientScale p l)^2

def verifierPrecision (p : ℕ[X]) (l : ℕ) : ℕ := 128*(l+1)*(coefficientScale p l)^2

def normalizedHamiltonian (p : ℕ[X]) (l : ℕ) {n : ℕ} (H : RationalXYZChain n) :
    RationalXYZChain n :=
  (H.scale (1/(coefficientScale p l : ℚ))).roundDown (verifierPrecision p l)

def normalizedLower (p : ℕ[X]) (l : ℕ) (a : ℚ) : ℚ :=
  roundDyadicRat (verifierPrecision p l) (a/(coefficientScale p l : ℚ)+1/(8*(coefficientScale p l : ℚ)^2))

def normalizedUpper (p : ℕ[X]) (l : ℕ) (b : ℚ) : ℚ :=
  roundDyadicRat (verifierPrecision p l) (b/(coefficientScale p l : ℚ)-1/(8*(coefficientScale p l : ℚ)^2))

private theorem recordCount_le_encoded (xs : XYZInput) : xs.length ≤ (encXYZ xs).length := by
  have h (xs : XYZInput) : xs.length ≤ (encodedRows binaryRationalWord xs).length := by
    induction xs with
    | nil => simp
    | cons q qs ih =>
      simp only [encodedRows,List.flatMap_cons,List.length_append,List.length_cons,List.length_map,List.length_nil] at ih ⊢
      omega
  change xs.length ≤ (encOpenXYZBits (xs,0)).length
  rw [encOpenXYZBits_length]
  simpa [encOpenXYZ] using
    show xs.length ≤ 4*(encodedRows binaryRationalWord xs).length from (h xs).trans (by omega)

theorem valid_sites_le_bits {p : ℕ[X]} {xs : XYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : Valid p xs H a b) : n ≤ (encXYZ xs).length := by
  have hN := congrArg List.length h.2.1
  rw [xyzValues_length H h.1] at hN
  simp only [List.length_cons,List.length_map] at hN
  have := recordCount_le_encoded xs
  have := h.1
  omega

private theorem inverterMesh {p : ℕ[X]} {l : ℕ} :
    1/(2 : ℝ)^verifierPrecision p l ≤
      1/(128*((l : ℝ)+1)*(coefficientScale p l : ℝ)^2) := by
  have h : verifierPrecision p l ≤ 2^verifierPrecision p l := by
    induction verifierPrecision p l with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ]
      have h₀ : 0 < (2 : ℕ)^k := by positivity
      omega
  have hp : (0 : ℝ) < coefficientScale p l := by
    exact_mod_cast (show 0<coefficientScale p l from by unfold coefficientScale; positivity)
  have h' : (128*((l : ℝ)+1)*(coefficientScale p l : ℝ)^2) ≤ (2 : ℝ)^verifierPrecision p l := by
    simpa only [verifierPrecision,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_pow]
      using (Nat.cast_le (α := ℝ)).mpr h
  exact one_div_le_one_div_of_le (by positivity) h'

private theorem floor_bounds (r : ℕ) (a : ℚ) :
    (a : ℝ)-1/(2 : ℝ)^r ≤ (roundDyadicRat r a : ℝ) ∧ (roundDyadicRat r a : ℝ) ≤ (a : ℝ) := by
  rw [roundDyadicRat_eq]
  have h := abs_le.mp (roundDyadic_error r (a : ℝ))
  refine ⟨by linarith only [h.1],?_⟩
  unfold roundDyadic
  rw [Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [mul_comm] using Int.floor_le ((2 : ℝ)^r*(a : ℝ))

theorem normalizedPromises {p : ℕ[X]} {xs : XYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : Valid p xs H a b) :
    let l := (encXYZ xs).length
    let Q := normalizedHamiltonian p l H
    let A := normalizedLower p l a
    let B := normalizedUpper p l b
    Q.scalar = 0 ∧ (∀ e axis, |(Q.exchange e axis : ℝ)| ≤ 1) ∧
      (∀ i axis, |(Q.field i axis : ℝ)| ≤ 1) ∧
      1/(verifierGapBound p l : ℚ) ≤ B-A ∧
      (Emin (xyzHam H) ≤ (a : ℝ) → Emin (xyzHam Q) ≤ (A : ℝ)) ∧
      ((b : ℝ) ≤ Emin (xyzHam H) → (B : ℝ) ≤ Emin (xyzHam Q)) := by
  intro l Q A B
  let w := coefficientScale p l
  let R := H.scale (1/(w : ℚ))
  let r := verifierPrecision p l
  let τ : ℝ := 1/(8*(w : ℝ)^2)
  let ρ : ℝ := 1/(2 : ℝ)^r
  have hN : n≤l := valid_sites_le_bits h
  have hw : (0 : ℝ)<w := by exact_mod_cast (show 0<w from by simp [w,coefficientScale])
  have hω : (0 : ℝ)<(w : ℝ)^2 := by positivity
  have hτ : 0<τ := by dsimp [τ]; positivity
  have hρ : 0≤ρ := by dsimp [ρ]; positivity
  have hp : (0 : ℚ)<(p.eval n : ℕ) := by exact_mod_cast h.2.2.2.2.2.2.1
  have hLim : ((p.eval n : ℕ) : ℝ) ≤ (w : ℝ)/2 := by
    have h₀ : p.eval n ≤ p.eval l := polynomialNat_eval_mono p hN
    have h₁ : 2*p.eval n ≤ w := by unfold w coefficientScale; omega
    exact (le_div_iff₀ (by norm_num)).mpr (by exact_mod_cast (show p.eval n*2≤w by omega))
  have hMesh : ρ ≤ 1/(128*((l : ℝ)+1)*(w : ℝ)^2) := inverterMesh
  have hMeshτ : ρ ≤ τ/8 := by
    refine hMesh.trans ?_
    rw [show τ/8=1/(64*(w : ℝ)^2) by dsimp [τ]; ring]
    apply one_div_le_one_div_of_le (by positivity)
    have hz : (0 : ℝ) ≤ l := by positivity
    nlinarith only [mul_nonneg hz hω.le]
  have hSmall : ρ ≤ 1/2 := by
    apply hMesh.trans
    apply one_div_le_one_div_of_le (by norm_num)
    have hW : (1 : ℝ) ≤ w := by exact_mod_cast (show 1≤w by unfold w coefficientScale; omega)
    have hx : (1 : ℝ) ≤ (w : ℝ)^2 := one_le_pow₀ hW
    have hL : (1 : ℝ) ≤ (l : ℝ)+1 := by
      have hℓ : (0 : ℝ)≤l := by positivity
      linarith only [hℓ]
    nlinarith only [mul_le_mul hL hx (by positivity : 0≤(1 : ℝ)) (by positivity : 0≤(l : ℝ)+1)]
  have hc : H.scalar=0 := (List.cons.inj h.2.1).1.symm
  have hE₀ : Emin (xyzHam R) = Emin (xyzHam H)/(w : ℝ) := by
    have hS : H.scalarless=H := by cases H; simp_all [RationalXYZChain.scalarless]
    simpa only [R,xyzHam,partIRationalNormalize,hS,hc,Rat.cast_zero,sub_zero,Rat.cast_natCast] using
      partIRationalNormalize_energy H (w : ℚ) (by exact_mod_cast hw)
  have hE : |Emin (xyzHam Q)-Emin (xyzHam R)| ≤ τ/2 := by
    have hRaw := xyzChainRound_energy r R.interpret
    rw [← RationalXYZChain.interpret_roundDown, ← mul_one_div] at hRaw
    have hCount : xyzCoefficientCount n ≤ 6*(l+1) := by unfold xyzCoefficientCount; omega
    have hCount' : (xyzCoefficientCount n : ℝ) ≤ 6*((l : ℝ)+1) := by exact_mod_cast hCount
    refine hRaw.trans ((mul_le_mul hCount' hMesh hρ (by positivity)).trans ?_)
    calc
      6*((l : ℝ)+1)*(1/(128*((l : ℝ)+1)*(w : ℝ)^2)) = 6/(128*(w : ℝ)^2) := by
        field_simp [show (l : ℝ)+1≠0 by positivity]
      _ ≤ τ/2 := by
        rw [show τ/2 = 8/(128*(w : ℝ)^2) by dsimp [τ]; ring]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have hA := floor_bounds r (a/(w : ℚ)+1/(8*(w : ℚ)^2))
  have hB := floor_bounds r (b/(w : ℚ)-1/(8*(w : ℚ)^2))
  simp only [Rat.cast_add,Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow] at hA hB
  change (a : ℝ)/(w : ℝ)+τ-ρ ≤ (A : ℝ) ∧ (A : ℝ) ≤ (a : ℝ)/(w : ℝ)+τ at hA
  change (b : ℝ)/(w : ℝ)-τ-ρ ≤ (B : ℝ) ∧ (B : ℝ) ≤ (b : ℝ)/(w : ℝ)-τ at hB
  have hgap : 1/(w : ℝ)^2 ≤ ((b : ℝ)-(a : ℝ))/(w : ℝ) := by
    have h₀ : 1/(w : ℚ) ≤ 1/((p.eval n : ℕ) : ℚ) :=
      one_div_le_one_div_of_le hp (by
        apply (Rat.cast_le (K := ℝ)).mp
        push_cast
        linarith)
    have h₁ : (1 : ℝ)/(w : ℝ) ≤ (b : ℝ)-(a : ℝ) := by
      simpa only [Rat.cast_div,Rat.cast_natCast,Rat.cast_sub,Rat.cast_one] using
        (Rat.cast_le (K := ℝ)).mpr (h₀.trans h.2.2.2.2.2.2.2)
    rw [pow_two,← div_div]
    exact div_le_div_of_nonneg_right h₁ hw.le
  have hBound (q : ℚ) (hq : |q|≤((p.eval n : ℕ) : ℚ)) :
      |(roundDyadicRat r ((1/(w : ℚ))*q) : ℝ)| ≤ 1 := by
    have hq' : |(q : ℝ)| ≤ (w : ℝ)/2 :=
      ((by exact_mod_cast hq : |(q : ℝ)| ≤ ((p.eval n : ℕ) : ℝ))).trans hLim
    have hq'' : |(1/(w : ℝ))*(q : ℝ)| ≤ 1/2 := by
      rw [one_div_mul_eq_div,abs_div,abs_of_pos hw]
      exact (div_le_iff₀ hw).mpr (by linarith only [hq'])
    have hR := roundDyadic_error r ((1/(w : ℝ))*(q : ℝ))
    rw [show (roundDyadicRat r ((1/(w : ℚ))*q) : ℝ) =
        (roundDyadic r ((1/(w : ℝ))*(q : ℝ)) : ℝ) by simp only [roundDyadicRat_eq,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_natCast]]
    exact (abs_le.mpr ⟨by linarith only [(abs_le.mp hR).1,(abs_le.mp hq'').1,hSmall],
      by linarith only [(abs_le.mp hR).2,(abs_le.mp hq'').2,hSmall]⟩)
  refine ⟨?_,fun e axis => hBound _ (h.2.2.2.2.1 e axis),fun i axis => hBound _ (h.2.2.2.2.2.1 i axis),
    ?_,?_,?_⟩
  · simp [Q,normalizedHamiltonian,RationalXYZChain.roundDown,RationalXYZChain.scale,hc,roundDyadicRat]
  · apply (Rat.cast_le (K := ℝ)).mp
    change ((1/(((2*w^2 : ℕ) : ℚ)) : ℚ) : ℝ) ≤ ((B-A : ℚ) : ℝ)
    rw [Rat.cast_div,Rat.cast_one,Rat.cast_sub,Rat.cast_natCast,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    have hEq : 1/(w : ℝ)^2 = 8*τ := by dsimp [τ]; ring
    have hEq' : 1/(2*(w : ℝ)^2) = 4*τ := by dsimp [τ]; ring
    rw [hEq] at hgap
    rw [hEq']
    rw [sub_div] at hgap
    linarith only [hgap,hA.2,hB.1,hMeshτ,hτ]
  · intro hY
    have hy := div_le_div_of_nonneg_right hY hw.le
    rw [hE₀] at hE
    linarith only [hy,hA.1,(abs_le.mp hE).2,hMeshτ,hτ]
  · intro hN
    have hn' := div_le_div_of_nonneg_right hN hw.le
    rw [hE₀] at hE
    linarith only [hn',hB.2,(abs_le.mp hE).1,hτ]

end QMA1D.Part1
