import QMA1D.RationalComposedCompiler
import QMA1D.RoutedVerifierReduction

/-! The finite verifier feeds the actual rational coefficient maps of both reductions. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev RationalHNNMap :=
  ∀ {n : ℕ}, 2≤n → ℚ → ℚ → (Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat) →
    RationalXYZChain (referenceChainLength (nPath n-1)) × (ℚ × ℚ)

def hnnComposeRationalMap {w : ℕ} (f : RationalHNNMap)
    (hw : 2≤w) (ancillas : ℕ) (g : FiniteAdjacentCircuit w) :
    RationalXYZChain (referenceChainLength (nPath (2*w*(g.length+1))-1)) × (ℚ × ℚ) :=
  let r := g.length+1
  let L := 2*w*r
  let N := (hnnCompiledClockTrace w r).length+1
  let T := hnnCompileRationalThresholds L N
  have hL : 2≤L := (by omega : 2≤2*w).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos g.length))
  let H (e : Fin (L-1)) := hnnCompileDyadicBond hw ancillas g
    (Fin.cast (show L-1=(L-2)+1 by omega) e)
  f hL T.1 T.2 H

def hnnCompileFixedExchange {w : ℕ} (p : PartIRationalParameters) (c₀ : ℚ) (C p₀ : ℕ)
    (hw : 2≤w) (ancillas : ℕ) (g : FiniteAdjacentCircuit w) :
    RationalXYZChain (referenceChainLength (nPath (2*w*(g.length+1))-1)) × (ℚ × ℚ) :=
  hnnComposeRationalMap (rationalComposeXYZ p c₀ C p₀) hw ancillas g

noncomputable section

private theorem hnnRationalGap_growth :
    ∃ U : ℝ, 0<U ∧ ∀ {w r : ℕ} (hw : 2≤w) (hr : 0<r),
      let L := 2*w*r
      let N := (hnnCompiledClockTrace w r).length+1
      let B := hnnCompileNormalizer L N
      1/(U*(L : ℝ)^20)≤1/(48*(N : ℝ)*(B : ℝ)) := by
  obtain ⟨C,hC,hNorm⟩ := hnnCompileNormalizer_poly
  refine ⟨672*(C : ℝ),by positivity,?_⟩
  intro w r hw hr L N B
  have hL : 1≤L := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) hr
  have hN := Nat.succ_le_succ (hnnCompiledClockTrace_length_le w r)
  have hR : hnnClockScanLimit L+1≤14*L^3 := by
    have h₀ := Nat.pow_le_pow_right hL (by decide : 0≤3)
    have h₁ := Nat.pow_le_pow_right hL (by decide : 1≤3)
    have h₂ := Nat.pow_le_pow_right hL (by decide : 2≤3)
    simp only [pow_zero,pow_one] at h₀ h₁
    unfold hnnClockScanLimit
    calc
      _ = 4*L^3+3*L^2+4*L+3 := by ring
      _ ≤ 4*L^3+3*L^3+4*L^3+3*L^3 := by gcongr; omega
      _ = _ := by ring
  have hNR : (N : ℝ)≤14*(L : ℝ)^3 := by exact_mod_cast (hN.trans hR)
  have hBR : (B : ℝ)≤(C : ℝ)*(L : ℝ)^17 := by
    simpa only [Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast] using (Rat.cast_le (K := ℝ)).mpr (hNorm L N hL hN)
  have hB₀ : 0<(B : ℝ) := by dsimp only [B,hnnCompileNormalizer]; push_cast; positivity
  have hN₀ : 0<(N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ 48*(14*(L : ℝ)^3)*((C : ℝ)*(L : ℝ)^17) := by gcongr
    _ = _ := by ring

def RationalHNNMap.preservesPromises (p : PartIRationalParameters) (cstar : ℚ) (f : RationalHNNMap) : Prop :=
  ∀ (inp : HNNInput) {a b : ℚ}, (a : ℝ)=inp.a → (b : ℝ)=inp.b →
    ∀ H : Fin (inp.n-1) → Matrix (Fin 64) (Fin 64) GaussianRat,
      (∀ e, (H e).map gaussianRatComplex=inp.bond e) →
      let R := f inp.hn a b H
      let Q := R.1.interpret
      let T := R.2
      let B := partIRationalNormalizer p inp.n (b-a)
      Q.scalar=0 ∧ (∀ e j, Q.exchange e j=fixedPhysicalExchange e.val j) ∧
      (∀ i, Real.sqrt (∑ a, (Q.field i a)^2)<2) ∧
      (Emin inp.totalHamiltonian ≤ inp.a → Emin Q.toMatrix≤(T.1 : ℝ)) ∧
      (inp.b ≤ Emin inp.totalHamiltonian → (T.2 : ℝ)≤Emin Q.toMatrix) ∧
      (cstar : ℝ)*inp.δ^3/(16*(B : ℝ)^3*(nPath inp.n : ℝ)^6)≤(T.2 : ℝ)-(T.1 : ℝ) ∧
      (∃ bits : ℕ, ∀ i j, ∃ z : ℤ, Q.field i j=(z : ℝ)/2^bits)

theorem hnnComposeRationalMap_promises (p : PartIRationalParameters) (hp : p.positiveScales)
    (cstar : ℚ) (hcstar : 0<cstar) (f : RationalHNNMap) (h : RationalHNNMap.preservesPromises p cstar f) :
    ∃ (c : ℝ) (d : ℕ), 0<c ∧ ∀ {w : ℕ} (hw : 2≤w) (ancillas : ℕ) (_ha : ancillas≤w) (g : FiniteAdjacentCircuit w),
        let L := 2*w*(g.length+1)
        let R := hnnComposeRationalMap f hw ancillas g
        let Q := R.1.interpret
        let T := R.2
        referenceChainLength (nPath L-1)=54977*L-54896 ∧ Q.scalar=0 ∧
        (∀ e a, Q.exchange e a=fixedPhysicalExchange e.val a) ∧
        (∀ i, Real.sqrt (∑ a, (Q.field i a)^2)<2) ∧
        (adjacentVerifierAccepts ancillas (hnnExactAdjacentCircuit g) → Emin Q.toMatrix≤(T.1 : ℝ)) ∧
        (adjacentVerifierRejects ancillas (hnnExactAdjacentCircuit g) → (T.2 : ℝ)≤Emin Q.toMatrix) ∧
        c/(L : ℝ)^d≤(T.2 : ℝ)-(T.1 : ℝ) ∧
        (∃ bits : ℕ, ∀ i j, ∃ z : ℤ, Q.field i j=(z : ℝ)/2^bits) := by
  obtain ⟨U,hU,hGap⟩ := hnnRationalGap_growth
  obtain ⟨hG,hS,hCp,hM,hCr,hB,hγ,hCN⟩ := hp
  obtain ⟨V,hV,k,hGrow⟩ := partIRationalNormalizer_growth p hG hS hCp hM hCr hB hγ hCN
  let d := 3*k+9
  let κ : ℝ := (cstar : ℝ)/(16*(V : ℝ)^3*(4229 : ℝ)^6)
  have hε : 0<(cstar : ℝ) := Rat.cast_pos.mpr hcstar
  have hVR : 0<(V : ℝ) := Rat.cast_pos.mpr hV
  have hκ : 0<κ := div_pos hε (by positivity)
  refine ⟨κ/U^d,21*d,by positivity,?_⟩
  intro w hw ancillas ha g L R Q T
  let N := (hnnCompiledClockTrace w (g.length+1)).length+1
  let t := hnnCompileRationalThresholds L N
  have hL : 2≤L := (by omega : 2≤2*w).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos g.length))
  let H (e : Fin (L-1)) := hnnCompileDyadicBond hw ancillas g
    (Fin.cast (show L-1=(L-2)+1 by omega) e)
  obtain ⟨K,hSize,haK,hbK,hBond,hYes,hNo,hδ⟩ := hnnCompileDyadicBond_promises hw ancillas ha g
  change K.n=L at hSize
  change K.a=(t.1 : ℝ) at haK
  change K.b=(t.2 : ℝ) at hbK
  have hArr (e : Fin (K.n-1)) : (H (Fin.cast (by rw [hSize]) e)).map gaussianRatComplex=K.bond e := by
    have hr := (hBond (Fin.cast (by omega) e)).symm
    simpa only [H,Fin.cast_cast,Fin.cast_eq_self] using hr
  let δ := t.2-t.1
  have hδK : (δ : ℝ)=K.δ := by
    change ((t.2-t.1 : ℚ) : ℝ)=K.b-K.a
    rw [Rat.cast_sub,← haK,← hbK]
  have hδP : 0<δ := Rat.cast_pos.mp (by rw [hδK]; exact K.hδ_pos)
  have hδ₁ : δ≤1 := (Rat.cast_le (K := ℝ)).mp (by rw [hδK,Rat.cast_one]; exact K.hδ_le)
  let B := partIRationalNormalizer p L δ
  have hB₁ : 1≤(B : ℝ) := by
    change 1≤(((2 : ℚ)^ceilDyadicExponent _ : ℚ) : ℝ)
    rw [Rat.cast_pow,Rat.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  have hB' : (B : ℝ)≤(V : ℝ)*((K.n : ℝ)/K.δ)^k := by
    have hh := (Rat.cast_le (K := ℝ)).mpr (hGrow ⟨L,hL,δ,hδP,hδ₁⟩)
    simpa only [B,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_natCast,hδK,hSize] using hh
  have hX : (K.n : ℝ)/K.δ≤U*(L : ℝ)^21 := by
    have hLe := (hGap hw (Nat.succ_pos g.length)).trans_eq hδ.symm
    have hPos : 0<(L : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hSize]
    calc
      _ ≤ (L : ℝ)/(1/(U*(L : ℝ)^20)) := div_le_div_of_nonneg_left hPos.le (by positivity) hLe
      _ = _ := by rw [div_div_eq_mul_div,div_one]; ring
  have hXp : 0<(K.n : ℝ)/K.δ := div_pos (Nat.cast_pos.mpr (by have := K.hn; omega)) K.hδ_pos
  have hCount : referenceChainLength (nPath L-1)=54977*L-54896 := by
    rw [← hSize,composedReduction_qubit_count]
  have transfer (n : ℕ) (hn : 2≤n) (he : K.n=n)
      (A : Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat)
      (hA : ∀ i : Fin (K.n-1), (A (Fin.cast (congrArg (·-1) he) i)).map gaussianRatComplex=K.bond i) :
      let S := f hn t.1 t.2 A
      let Y := S.1.interpret
      let P := S.2
      Y.scalar=0 ∧ (∀ e a, Y.exchange e a=fixedPhysicalExchange e.val a) ∧
      (∀ i, Real.sqrt (∑ a, (Y.field i a)^2)<2) ∧
      (Emin K.totalHamiltonian ≤ K.a → Emin Y.toMatrix≤(P.1 : ℝ)) ∧
      (K.b ≤ Emin K.totalHamiltonian → (P.2 : ℝ)≤Emin Y.toMatrix) ∧
      (cstar : ℝ)*K.δ^3/(16*(partIRationalNormalizer p n δ : ℝ)^3*(nPath K.n : ℝ)^6)≤
        (P.2 : ℝ)-(P.1 : ℝ) ∧
      (∃ bits : ℕ, ∀ i a, ∃ z : ℤ, Y.field i a=(z : ℝ)/2^bits) := by
    subst n
    exact h K haK.symm hbK.symm A (fun i => by simpa using hA i)
  have hs := transfer L hL hSize H hArr
  obtain ⟨hScalar,hEx,hF,hY,hN,hMargin,hMesh⟩ := hs
  have hGrowth := (composedPromiseGrowth K hB₁ hVR hε hB').trans hMargin
  refine ⟨hCount,hScalar,hEx,hF,fun a => hY (hYes a),fun b => hN (hNo b),?_,hMesh⟩
  refine le_trans ?_ hGrowth
  calc
    _ = κ/(U^d*(L : ℝ)^(21*d)) := div_div _ _ _
    _ = κ/(U*(L : ℝ)^21)^d := by simp only [mul_pow,pow_mul]
    _ ≤ _ := div_le_div_of_nonneg_left hκ.le (pow_pos hXp _)
      (pow_le_pow_left₀ hXp.le hX d)

theorem hnnCompileFixedExchange_promises :
    ∃ (p : PartIRationalParameters) (c₀ : ℚ) (C p₀ : ℕ) (c : ℝ) (d : ℕ),
      p.positiveScales ∧ 0<c₀ ∧ 0<c ∧
      ∀ {w : ℕ} (hw : 2≤w) (ancillas : ℕ) (_ha : ancillas≤w) (g : FiniteAdjacentCircuit w),
        let L := 2*w*(g.length+1)
        let R := hnnCompileFixedExchange p c₀ C p₀ hw ancillas g
        let Q := R.1.interpret
        let T := R.2
        referenceChainLength (nPath L-1)=54977*L-54896 ∧ Q.scalar=0 ∧
        (∀ e a, Q.exchange e a=fixedPhysicalExchange e.val a) ∧
        (∀ i, Real.sqrt (∑ a, (Q.field i a)^2)<2) ∧
        (adjacentVerifierAccepts ancillas (hnnExactAdjacentCircuit g) → Emin Q.toMatrix≤(T.1 : ℝ)) ∧
        (adjacentVerifierRejects ancillas (hnnExactAdjacentCircuit g) → (T.2 : ℝ)≤Emin Q.toMatrix) ∧
        c/(L : ℝ)^d≤(T.2 : ℝ)-(T.1 : ℝ) ∧
        (∃ bits : ℕ, ∀ i j, ∃ z : ℤ, Q.field i j=(z : ℝ)/2^bits) := by
  obtain ⟨p,c₀,C,p₀,hp,hc₀,h⟩ := rationalComposeXYZ_promises
  have hcstar : 0<partIIEnergyScale c₀ := by unfold partIIEnergyScale; positivity
  obtain ⟨c,d,hc,hs⟩ := hnnComposeRationalMap_promises p hp _ hcstar (rationalComposeXYZ p c₀ C p₀) h
  exact ⟨p,c₀,C,p₀,c,d,hp,hc₀,hc,hs⟩

theorem compilePairVerifier_promises :
    ∃ (p : PartIRationalParameters) (c₀ : ℚ) (C p₀ : ℕ) (c : ℝ) (d : ℕ),
      p.positiveScales ∧ 0<c₀ ∧ 0<c ∧
      ∀ {w : ℕ} (hw : 2≤w) (ancillas : ℕ) (_ha : ancillas≤w) (g : List (CircuitPairInstruction w)),
        let R := hnnCompileFixedExchange p c₀ C p₀ hw ancillas (routeCircuit g)
        let Q := R.1.interpret
        let T := R.2
        let L := 2*w*((routeCircuit g).length+1)
        let M := 2*w*(6*w*g.length+1)
        referenceChainLength (nPath L-1)=54977*L-54896 ∧ referenceChainLength (nPath L-1)≤54977*M ∧
        Q.scalar=0 ∧ (∀ e a, Q.exchange e a=fixedPhysicalExchange e.val a) ∧
        (∀ i, Real.sqrt (∑ a, (Q.field i a)^2)<2) ∧
        (pairVerifierAccepts ancillas g → Emin Q.toMatrix≤(T.1 : ℝ)) ∧
        (pairVerifierRejects ancillas g → (T.2 : ℝ)≤Emin Q.toMatrix) ∧
        c/(M : ℝ)^d≤(T.2 : ℝ)-(T.1 : ℝ) ∧
        (∃ bits : ℕ, ∀ i j, ∃ z : ℤ, Q.field i j=(z : ℝ)/2^bits) := by
  obtain ⟨p,c₀,C,p₀,c,d,hp,hc₀,hc,h⟩ := hnnCompileFixedExchange_promises
  refine ⟨p,c₀,C,p₀,c,d,hp,hc₀,hc,?_⟩
  intro w hw ancillas ha g R Q T L M
  obtain ⟨hSize,hS,hJ,hF,hY,hN,hGap,hMesh⟩ := h hw ancillas ha (routeCircuit g)
  have hr := pairVerifier_routing_promises ancillas g
  have hLM : L≤M := Nat.mul_le_mul_left _ (Nat.succ_le_succ (routeCircuit_length g))
  have hL : 0<L := by
    have hw' : 0<w := by omega
    dsimp only [L]
    positivity
  have hCount : referenceChainLength (nPath L-1)≤54977*M :=
    hSize.trans_le ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ hLM))
  have hMargin : c/(M : ℝ)^d≤c/(L : ℝ)^d :=
    div_le_div_of_nonneg_left hc.le (pow_pos (Nat.cast_pos.mpr hL) _)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hLM) _)
  exact ⟨hSize,hCount,hS,hJ,hF,fun a => hY (hr.1.mpr a),fun b => hN (hr.2.mpr b),hMargin.trans hGap,hMesh⟩

end
end QMA1D
