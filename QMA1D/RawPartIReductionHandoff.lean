import QMA1D.RawPartIBondTablesMachine
import QMA1D.BinaryPartISetup
import QMA1D.RationalPartIHandoff
import QMA1D.RoutedVerifierReduction

/-! Identify the physical Part I chain determined by the generated mediator tape. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem rawPartIMediatorTables_length (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    (rawPartIMediatorTables params p).length = rawHNNPhysicalLength p-1 := by
  have h := congrArg List.length (rawPartIMediatorTables_exact params p)
  simpa only [List.length_map, List.length_ofFn] using h

/-- Interpret the ordered mediator records as the array used by the physical chain. -/
noncomputable def rawPartIMediatorValues (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) (k : Fin medD) : ℚ :=
  (((rawPartIMediatorTables params p)[e.val]'((rawPartIMediatorTables_length params p).symm ▸ e.isLt)).val k).value

theorem rawPartIMediatorValues_exact (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    rawPartIMediatorValues params p =
      rationalPathMediatorSolution params.mediatorAxis (rawPartISetup params p).mediatorDrive.value
        (rationalPathSiteTables (rawPartIHNNMatrix p) (rawPartISetup params p).oddDrive.value (rawPartISetup params p).evenDrive.value
          params.siteGram params.siteStride params.siteExtra params.contactExtra (handoffSitePrecision params p)) := by
  funext e k
  let h := rawPartIMediatorTables_exact params p
  have hl : e.val < ((rawPartIMediatorTables params p).map (fun a j => (a.val j).value)).length := by
    simpa only [List.length_map, rawPartIMediatorTables_length] using e.isLt
  have hr := congrArg (fun (t : List (Fin medD → ℚ)) => t[e.val]?) h
  rw [List.getElem?_eq_getElem hl, List.getElem_map,
    List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using e.isLt), List.getElem_ofFn] at hr
  exact congrFun (Option.some.inj hr) k

/-- The Part I chain and normalizer obtained by interpreting the generated records. -/
noncomputable def rawPartIPhysicalAssembly (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    RationalXYZChain (nPath (rawHNNPhysicalLength p)) × ℚ :=
  let S := rawPartISetup params p
  let Δ := S.parentPenalty.value.num.toNat
  let T := rationalPathXYZ (show 1 ≤ rawHNNPhysicalLength p from
    (by decide : 1≤2).trans (rawHNNPartISetupInput p).lengthValid)
    Δ S.oddDrive.value S.evenDrive.value S.mediatorDrive.value params.mediatorAxis (rawPartIMediatorValues params p)
  (T.roundDown S.outputPrecision,S.normalizer.value)

/-- The generated physical data determine exactly the chain of the existing Part I energy proof. -/
theorem rawPartIPhysicalAssembly_exact (params : PartIRationalParameters) (hp : params.positiveScales)
    (p : RawHNNHardnessInput) (hPos : 0 < (rawHNNPartISetupInput p).gap.value)
    (hLe : (rawHNNPartISetupInput p).gap.value ≤ 1) :
    rawPartIPhysicalAssembly params p =
      partIRationalCompute params (rawHNNPartISetupInput p).lengthValid (rawHNNPartISetupInput p).gap.value
        (rawPartIHNNMatrix p) := by
  let q := rawHNNPartISetupInput p
  let x : PartIRationalSize := ⟨q.length,q.lengthValid,q.gap.value,hPos,hLe⟩
  obtain ⟨_,h⟩ := binaryPartISetup_spec params hp
  obtain ⟨⟨_,_,ht⟩,⟨_,_,hs⟩,⟨_,_,hτ⟩,⟨_,_,hΔ⟩,⟨_,_,hB⟩,hPrec,_,hOut,_,_⟩ := h x q.gap q.gapCanonical rfl
  change (rawPartISetup params p).oddDrive.value = _ at ht
  change (rawPartISetup params p).evenDrive.value = _ at hs
  change (rawPartISetup params p).mediatorDrive.value = _ at hτ
  change (rawPartISetup params p).parentPenalty.value = _ at hΔ
  change (rawPartISetup params p).normalizer.value = _ at hB
  change handoffSitePrecision params p = _ at hPrec
  change (rawPartISetup params p).outputPrecision = _ at hOut
  have hNat (n : ℕ) : ((n : ℚ).num).toNat = n := by simp
  rw [rawPartIPhysicalAssembly,rawPartIMediatorValues_exact,ht,hs,hτ,hΔ,hB,hPrec,hOut,hNat]
  unfold partIRationalCompute partIRationalNormalizer
  rfl

private def rawHNNDuration (p : RawHNNHardnessInput) : ℕ :=
  (hnnCompiledClockTrace p.circuit.width ((routeCircuitWithWork p.circuit.gates).1.length+1)).length+1

private theorem rawPartIHNNPromises (p : RawHNNHardnessInput) :
    let S := hnnPairSetupRecord p.circuit
    ∃ (K : HNNInput) (hlen : K.n = rawHNNPhysicalLength p),
      (S.lower.value : ℝ) = K.a ∧ (S.upper.value : ℝ) = K.b ∧
      (S.gap.value : ℝ) = K.δ ∧
      (∀ e : Fin (rawHNNPhysicalLength p-1), (rawPartIHNNMatrix p e).map gaussianRatComplex =
        K.bond (Fin.cast (congrArg (· - 1) hlen.symm) e)) ∧
      (pairVerifierAccepts p.ancillas p.circuit.gates → Emin K.totalHamiltonian ≤ K.a) ∧
      (pairVerifierRejects p.ancillas p.circuit.gates → K.b ≤ Emin K.totalHamiltonian) ∧
      K.δ = 1/(48*(rawHNNDuration p : ℝ)*(hnnCompileNormalizer (rawHNNPhysicalLength p) (rawHNNDuration p) : ℝ)) := by
  intro S
  let G := (routeCircuitWithWork p.circuit.gates).1
  obtain ⟨K,hLen,ha,hb,hBond,hYes,hNo,hGapFormula⟩ :=
    hnnCompileDyadicBond_promises p.circuit.widthValid p.ancillas p.ancillasValid G
  obtain ⟨hLower,hUpper,hGap⟩ := rawHNNInstance_thresholds_exact p
  have hRoute : G = routeCircuit p.circuit.gates := (routeCircuitWithWork_spec _).1
  have hAccept := (pairVerifier_routing_promises p.ancillas p.circuit.gates).1
  have hReject := (pairVerifier_routing_promises p.ancillas p.circuit.gates).2
  have ha' : (S.lower.value : ℝ) = K.a := (congrArg (fun x : ℚ => (x : ℝ)) hLower).trans ha.symm
  have hb' : (S.upper.value : ℝ) = K.b := (congrArg (fun x : ℚ => (x : ℝ)) hUpper).trans hb.symm
  refine ⟨K,hLen,ha',hb',?_,?_,?_,?_,hGapFormula⟩
  · have hδ : S.gap.value = S.upper.value - S.lower.value :=
      hGap.trans (congrArg₂ Sub.sub hUpper hLower).symm
    rw [hδ, Rat.cast_sub, hb', ha']
    rfl
  · intro e
    rw [rawPartIHNNMatrix_at]
    exact (hBond (rawPartIBondEquiv p e)).symm
  · intro he
    exact hYes (hRoute.symm ▸ hAccept.mpr he)
  · intro he
    exact hNo (hRoute.symm ▸ hReject.mpr he)

private theorem transportHandoff {K : HNNInput} {n : ℕ} (hn : 2≤n) (hLen : K.n = n)
    (params : PartIRationalParameters) (a b : ℚ) (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat)
    (hH : ∀ e, (H e).map gaussianRatComplex = K.bond (Fin.cast (congrArg (· - 1) hLen.symm) e))
    (h : ∀ A : Fin (K.n-1) → Matrix (Fin 64) (Fin 64) GaussianRat,
      (∀ e, (A e).map gaussianRatComplex=K.bond e) →
      let out := partIRationalCompute params K.hn (b-a) A
      let Q := partIRationalNormalize out.1 out.2
      let T := partIRationalThresholds out.1 out.2 a b
      1≤out.2 ∧ Q.scalar=0 ∧
      (∀ e j, |(Q.exchange e j : ℝ)|≤1) ∧ (∀ i j, |(Q.field i j : ℝ)|≤1) ∧
      (Emin K.totalHamiltonian ≤ K.a → Emin Q.interpret.toMatrix≤(T.1 : ℝ)) ∧
      (K.b ≤ Emin K.totalHamiltonian → (T.2 : ℝ)≤Emin Q.interpret.toMatrix) ∧
      T.2-T.1=(b-a)/(2*out.2)) :
    let out := partIRationalCompute params hn (b-a) H
    let Q := partIRationalNormalize out.1 out.2
    let T := partIRationalThresholds out.1 out.2 a b
    1≤out.2 ∧ Q.scalar=0 ∧
    (∀ e j, |(Q.exchange e j : ℝ)|≤1) ∧ (∀ i j, |(Q.field i j : ℝ)|≤1) ∧
    (Emin K.totalHamiltonian ≤ K.a → Emin Q.interpret.toMatrix≤(T.1 : ℝ)) ∧
    (K.b ≤ Emin K.totalHamiltonian → (T.2 : ℝ)≤Emin Q.interpret.toMatrix) ∧
    T.2-T.1=(b-a)/(2*out.2) := by
  subst n
  exact h H hH

/-- Fixed Part I parameters and the original circuit suffice for the normalized spectral handoff. -/
theorem rawPartIPhysicalAssembly_promises :
    ∃ params : PartIRationalParameters, params.positiveScales ∧ ∀ p : RawHNNHardnessInput,
      let S := hnnPairSetupRecord p.circuit
      let out := rawPartIPhysicalAssembly params p
      let Q := partIRationalNormalize out.1 out.2
      let T := partIRationalThresholds out.1 out.2 S.lower.value S.upper.value
      1≤out.2 ∧ Q.scalar=0 ∧
      (∀ e a, |(Q.exchange e a : ℝ)|≤1) ∧ (∀ q a, |(Q.field q a : ℝ)|≤1) ∧
      (pairVerifierAccepts p.ancillas p.circuit.gates → Emin Q.interpret.toMatrix ≤ (T.1 : ℝ)) ∧
      (pairVerifierRejects p.ancillas p.circuit.gates → (T.2 : ℝ) ≤ Emin Q.interpret.toMatrix) ∧
      T.2-T.1 = S.gap.value/(2*out.2) ∧ 0 < T.2-T.1 := by
  obtain ⟨params,hp,H⟩ := partIRationalHandoff_spec
  refine ⟨params,hp,?_⟩
  intro p S
  obtain ⟨K,hLen,ha,hb,hgap,hBond,hYes,hNo,_⟩ := rawPartIHNNPromises p
  have hPos : 0 < (rawHNNPartISetupInput p).gap.value := by
    apply (Rat.cast_pos (K := ℝ)).mp
    change 0 < (S.gap.value : ℝ)
    rw [show (S.gap.value : ℝ) = K.δ from hgap]
    exact K.hδ_pos
  have hLe : (rawHNNPartISetupInput p).gap.value ≤ 1 :=
    (Rat.cast_le (K := ℝ)).mp (by change (S.gap.value : ℝ) ≤ (1 : ℚ); rw [hgap,Rat.cast_one]; exact K.hδ_le)
  have hd : S.gap.value = S.upper.value - S.lower.value := by
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_sub,hgap,ha,hb,HNNInput.δ]
  have hδ : (rawHNNPartISetupInput p).gap.value = S.upper.value - S.lower.value := hd
  have hAsm : rawPartIPhysicalAssembly params p =
      partIRationalCompute params (rawHNNPartISetupInput p).lengthValid (S.upper.value - S.lower.value)
        (rawPartIHNNMatrix p) :=
    (rawPartIPhysicalAssembly_exact params hp p hPos hLe).trans
      (congrArg (fun δ => partIRationalCompute params (rawHNNPartISetupInput p).lengthValid δ (rawPartIHNNMatrix p)) hδ)
  rw [hAsm, hd]
  have hA := transportHandoff (rawHNNPartISetupInput p).lengthValid hLen params S.lower.value S.upper.value
    (rawPartIHNNMatrix p) hBond (H K ha hb)
  obtain ⟨hB,hScalar,hEx,hFields,hY,hN,hG⟩ := hA
  have hp' : 0 < S.upper.value - S.lower.value := hδ ▸ hPos
  refine ⟨hB,hScalar,hEx,hFields,fun x => hY (hYes x),fun x => hN (hNo x),hG,?_⟩
  exact lt_of_lt_of_eq (div_pos hp' (mul_pos (by decide : (0 : ℚ)<2) (zero_lt_one.trans_le hB))) hG.symm

private theorem rawHNNGap_lower :
    ∃ U : ℚ, 0<U ∧ ∀ p : RawHNNHardnessInput,
      1/(U*(rawHNNPhysicalLength p : ℚ)^20) ≤ (hnnPairSetupRecord p.circuit).gap.value := by
  obtain ⟨C,hC,hNorm⟩ := hnnCompileNormalizer_poly
  refine ⟨672*C,by positivity,?_⟩
  intro p
  let L := rawHNNPhysicalLength p
  let N := rawHNNDuration p
  obtain ⟨K,_,_,_,hGap,_,_,_,hK⟩ := rawPartIHNNPromises p
  have hδ : (hnnPairSetupRecord p.circuit).gap.value = 1/(48*(N : ℚ)*hnnCompileNormalizer L N) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hGap.trans hK
  have hL : 1≤L := (by decide : 1≤2).trans (rawHNNPartISetupInput p).lengthValid
  have hN : N≤hnnClockScanLimit L+1 :=
    Nat.succ_le_succ (hnnCompiledClockTrace_length_le p.circuit.width ((routeCircuitWithWork p.circuit.gates).1.length+1))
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
  have hNQ : (N : ℚ)≤14*(L : ℚ)^3 := by exact_mod_cast (hN.trans hR)
  have hNPos : 0<(N : ℚ) := by
    change 0<((_+1 : ℕ) : ℚ)
    positivity
  have hB : 0<hnnCompileNormalizer L N := by unfold hnnCompileNormalizer; positivity
  have hBQ := hNorm L N hL hN
  have hLeft := mul_le_mul_of_nonneg_left hNQ (by norm_num : (0 : ℚ)≤48)
  rw [hδ]
  apply one_div_le_one_div_of_le (by positivity)
  calc
    _ ≤ (48*(14*(L : ℚ)^3))*(C*(L : ℚ)^17) :=
      mul_le_mul hLeft hBQ hB.le (by positivity)
    _ = _ := by ring

/-- The gap bound applies to each fixed choice of admissible Part I parameters
whose assembled normalizer is at least one. -/
theorem rawPartIPhysicalAssembly_gapOn (params : PartIRationalParameters) (hp : params.positiveScales)
    (H : ∀ p : RawHNNHardnessInput, 1≤(rawPartIPhysicalAssembly params p).2) :
    ∃ c : ℚ, 0<c ∧ ∃ d : ℕ, ∀ p : RawHNNHardnessInput,
      let S := hnnPairSetupRecord p.circuit
      let out := rawPartIPhysicalAssembly params p
      let T := partIRationalThresholds out.1 out.2 S.lower.value S.upper.value
      c/(rawHNNPhysicalLength p : ℚ)^d ≤ T.2-T.1 := by
  have ⟨hG,ht,hS,hM,hR,hB,hγ,hP⟩ := hp
  obtain ⟨C,hC,k,hNorm⟩ := partIRationalNormalizer_growth params hG ht hS hM hR hB hγ hP
  obtain ⟨U,hU,hGap⟩ := rawHNNGap_lower
  refine ⟨1/(2*C*U^(k+1)),by positivity,21*k+20,?_⟩
  intro p S out T
  let L := rawHNNPhysicalLength p
  let δ := S.gap.value
  have hL : 0<(L : ℚ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) (rawHNNPartISetupInput p).lengthValid)
  have hδ : 0<δ := (by positivity : 0<1/(U*(L : ℚ)^20)).trans_le (hGap p)
  obtain ⟨K,_,_,_,hK,_,_,_,_⟩ := rawPartIHNNPromises p
  have hδ₁ : δ≤1 := (Rat.cast_le (K := ℝ)).mp (by
    change (S.gap.value : ℝ) ≤ (1 : ℚ)
    rw [show (S.gap.value : ℝ) = K.δ from hK,Rat.cast_one]
    exact K.hδ_le)
  let x : PartIRationalSize := ⟨L,(rawHNNPartISetupInput p).lengthValid,δ,hδ,hδ₁⟩
  have hAsm := rawPartIPhysicalAssembly_exact params hp p hδ hδ₁
  have hRun := congrArg Prod.snd hAsm
  have hToNorm := partIRationalCompute_normalizer (p := params)
    (rawHNNPartISetupInput p).lengthValid δ (rawPartIHNNMatrix p)
  have hN : out.2 ≤ C*((L : ℚ)/δ)^k :=
    (hRun.trans hToNorm).le.trans (hNorm x)
  have hc : (L : ℚ)/δ ≤ U*(L : ℚ)^21 := by
    have hRec : 1/δ ≤ U*(L : ℚ)^20 := by
      have hh := one_div_le_one_div_of_le (by positivity : 0<1/(U*(L : ℚ)^20)) (hGap p)
      simpa only [one_div, inv_inv] using hh
    calc
      _ = (L : ℚ)*(1/δ) := by ring
      _ ≤ (L : ℚ)*(U*(L : ℚ)^20) := mul_le_mul_of_nonneg_left hRec hL.le
      _ = _ := by ring
  have hBnd : out.2 ≤ C*(U*(L : ℚ)^21)^k := hN.trans (by gcongr)
  have hOut : 1≤out.2 := H p
  have hOutPos : 0<out.2 := zero_lt_one.trans_le hOut
  have hT : T.2-T.1=δ/(2*out.2) := by
    obtain ⟨ha,hb,hg⟩ := rawHNNInstance_thresholds_exact p
    have hg' : δ = S.upper.value-S.lower.value := hg.trans (congrArg₂ Sub.sub hb ha).symm
    exact (partIRationalThresholds_gap out.1 out.2 S.lower.value S.upper.value).trans
      (congrArg (fun x : ℚ => x/(2*out.2)) hg'.symm)
  change _ ≤ T.2-T.1
  rw [hT]
  calc
    _ = (1/(U*(L : ℚ)^20))/(2*C*(U*(L : ℚ)^21)^k) := by
      change 1/(2*C*U^(k+1))/(L : ℚ)^(21*k+20) = _
      rw [div_div, div_div, mul_pow, ← pow_mul, pow_add, pow_succ]
      ring
    _ ≤ (1/(U*(L : ℚ)^20))/(2*out.2) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hBnd (by norm_num : (0 : ℚ)≤2)
    _ ≤ δ/(2*out.2) := div_le_div_of_nonneg_right (hGap p) (by positivity)

/-- The gap of the normalized Part I assembly is inverse polynomial in the reconstructed chain length. -/
theorem rawPartIPhysicalAssembly_polynomialGap :
    ∃ params : PartIRationalParameters, ∃ c : ℚ, 0<c ∧ ∃ d : ℕ, ∀ p : RawHNNHardnessInput,
      let S := hnnPairSetupRecord p.circuit
      let out := rawPartIPhysicalAssembly params p
      let T := partIRationalThresholds out.1 out.2 S.lower.value S.upper.value
      c/(rawHNNPhysicalLength p : ℚ)^d ≤ T.2-T.1 := by
  obtain ⟨params,hp,H⟩ := rawPartIPhysicalAssembly_promises
  exact ⟨params,rawPartIPhysicalAssembly_gapOn params hp (fun p => (H p).1)⟩

end QMA1D
