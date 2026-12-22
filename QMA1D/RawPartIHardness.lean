import QMA1D.RawPartIXYZEmission

/-! The Part I reduction on the original arbitrary-wire circuit tape. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem gateCount_le_tape {w : ℕ} (g : List (CircuitPairInstruction w)) :
    g.length≤(circuitPairTape g).length := by
  induction g with
  | nil => simp [circuitPairTape,encodedRows]
  | cons a g ih =>
    simp only [circuitPairTape,encodedRows,List.flatMap_cons,List.length_append,List.length_map,
      List.length_cons] at ih ⊢
    omega

/-- Routing and reconstruction increase the original tape size by only a polynomial. -/
theorem rawPartIPhysicalLength_le_input (p : RawHNNHardnessInput) :
    rawHNNPhysicalLength p ≤ 14*(rawHNNHardnessTape p).length^3 := by
  let t := (rawHNNHardnessTape p).length
  have ht : t = p.ancillas+p.circuit.width+(circuitPairTape p.circuit.gates).length := by
    simp only [t,rawHNNHardnessTape,hnnPairScheduleEncoding,unaryRationalWord,List.length_append,List.length_map,
      List.length_replicate,Nat.add_assoc]
  have hw : p.circuit.width≤t := by omega
  have hg : p.circuit.gates.length≤t := (gateCount_le_tape _).trans (by omega)
  have ht₀ : 0<t := (lt_of_lt_of_le (by decide : 0<2) p.circuit.widthValid).trans_le hw
  have hRoute : (routeCircuitWithWork p.circuit.gates).1.length≤6*p.circuit.width*p.circuit.gates.length := by
    rw [(routeCircuitWithWork_spec p.circuit.gates).1]
    exact routeCircuit_length _
  have hRoute' : (routeCircuitWithWork p.circuit.gates).1.length≤6*t*t :=
    hRoute.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 6 hw) hg)
  have hOne : 1≤t^2 := one_le_pow₀ (by omega : 1≤t)
  change 2*p.circuit.width*((routeCircuitWithWork p.circuit.gates).1.length+1)≤14*t^3
  calc
    _ ≤ 2*t*(6*t*t+1) := by gcongr
    _ ≤ 2*t*(6*t*t+t^2) := by gcongr
    _ = _ := by ring

/-- The normalized Part I circuit-to-XYZ reduction has a polynomial-time
emitter, exact coefficient and threshold records, and the original circuit
promises with a gap inverse polynomial in the actual input tape length. -/
theorem rawPartIHardness :
    ∃ (params : PartIRationalParameters) (c : ℚ) (d : ℕ), 0<c ∧
      Nonempty (TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows binaryRationalWord)
        (rawPartIXYZOutputRecords params true)) ∧
      ∀ p : RawHNNHardnessInput,
        let H := rawPartIOutputXYZ params true p
        let a := ((rawPartIThreshold params false).value p).value
        let b := ((rawPartIThreshold params true).value p).value
        (rawPartIXYZOutputRecords params true p).map BinaryRational.value =
          rationalPartIXYZRecords H ++ [a,b] ∧
        H.scalar = 0 ∧
        (∀ e axis, |(H.exchange e axis : ℝ)|≤1) ∧
        (∀ i axis, |(H.field i axis : ℝ)|≤1) ∧
        (pairVerifierAccepts p.ancillas p.circuit.gates → Emin H.interpret.toMatrix≤(a : ℝ)) ∧
        (pairVerifierRejects p.ancillas p.circuit.gates → (b : ℝ)≤Emin H.interpret.toMatrix) ∧
        c/((rawHNNHardnessTape p).length : ℚ)^d ≤ b-a := by
  obtain ⟨params,hp,H⟩ := rawPartIPhysicalAssembly_promises
  obtain ⟨c,hc,d,G⟩ := rawPartIPhysicalAssembly_gapOn params hp (fun p => (H p).1)
  refine ⟨params,c/14^d,3*d,by positivity,⟨rawPartIXYZOutput_polytime params true⟩,?_⟩
  intro p Q a b
  let S := hnnPairSetupRecord p.circuit
  let F := rawPartIPhysicalAssembly params p
  let T := partIRationalThresholds F.1 F.2 S.lower.value S.upper.value
  have ha : a=T.1 := rawPartIThreshold_value params p false
  have hb : b=T.2 := rawPartIThreshold_value params p true
  obtain ⟨_,hs,he,hf,hy,hn,_,_⟩ := H p
  have hout := rawPartIXYZOutput_exact params true p
  change _ = rationalPartIXYZRecords Q ++ [T.1,T.2] at hout
  refine ⟨by rw [ha,hb]; exact hout,hs,he,hf,?_,?_,?_⟩
  · rw [ha]
    exact hy
  · rw [hb]
    exact hn
  · rw [ha,hb]
    have hL : 0<(rawHNNPhysicalLength p : ℚ) := by
      exact_mod_cast (lt_of_lt_of_le (by decide : 0<2) (rawHNNPartISetupInput p).lengthValid)
    have hSize : (rawHNNPhysicalLength p : ℚ)≤14*((rawHNNHardnessTape p).length : ℚ)^3 := by
      exact_mod_cast rawPartIPhysicalLength_le_input p
    have hh := div_le_div_of_nonneg_left hc.le (pow_pos hL _) (pow_le_pow_left₀ hL.le hSize d)
    refine (show _ ≤ c/(rawHNNPhysicalLength p : ℚ)^d from ?_).trans (G p)
    simpa only [div_div,mul_pow,← pow_mul] using hh

end QMA1D
