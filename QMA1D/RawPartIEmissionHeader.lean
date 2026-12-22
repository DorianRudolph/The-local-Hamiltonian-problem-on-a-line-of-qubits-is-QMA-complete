import QMA1D.RawPartISiteBasisMachine

/-! The numerical operands for the final Part I assembly and rounding. -/

namespace QMA1D

open Turing RationalTapeArithmetic IndexedRationalTable Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev PartIEmissionIndex := Fin 5 ⊕ (Fin 3 ⊕ Unit)
abbrev PartIEmissionHeader := IndexedRationalTable PartIEmissionIndex

private abbrev HNNHeaderLetter := RawHNNSetupLetter

private def hnnCoefficients (p : HNNPairScheduleInput) : Fin 6 → BinaryRational :=
  let s := hnnPairSetupRecord p
  ![s.propagation,s.legality,s.scale,s.lower,s.upper,s.gap]

private theorem hnnCoefficients_canonical (p : HNNPairScheduleInput) (i : Fin 6) :
    (hnnCoefficients p i).Canonical := by
  let q := pairClockNumbers p
  obtain ⟨a,b,c,_,x,y,z,_⟩ := binaryHNNSetup_spec q.length q.history
  fin_cases i
  · exact a.1
  · exact b.1
  · exact c.1
  · exact x.1
  · exact y.1
  · exact z.1

private noncomputable def hnnHeader_polytime :
    TM2ComputableInPolyTime hnnPairScheduleEncoding
      (fun p => encodedRows binaryRationalWord (List.ofFn (hnnCoefficients p))) id := by
  let F : TM2ComputableInPolyTime hnnPairScheduleEncoding (fun p => rawHNNSetupWord (hnnPairSetupRecord p)) id := by
    let A := hnnPairSetup_polytime
    exact {toTM2ComputableAux := A.toTM2ComputableAux, time := A.time, outputsFun := A.outputsFun}
  let G := wordFilterMap_polytime (fun a : HNNHeaderLetter => a.elim some (fun _ => none)) none
  let H : TM2ComputableInPolyTime (fun p : HNNPairScheduleInput => rawHNNSetupWord (hnnPairSetupRecord p))
      (fun p => encodedRows binaryRationalWord (List.ofFn (hnnCoefficients p))) id := by
    refine {toTM2ComputableAux := G.toTM2ComputableAux,time := G.time,outputsFun := ?_}
    intro p
    have h : List.ofFn (hnnCoefficients p) = hnnSetupRationalValues (hnnPairSetupRecord p) := by
      simp only [List.ofFn_succ, List.ofFn_zero, hnnCoefficients, hnnSetupRationalValues,
        Matrix.cons_val_zero, Matrix.cons_val_succ]
    simpa only [rawHNNSetupWord,List.filterMap_append,List.filterMap_map,Function.comp_def,Sum.elim_inl,
      Sum.elim_inr,List.filterMap_some,List.filterMap_none,List.append_nil,id,h]
      using G.outputsFun (rawHNNSetupWord (hnnPairSetupRecord p))
  let J := machineComposition_polytime F H (.inl none)
  exact J

private def thresholdIndex (i : Fin 3) : Fin 6 := ⟨3+i.val,by have := i.isLt; omega⟩

private noncomputable def rawHNNThresholdOperand (i : Fin 3) : RationalTapeArithmetic rawHNNHardnessTape :=
  let F := machineComposition_polytime rawHNNInputCircuit_polytime hnnHeader_polytime (.inl ())
  through F (record hnnCoefficients hnnCoefficients_canonical (thresholdIndex i)) none

private theorem hnnThreshold_select (s : BinaryHNNSetup) (i : Fin 3) :
    (![s.propagation,s.legality,s.scale,s.lower,s.upper,s.gap] : Fin 6 → BinaryRational) (thresholdIndex i) =
      ![s.lower,s.upper,s.gap] i := by
  fin_cases i <;> rfl

attribute [local irreducible] hnnPairSetupRecord

private theorem rawHNNThresholdOperand_exact (p : RawHNNHardnessInput) (i : Fin 3) :
    (rawHNNThresholdOperand i).value p =
      ![(hnnPairSetupRecord p.circuit).lower,(hnnPairSetupRecord p.circuit).upper,(hnnPairSetupRecord p.circuit).gap] i := by
  exact hnnThreshold_select (hnnPairSetupRecord p.circuit) i

private abbrev HandoffLetter := RawPartISetupLetter ⊕ (RawHNNSetupLetter ⊕ Option (Option RationalWordLetter))

private def outputPrecisionCell : HandoffLetter → Option Unit
  | .inl (.inr (.inr u)) => some u
  | _ => none

private noncomputable def outputPrecision_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime (rawHNNPartIHandoffTape params) unaryRationalWord
      (fun p => (rawPartISetup params p).outputPrecision) :=
  (UnaryTapeRoutine.ofFilter (encoding := rawHNNPartIHandoffTape params)
    (fun p => (rawPartISetup params p).outputPrecision) outputPrecisionCell (fun p => by
    simp only [rawHNNPartIHandoffTape,rawPartISetupWord,rawPartISetup,List.map_append,List.map_map,List.filterMap_append,
      List.filterMap_map,Function.comp_def,outputPrecisionCell,List.filterMap_some,List.filterMap_none,List.nil_append,
      List.append_nil])).machine

private noncomputable def precisionPower (params : PartIRationalParameters) : RationalTapeArithmetic rawHNNHardnessTape where
  value := fun p => binaryTwoPower (rawPartISetup params p).outputPrecision
  canonical := fun p => binaryTwoPower_canonical (rawPartISetup params p).outputPrecision
  machine := by
    let F := machineComposition_polytime (rawHNNPartIHandoff_polytime params) (outputPrecision_polytime params) (.inl (.inl none))
    exact machineComposition_polytime F binaryTwoPower_polytime ()

private noncomputable def headerOutput (params : PartIRationalParameters) (j : PartIEmissionIndex) :
    RationalTapeArithmetic rawHNNHardnessTape :=
  match j with
  | .inl i => through rawHNNPartISetupInput_polytime (partIHeaderRoutine params i) (.inl ())
  | .inr (.inl i) => rawHNNThresholdOperand i
  | .inr (.inr _) => precisionPower params

noncomputable def rawPartIEmissionHeader (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    PartIEmissionHeader :=
  result (headerOutput params) p

noncomputable def rawPartIEmissionHeader_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape tableWord (rawPartIEmissionHeader params) :=
  write (.inl ()) (headerOutput params)

theorem rawPartIEmissionHeader_setup (params : PartIRationalParameters) (p : RawHNNHardnessInput) (i : Fin 5) :
    (rawPartIEmissionHeader params p).entry (.inl i) = partIHeaderOperands (rawPartISetup params p) i := by
  simp only [rawPartIEmissionHeader,result_entry,headerOutput,through_value,partIHeaderRoutine_exact,rawPartISetup]

theorem rawPartIEmissionHeader_threshold (params : PartIRationalParameters) (p : RawHNNHardnessInput) (i : Fin 3) :
    (rawPartIEmissionHeader params p).entry (.inr (.inl i)) =
      ![(hnnPairSetupRecord p.circuit).lower,(hnnPairSetupRecord p.circuit).upper,(hnnPairSetupRecord p.circuit).gap] i := by
  simp only [rawPartIEmissionHeader,result_entry,headerOutput,rawHNNThresholdOperand_exact]

theorem rawPartIEmissionHeader_power (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    (rawPartIEmissionHeader params p).entry (.inr (.inr ())) = binaryTwoPower (rawPartISetup params p).outputPrecision := by
  simp only [rawPartIEmissionHeader,result_entry,headerOutput,precisionPower]

namespace RationalTapeArithmetic

/-- Rounding uses the power of two emitted from the unary precision on tape. -/
noncomputable def roundWithPower {X A : Type} [Fintype A] {enc : X → List A}
    (blank : A) (power coeff : RationalTapeArithmetic enc) : RationalTapeArithmetic enc :=
  ((power.mul blank coeff).floor).div blank power

theorem roundWithPower_value {X A : Type} [Fintype A] {enc : X → List A}
    (blank : A) (power coeff : RationalTapeArithmetic enc) (x : X) (bits : ℕ)
    (h : (power.value x).value = (2 : ℚ)^bits) :
    ((roundWithPower blank power coeff).value x).value = roundDyadicRat bits (coeff.value x).value := by
  rw [roundWithPower,div_rat,floor_value,
    BinaryRational.floorRational_exact _ ((power.mul blank coeff).canonical x).2.2.1,
    mul_rat,h,roundDyadicRat]

end RationalTapeArithmetic

end QMA1D
