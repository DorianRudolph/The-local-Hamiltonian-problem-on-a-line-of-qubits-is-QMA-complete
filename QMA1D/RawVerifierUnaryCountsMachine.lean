import QMA1D.RawSamplerParameterMachine
import QMA1D.BinaryUnaryExpansionMachine
import QMA1D.BinaryRationalVerifierPromises

/-! Bound the gate generator's unary records by the inverse-polynomial promise
gap. The bound is evaluated from the input size on the tape. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private structure NaturalCountPair where
  rounds : BinaryRational
  cutoff : BinaryRational
  roundsCanonical : rounds.Canonical
  cutoffCanonical : cutoff.Canonical
  roundsNatural : rounds.value=(binaryReadNatural rounds : ℚ)
  cutoffNatural : cutoff.value=(binaryReadNatural cutoff : ℚ)

private def countPairTape (p : NaturalCountPair) : List RationalOperandLetter :=
  rationalOperandWords p.rounds p.cutoff

private noncomputable def countPairRounds : RationalTapeArithmetic countPairTape :=
  RationalTapeArithmetic.ofFilter NaturalCountPair.rounds NaturalCountPair.roundsCanonical (Sum.elim some (fun _ => none))
    (fun p => taggedLeft_concat (binaryRationalWord p.rounds) (binaryRationalWord p.cutoff))

private noncomputable def countPairCutoff : RationalTapeArithmetic countPairTape :=
  RationalTapeArithmetic.ofFilter NaturalCountPair.cutoff NaturalCountPair.cutoffCanonical (Sum.elim (fun _ => none) some)
    (fun p => taggedRight_concat (binaryRationalWord p.rounds) (binaryRationalWord p.cutoff))

private noncomputable def clippedCutoffRoutine : RationalTapeArithmetic countPairTape :=
  let difference := countPairRounds.sub (.inl (.inr false)) countPairCutoff
  let pastLast := countPairRounds.add (.inl (.inr false)) (RationalTapeArithmetic.constant 1)
  RationalTapeArithmetic.selectNegative (.inl (.inr false)) difference pastLast countPairCutoff

private def clippedCutoff (p : NaturalCountPair) : BinaryRational :=
  if (p.rounds.add p.cutoff.negate).1.isNegative then
    (p.rounds.add (binaryEncodeRational 1)).1 else p.cutoff

private theorem clippedCutoffRoutine_computes (p : NaturalCountPair) :
    clippedCutoffRoutine.value p=clippedCutoff p := rfl

private theorem clippedCutoff_value (p : NaturalCountPair) :
    (clippedCutoff p).value=
      (min (binaryReadNatural p.cutoff) (binaryReadNatural p.rounds+1) : ℕ) := by
  let d := (p.rounds.add p.cutoff.negate).1
  let s := (p.rounds.add (binaryEncodeRational 1)).1
  have hd : d.Canonical :=
    BinaryRational.add_canonical p.roundsCanonical (BinaryRational.negate_canonical p.cutoffCanonical)
  have he : d.value=p.rounds.value-p.cutoff.value := by
    change (p.rounds.add p.cutoff.negate).1.value=_
    rw [p.rounds.add_exact p.cutoff.negate p.roundsCanonical.2.2.1 p.cutoffCanonical.2.2.1,
      p.cutoff.negate_exact,sub_eq_add_neg]
  have hs : s.value=(binaryReadNatural p.rounds+1 : ℕ) := by
    change (p.rounds.add (binaryEncodeRational 1)).1.value=_
    rw [p.rounds.add_exact (binaryEncodeRational 1) p.roundsCanonical.2.2.1 (binaryEncodeRational_canonical 1).2.2.1,
      p.roundsNatural,binaryEncodeRational_exact,Nat.cast_succ]
  change (if d.isNegative then s else p.cutoff).value=_
  by_cases hn : d.isNegative=true
  · have hl := (d.isNegative_exact hd.2.2.1).mp hn
    rw [he,p.roundsNatural,p.cutoffNatural,sub_neg] at hl
    have hc : binaryReadNatural p.rounds < binaryReadNatural p.cutoff := by exact_mod_cast hl
    rw [ite_eq_left hn,hs,min_eq_right (by omega)]
  · have hL : 0≤d.value := le_of_not_gt fun h => hn ((d.isNegative_exact hd.2.2.1).mpr h)
    rw [he,p.roundsNatural,p.cutoffNatural,sub_nonneg] at hL
    have hc : binaryReadNatural p.cutoff≤binaryReadNatural p.rounds := by exact_mod_cast hL
    rw [ite_eq_right hn,p.cutoffNatural,min_eq_left (by omega)]

private theorem clippedCutoff_exact (p : NaturalCountPair) :
    binaryReadNatural (clippedCutoff p)=min (binaryReadNatural p.cutoff) (binaryReadNatural p.rounds+1) := by
  have hc := clippedCutoffRoutine.canonical p
  rw [clippedCutoffRoutine_computes] at hc
  exact binaryReadNatural_exact _ _ hc (clippedCutoff_value p)

theorem compileAcceptanceCount_clip (bits : List ℕ) (threshold w : ℕ) :
    compileAcceptanceCount bits (min threshold (bits.length+1)) w=compileAcceptanceCount bits threshold w := by
  by_cases h : threshold≤bits.length+1
  · rw [min_eq_left h]
  · have he : min threshold (bits.length+1)=bits.length+1 := min_eq_right (by omega)
    rw [he]
    simp only [compileAcceptanceCount,show threshold≠0 by omega,show bits.length+1≠0 by omega,
      show bits.length < threshold by omega,show bits.length < bits.length+1 by omega,ite_true,ite_false]

/-- The gap polynomial is a fixed choice for the promise problem. Its value
and the resulting count bound are computed from the site count. -/
structure RawVerifierPromiseInput (gapBound : UnaryArithmetic) where
  input : RawVerifierInstance
  scalarZero : input.chain.value.interpret.scalar=0
  exchangeFixed : ∀ i a, input.chain.value.interpret.exchange i a=fixedPhysicalExchange i.val a
  fieldsBounded : ∀ i, Real.sqrt (∑ a, (input.chain.value.interpret.field i a)^2)<2
  ordered : input.bounds.lower.value < input.bounds.upper.value
  gap : 1/((gapBound.eval input.bounds.sites+1 : ℕ) : ℝ) ≤
    (input.bounds.upper.value : ℝ)-(input.bounds.lower.value : ℝ)

def rawVerifierPromiseTape {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) :=
  rawVerifierInputTape p.input

private def unaryRepeatBoundExpression (gapBound : UnaryArithmetic) : UnaryArithmetic :=
  let n := UnaryArithmetic.input
  let D := gapBound.add (.constant 1)
  let a := (.constant 24 : UnaryArithmetic).mul n |>.add (.constant 5)
  let b := (.constant 2 : UnaryArithmetic).mul D
  (((.constant 12 : UnaryArithmetic).mul (a.mul a)).mul (b.mul b)).add (.constant 3)

private def rawVerifierRepeatBound {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) : ℕ :=
  (unaryRepeatBoundExpression gapBound).eval p.input.bounds.sites

private theorem rawVerifierRepeatBound_explicit {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) :
    rawVerifierRepeatBound p=12*(24*p.input.bounds.sites+5)^2*(2*(gapBound.eval p.input.bounds.sites+1))^2+3 := by
  simp only [rawVerifierRepeatBound,unaryRepeatBoundExpression,UnaryArithmetic.eval,pow_two]

private theorem rawVerifierRounds_lt_bound {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) :
    binaryReadNatural (rawVerifierRoundCutoff p.input).1 < rawVerifierRepeatBound p := by
  let I := p.input
  obtain ⟨d,hd⟩ := finiteRatEntryBits (fun b : Bool => if b then I.bounds.upper.value else I.bounds.lower.value)
  let W := I.width+d
  have ha : RatFitsBits W I.bounds.lower.value := ratFitsBits_mono (Nat.le_add_left ..) (hd false)
  have hb : RatFitsBits W I.bounds.upper.value := ratFitsBits_mono (Nat.le_add_left ..) (hd true)
  have hS : I.chain.scalar.Canonical ∧ RatFitsBits W I.chain.scalar.value :=
    ⟨I.scalarFits.1,ratFitsBits_mono (Nat.le_add_right ..) I.scalarFits.2⟩
  have hC : I.chain.coefficientsFit W := by
    refine ⟨fun i a => ?_,fun i a => ?_⟩
    · exact ⟨(I.coefficientsFit.1 i a).1,ratFitsBits_mono (Nat.le_add_right ..) (I.coefficientsFit.1 i a).2⟩
    · exact ⟨(I.coefficientsFit.2 i a).1,ratFitsBits_mono (Nat.le_add_right ..) (I.coefficientsFit.2 i a).2⟩
  obtain ⟨_,_,h⟩ := binaryRationalVerifier_promises
  obtain ⟨_,_,_,_,hm,_,_,_⟩ := h I.chain I.bounds.lower I.bounds.upper W
    (gapBound.eval I.bounds.sites+1) hS hC
    ⟨I.bounds.lowerCanonical,ha⟩ ⟨I.bounds.upperCanonical,hb⟩
    p.scalarZero p.exchangeFixed p.fieldsBounded p.ordered (Nat.succ_pos _) p.gap
  rw [(rawVerifierRoundCutoff_counts p.input).1,rawVerifierRepeatBound_explicit]
  exact hm.trans_lt (Nat.lt_succ_self _)

attribute [local irreducible] rawVerifierRoundCutoff binaryRationalVerifier

private def originalCounts (p : RawVerifierInstance) : NaturalCountPair :=
  let v := rawVerifierRoundCutoff p
  let c := rawVerifierRoundCutoff_canonical p
  let h := rawVerifierRoundCutoff_values p
  ⟨v.1,v.2,c.1,c.2,h.1,h.2⟩

private def verifierClippedCounts (p : RawVerifierInstance) : BinaryRational × BinaryRational :=
  ((rawVerifierRoundCutoff p).1,clippedCutoff (originalCounts p))

private noncomputable def verifierClippedCounts_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape
      (fun p : BinaryRational × BinaryRational => rationalOperandWords p.1 p.2) verifierClippedCounts := by
  let F := machineEncodedFanout_polytime countPairRounds.machine clippedCutoffRoutine.machine (.inl (.inr false))
    (.inr false) (.inr false)
  let G : TM2ComputableInPolyTime countPairTape
      (fun p : BinaryRational × BinaryRational => rationalOperandWords p.1 p.2)
      (fun p => (p.rounds,clippedCutoff p)) := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have hc : countPairRounds.value p=p.rounds := rfl
    simpa only [hc,clippedCutoffRoutine_computes,rationalOperandWords] using F.outputsFun p
  let V := rawVerifierRoundCutoff_polytime
  let H : TM2ComputableInPolyTime rawVerifierInputTape countPairTape originalCounts := by
    refine {toTM2ComputableAux:=V.toTM2ComputableAux,time:=V.time,outputsFun:=?_}
    intro p
    exact V.outputsFun p
  let J := machineComposition_polytime H G (.inl (.inr false))
  refine {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,outputsFun:=?_}
  intro p
  exact J.outputsFun p

private def verifierSiteCell : RawVerifierBoundsLetter ⊕ Option RawVerifierCoefficientLetter → Option Unit
  | .inl (.inl _) => some ()
  | _ => none

noncomputable def verifierSiteCount_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape unaryRationalWord (fun p => p.bounds.sites) := by
  let F := wordFilterMap_polytime verifierSiteCell ()
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : (rawVerifierInputTape p).filterMap verifierSiteCell=unaryRationalWord p.bounds.sites := by
    simp only [rawVerifierInputTape,rawVerifierBoundsTape,List.map_append,List.map_map,List.filterMap_append,
      List.filterMap_map,Function.comp_def,verifierSiteCell,List.filterMap_none,List.append_nil,
      List.filterMap_eq_map',List.map_const',unaryRationalWord,List.length_replicate]
  simpa only [he] using F.outputsFun (rawVerifierInputTape p)

private noncomputable def verifierBound_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) unaryRationalWord rawVerifierRepeatBound := by
  let A := machineComposition_polytime verifierSiteCount_polytime
    (unaryArithmetic_polytime (unaryRepeatBoundExpression gapBound)) ()
  refine {toTM2ComputableAux:=A.toTM2ComputableAux,time:=A.time,outputsFun:=?_}
  intro p
  exact A.outputsFun p.input

private abbrev ClippedCountsLetter := Unit ⊕ RationalOperandLetter

private def clippedCountsTape {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) :
    List ClippedCountsLetter :=
  (unaryRationalWord (rawVerifierRepeatBound p)).map Sum.inl++
    (rationalOperandWords (verifierClippedCounts p.input).1 (verifierClippedCounts p.input).2).map Sum.inr

private noncomputable def clippedCountsTape_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) clippedCountsTape id := by
  let A := verifierBound_polytime gapBound
  let Q := verifierClippedCounts_polytime
  let B : TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound))
      (fun c : BinaryRational × BinaryRational => rationalOperandWords c.1 c.2)
      (fun p => verifierClippedCounts p.input) :=
    {toTM2ComputableAux:=Q.toTM2ComputableAux,time:=Q.time,outputsFun:=fun p => Q.outputsFun p.input}
  let C := machineEncodedFanout_polytime A B (.inl (.inl ())) () (.inl (.inr false))
  refine {toTM2ComputableAux:=C.toTM2ComputableAux,time:=C.time,outputsFun:=?_}
  intro p
  exact C.outputsFun p

private theorem verifierClippedCounts_rounds (p : RawVerifierInstance) :
    (verifierClippedCounts p).1=(rawVerifierRoundCutoff p).1 := rfl

private theorem verifierClippedCounts_cutoff (p : RawVerifierInstance) :
    (verifierClippedCounts p).2=clippedCutoff (originalCounts p) := rfl

attribute [local irreducible] verifierClippedCounts

private theorem countForExpansionBound {gapBound : UnaryArithmetic} (cutoff : Bool) (p : RawVerifierPromiseInput gapBound) :
    binaryValueLE (if cutoff then (verifierClippedCounts p.input).2 else (verifierClippedCounts p.input).1).numerator.magnitude
      ≤ rawVerifierRepeatBound p := by
  have hm := rawVerifierRounds_lt_bound p
  cases cutoff
  · simp only [Bool.false_eq_true,ite_false,verifierClippedCounts_rounds]
    exact hm.le
  · simp only [ite_true,verifierClippedCounts_cutoff]
    change binaryReadNatural (clippedCutoff (originalCounts p.input))≤_
    rw [clippedCutoff_exact]
    change min (binaryReadNatural (rawVerifierRoundCutoff p.input).2) (binaryReadNatural (rawVerifierRoundCutoff p.input).1+1)≤_
    exact (min_le_right _ _).trans (Nat.succ_le_of_lt hm)

private def countForExpansion {gapBound : UnaryArithmetic} (cutoff : Bool) (p : RawVerifierPromiseInput gapBound) :
    BoundedBinaryUnaryInput :=
  ⟨(if cutoff then (verifierClippedCounts p.input).2 else (verifierClippedCounts p.input).1).numerator.magnitude,
    rawVerifierRepeatBound p,countForExpansionBound cutoff p⟩

private def countExpansionCell (cutoff : Bool) : ClippedCountsLetter → Option (Unit ⊕ Bool)
  | .inl u => some (.inl u)
  | .inr (.inl (.inl (.inl b))) => if cutoff then none else some (.inr b)
  | .inr (.inr (.inl (.inl b))) => if cutoff then some (.inr b) else none
  | _ => none

private theorem countExpansionCell_exact {gapBound : UnaryArithmetic} (cutoff : Bool) (p : RawVerifierPromiseInput gapBound) :
    (clippedCountsTape p).filterMap (countExpansionCell cutoff)=boundedBinaryUnaryTape (countForExpansion cutoff p) := by
  cases cutoff <;>
    simp only [clippedCountsTape,unaryRationalWord,rationalOperandWords,binaryRationalWord,countForExpansion,
      boundedBinaryUnaryTape,List.map_append,List.map_replicate,List.map_cons,List.map_map,List.filterMap_append,
      List.filterMap_replicate,List.filterMap_cons,List.filterMap_map,Function.comp_def,countExpansionCell,ite_true,
      ite_false,Bool.false_eq_true,List.filterMap_none,List.filterMap_eq_map',List.nil_append,List.append_nil]

private noncomputable def unaryClippedCount_polytime (gapBound : UnaryArithmetic) (cutoff : Bool) :
    TM2ComputableInPolyTime (clippedCountsTape (gapBound := gapBound)) unaryRationalWord
      (fun p => binaryValueLE (countForExpansion cutoff p).digits) := by
  let F := wordFilterMap_polytime (countExpansionCell cutoff) (.inl ())
  let G : TM2ComputableInPolyTime (clippedCountsTape (gapBound := gapBound)) boundedBinaryUnaryTape
      (countForExpansion cutoff) := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [countExpansionCell_exact] using F.outputsFun (clippedCountsTape p)
  let H := machineComposition_polytime G boundedBinaryUnary_polytime (.inl ())
  exact H

def rawVerifierUnaryCountTape {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) : List (Unit ⊕ Unit) :=
  let R := (binaryRationalVerifier p.input.chain p.input.bounds.lower p.input.bounds.upper).1.sampler
  (unaryRationalWord R.rounds).map Sum.inl++(unaryRationalWord (min R.threshold (R.rounds+1))).map Sum.inr

/-- Produce the repetition count and clipped threshold in unary directly
from the original verifier input. The polynomial bound on unary expansion
is a computed tape word. -/
noncomputable def rawVerifierUnaryCounts_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) rawVerifierUnaryCountTape id := by
  let A := clippedCountsTape_polytime gapBound
  let B := machineEncodedFanout_polytime (unaryClippedCount_polytime gapBound false)
    (unaryClippedCount_polytime gapBound true) (.inl ()) () ()
  let F := machineComposition_polytime A B (.inl ())
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have hm : binaryValueLE (countForExpansion false p).digits=
      (binaryRationalVerifier p.input.chain p.input.bounds.lower p.input.bounds.upper).1.sampler.rounds :=
    by
      simp only [countForExpansion,Bool.false_eq_true,ite_false,verifierClippedCounts_rounds]
      change binaryReadNatural (rawVerifierRoundCutoff p.input).1=_
      exact (rawVerifierRoundCutoff_counts p.input).1
  have ht : binaryValueLE (countForExpansion true p).digits=
      min ((binaryRationalVerifier p.input.chain p.input.bounds.lower p.input.bounds.upper).1.sampler.threshold)
        ((binaryRationalVerifier p.input.chain p.input.bounds.lower p.input.bounds.upper).1.sampler.rounds+1) := by
    simp only [countForExpansion,ite_true,verifierClippedCounts_cutoff]
    change binaryReadNatural (clippedCutoff (originalCounts p.input))=_
    rw [clippedCutoff_exact]
    exact congrArg₂ min (rawVerifierRoundCutoff_counts p.input).2
      (congrArg (·+1) (rawVerifierRoundCutoff_counts p.input).1)
  simpa only [Function.comp_def,id,hm,ht,rawVerifierUnaryCountTape] using F.outputsFun p

end QMA1D
