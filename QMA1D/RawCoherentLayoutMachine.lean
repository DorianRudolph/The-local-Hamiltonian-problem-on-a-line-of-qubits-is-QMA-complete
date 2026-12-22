import QMA1D.UnaryTapeArithmetic
import QMA1D.RawVerifierUnaryCountsMachine
import QMA1D.CoherentTrialCompiler
import QMA1D.CoherentRepeatVerifier

/-! Derive the coherent register dimensions from the original verifier tape. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def verifierLayoutBlank : RawVerifierBoundsLetter ⊕ Option RawVerifierCoefficientLetter :=
  .inl (.inl ())

private theorem countRowDelimiters {X A : Type} (word : X → List A) (xs : List X) :
    (encodedRows word xs).filterMap (fun x => if x.isNone then some () else none)=xs.map (fun _ => ()) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [encodedRows,List.flatMap_cons,List.filterMap_append,List.filterMap_map,Function.comp_def,
      Option.isNone_some,Option.isNone_none,Bool.false_eq_true,ite_true,ite_false,List.filterMap_none,
      List.filterMap_cons,List.filterMap_nil,List.nil_append,List.map_cons] at ih ⊢
    rw [ih]
    rfl

private noncomputable def rawVerifierCoefficientCount_polytime :
    TM2ComputableInPolyTime (encodedRows signedWord) unaryRationalWord List.length := by
  let F := wordFilterMap_polytime (fun x : Option (Bool ⊕ Bool) => if x.isNone then some () else none) ()
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he := countRowDelimiters signedWord p
  have h := F.outputsFun (encodedRows signedWord p)
  rw [he,List.map_const'] at h
  exact h

def rawCoherentNumerators (p : RawVerifierInstance) : List ℤ :=
  (rawVerifierNumerators p).map BinaryInteger.value

/-- The arithmetic words interpreted as integers give the coefficient
list used by the coherent verifier on the rounded Hamiltonian. -/
theorem rawCoherentNumerators_exact (p : RawVerifierInstance) :
    let R := (binaryRationalVerifier p.chain p.bounds.lower p.bounds.upper).1
    rawCoherentNumerators p=(R.chain.value.onMesh R.grid).coefficientList := by
  let r := fun upper : Bool => if upper then p.bounds.upper.value else p.bounds.lower.value
  obtain ⟨d,hd⟩ := finiteRatEntryBits r
  let w := p.width+d
  have hS : p.chain.scalar.Canonical ∧ RatFitsBits w p.chain.scalar.value :=
    ⟨p.scalarFits.1,ratFitsBits_mono (Nat.le_add_right ..) p.scalarFits.2⟩
  have hH : p.chain.coefficientsFit w := by
    refine ⟨?_,?_⟩
    · intro i a
      exact ⟨(p.coefficientsFit.1 i a).1,ratFitsBits_mono (Nat.le_add_right ..) (p.coefficientsFit.1 i a).2⟩
    · intro i a
      exact ⟨(p.coefficientsFit.2 i a).1,ratFitsBits_mono (Nat.le_add_right ..) (p.coefficientsFit.2 i a).2⟩
  have ha : p.bounds.lower.Canonical ∧ RatFitsBits w p.bounds.lower.value :=
    ⟨p.bounds.lowerCanonical,ratFitsBits_mono (Nat.le_add_left ..) (hd false)⟩
  have hb : p.bounds.upper.Canonical ∧ RatFitsBits w p.bounds.upper.value :=
    ⟨p.bounds.upperCanonical,ratFitsBits_mono (Nat.le_add_left ..) (hd true)⟩
  obtain ⟨hp,hq,_,_,hz,_,_,_,_,_⟩ := binaryRationalVerifier_spec p.chain p.bounds.lower p.bounds.upper w hS hH ha hb
  dsimp only
  unfold rawCoherentNumerators
  rw [rawVerifierNumerators_exact,hq,hp]
  exact hz

theorem rawVerifierCoinCount_matches (p : RawVerifierInstance) :
    rawVerifierCoinCount p=dyadicVerifierSamplingBits (rawCoherentNumerators p) := by
  let zs := rawVerifierNumerators p
  have h (z : BinaryInteger) (hz : z ∈ zs) :
      z.magnitude.length≤(zs.map (fun v => v.magnitude.length)).sum := by
    exact List.single_le_sum (by intro i hi; exact Nat.zero_le _) _ (List.mem_map.mpr ⟨z,hz,rfl⟩)
  change (binarySamplerCount zs).1=_
  exact (binarySamplerCount_spec zs _ h).1

noncomputable def rawCoinCount_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape unaryRationalWord rawVerifierCoinCount := by
  let F := machineComposition_polytime rawVerifierNumerators_polytime binarySamplerCount_polytime none
  exact F

noncomputable def rawTermCount_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape unaryRationalWord (fun p => (rawVerifierNumerators p).length) :=
  machineComposition_polytime rawVerifierNumerators_polytime rawVerifierCoefficientCount_polytime none

def rawCoherentCopyWidth (p : RawVerifierInstance) : ℕ :=
  trialWidth (rawCoherentNumerators p) p.bounds.sites

def rawCoherentReadoutAddress (p : RawVerifierInstance) : ℕ :=
  trialSelectorWidth (rawCoherentNumerators p)+p.bounds.sites

noncomputable def rawCoherentSelectorWidthOnTape :
    TM2ComputableInPolyTime rawVerifierInputTape unaryRationalWord
      (fun p => trialSelectorWidth (rawCoherentNumerators p)) := by
  let L := unaryThen rawTermCount_polytime (.add .input (.constant 1))
  let R := unaryThen rawCoinCount_polytime (.add (.constant 4) (.mul (.constant 6) (.add .input (.constant 1))))
  let B := unaryMulOn verifierLayoutBlank L R
  let k := unaryThen rawCoinCount_polytime (.add .input (.constant 1))
  let F := unaryThen (unaryAddOn verifierLayoutBlank k B) (.add .input (.constant 1))
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he := (trialSelector_size (rawCoherentNumerators p)).1
  unfold trialSelectorWidth
  rw [he,← rawVerifierCoinCount_matches p]
  simpa only [UnaryArithmetic.eval,rawCoherentNumerators,List.length_map] using F.outputsFun p

/-- Compute the trial width on the tape from the number of coefficient rows,
the generated coin count, and the original site count. -/
noncomputable def rawCoherentCopyWidth_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape unaryRationalWord rawCoherentCopyWidth :=
  unaryAddOn verifierLayoutBlank rawCoherentSelectorWidthOnTape
    (unaryThen verifierSiteCount_polytime (.add .input (.constant 1)))

noncomputable def rawCoherentReadout_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape unaryRationalWord rawCoherentReadoutAddress :=
  unaryAddOn verifierLayoutBlank rawCoherentSelectorWidthOnTape verifierSiteCount_polytime

def verifierLayoutRounds {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) : ℕ :=
  (binaryRationalVerifier p.input.chain p.input.bounds.lower p.input.bounds.upper).1.sampler.rounds

noncomputable def verifierLayoutRounds_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) unaryRationalWord
      verifierLayoutRounds := by
  let F := wordFilterMap_polytime (Sum.elim (some : Unit → Option Unit) (fun _ : Unit => none)) ()
  let G : TM2ComputableInPolyTime (rawVerifierUnaryCountTape (gapBound := gapBound)) unaryRationalWord
      verifierLayoutRounds := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have h := F.outputsFun (rawVerifierUnaryCountTape p)
    change TM2OutputsInTime F.tm _ (some ((taggedLeft (rawVerifierUnaryCountTape p)).map _)) _ at h
    change TM2OutputsInTime F.tm _ (some ((taggedLeft
      ((unaryRationalWord (verifierLayoutRounds p)).map Sum.inl++(unaryRationalWord _).map Sum.inr)).map _)) _ at h
    rw [taggedLeft_concat] at h
    exact h
  let H := machineComposition_polytime (rawVerifierUnaryCounts_polytime gapBound) G (.inl ())
  exact H

attribute [local irreducible] verifierLayoutRounds

/-- Feed the computed replica count and trial width into the offset generator.
The resulting records contain one address offset for every trial copy. -/
noncomputable def rawCoherentCopyOffsets_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound))
      (encodedRows id) (fun p => unaryOffsetRows (rawCoherentCopyWidth p.input) (verifierLayoutRounds p)) := by
  let W : TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) unaryRationalWord
      (fun p => rawCoherentCopyWidth p.input) :=
    {toTM2ComputableAux:=rawCoherentCopyWidth_polytime.toTM2ComputableAux,
      time:=rawCoherentCopyWidth_polytime.time,
      outputsFun:=fun p => rawCoherentCopyWidth_polytime.outputsFun p.input}
  let G := unaryAddressInputOn verifierLayoutBlank W (verifierLayoutRounds_polytime gapBound)
  exact machineComposition_polytime G unaryOffsetRows_polytime none

private theorem repeatedRegisterAddress_value (w m : ℕ) (i : Fin m) (q : Fin w) :
    (repeatedRegisterAddress w m i q).val=i.val*w+q.val := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases (by
      change q.val=0*w+q.val
      rw [Nat.zero_mul,Nat.zero_add]) (fun j => ?_) i
    change w+(repeatedRegisterAddress w m j q).val=(j.val+1)*w+q.val
    rw [ih,Nat.succ_mul]
    omega

private def readoutAddresses (p : ℕ × List (List Unit)) : List (List Unit) :=
  p.2.map (fun xs => xs++unaryRationalWord p.1)

private theorem eraseAddressTags (rows : List (List (Unit ⊕ Unit))) :
    (encodedRows id rows).map (Option.map (Sum.elim id id))=
      encodedRows id (rows.map (List.map (Sum.elim id id))) := by
  simp only [encodedRows,List.map_flatMap,List.map_append,List.map_map,Function.comp_def,Option.map_some,
    List.map_cons,List.map_nil,Option.map_none,List.flatMap_map,id]

private noncomputable def readoutAddressFrame_polytime :
    TM2ComputableInPolyTime (fun p : ℕ × List (List Unit) => rowFrameTaggedEncoding (unaryRationalWord p.1,p.2))
      (encodedRows id) readoutAddresses := by
  let F := machineRowFrameTagged_polytime (A := Unit) ()
  let G := machineMapOutputLetters_polytime F (Option.map (Sum.elim (id : Unit → Unit) id)) none none
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have h := G.outputsFun (unaryRationalWord p.1,p.2)
  rw [eraseAddressTags] at h
  have he : (p.2.map (framedRow (unaryRationalWord p.1))).map (List.map (Sum.elim id id))=readoutAddresses p := by
    simp only [readoutAddresses,framedRow,List.map_map,Function.comp_def,List.map_append,Sum.elim_inl,Sum.elim_inr,
      List.map_id_fun',id]
  rw [he] at h
  exact h

def rawCoherentReadoutAddresses {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) : List ℕ :=
  (List.range (verifierLayoutRounds p)).map
    (fun j => j*rawCoherentCopyWidth p.input+rawCoherentReadoutAddress p.input)

theorem rawCoherentReadoutAddresses_exact {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) :
    rawCoherentReadoutAddresses p=repeatedReadoutSlots (verifierLayoutRounds p)
      (trialOutput (rawCoherentNumerators p.input) p.input.bounds.sites) := by
  apply List.ext_getElem
  · simp only [rawCoherentReadoutAddresses,repeatedReadoutSlots,List.length_map,List.length_range,List.length_ofFn]
  · intro j hj hk
    simp only [rawCoherentReadoutAddresses,repeatedReadoutSlots,List.getElem_map,List.getElem_range,
      List.getElem_ofFn,repeatedRegisterAddress_value]
    rfl

attribute [local irreducible] rawCoherentReadoutAddress rawCoherentCopyWidth

private noncomputable def counterAddressesOn {X A : Type} [Fintype A] {enc : X → List A}
    {width rounds address : X → ℕ} (blank : A)
    (Q : TM2ComputableInPolyTime enc unaryRationalWord address)
    (R : TM2ComputableInPolyTime enc (encodedRows id) (fun p => unaryOffsetRows (width p) (rounds p))) :
    TM2ComputableInPolyTime enc (encodedRows unaryRationalWord)
      (fun p => (List.range (rounds p)).map (fun j => j*width p+address p)) := by
  let F := machineEncodedFanout_polytime Q R blank () none
  let V : TM2ComputableInPolyTime enc
      (fun p : ℕ × List (List Unit) => rowFrameTaggedEncoding (unaryRationalWord p.1,p.2))
      (fun p => (address p,unaryOffsetRows (width p) (rounds p))) :=
    {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=F.outputsFun}
  let C := machineComposition_polytime V readoutAddressFrame_polytime (.inl ())
  refine {toTM2ComputableAux:=C.toTM2ComputableAux,time:=C.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,readoutAddresses,unaryOffsetRows,List.map_map,encodedRows,List.flatMap_map,id,
    unaryRationalWord,List.replicate_add] using C.outputsFun p

/-- Generate the unary input addresses consumed by the acceptance counter.
Every replica uses its computed offset and the original trial's readout wire. -/
noncomputable def rawCoherentReadoutAddresses_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) (encodedRows unaryRationalWord)
      rawCoherentReadoutAddresses := by
  let Q : TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) unaryRationalWord
      (fun p => rawCoherentReadoutAddress p.input) :=
    {toTM2ComputableAux:=rawCoherentReadout_polytime.toTM2ComputableAux,
      time:=rawCoherentReadout_polytime.time,outputsFun:=fun p => rawCoherentReadout_polytime.outputsFun p.input}
  let F := counterAddressesOn verifierLayoutBlank Q (rawCoherentCopyOffsets_polytime gapBound)
  exact F

def rawCoherentReplicaWidth {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) : ℕ :=
  repeatedRegisterWidth (rawCoherentCopyWidth p.input) (verifierLayoutRounds p)

/-- The counter's first fresh wire follows the generated replica registers. -/
noncomputable def rawCoherentReplicaWidth_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) unaryRationalWord rawCoherentReplicaWidth := by
  let W : TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) unaryRationalWord
      (fun p => rawCoherentCopyWidth p.input) :=
    {toTM2ComputableAux:=rawCoherentCopyWidth_polytime.toTM2ComputableAux,
      time:=rawCoherentCopyWidth_polytime.time,outputsFun:=fun p => rawCoherentCopyWidth_polytime.outputsFun p.input}
  let F := unaryMulOn verifierLayoutBlank (verifierLayoutRounds_polytime gapBound) W
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [rawCoherentReplicaWidth,repeatedRegisterWidth_eq] using F.outputsFun p

def rawCoherentCounterInputTape {gapBound : UnaryArithmetic} (p : RawVerifierPromiseInput gapBound) :
    List ((Unit ⊕ (Unit ⊕ Unit)) ⊕ Option Unit) :=
  ((unaryRationalWord (rawCoherentReplicaWidth p)).map (Sum.inl : Unit → Unit ⊕ (Unit ⊕ Unit))++
    (rawVerifierUnaryCountTape p).map Sum.inr).map Sum.inl++
    (encodedRows unaryRationalWord (rawCoherentReadoutAddresses p)).map Sum.inr

/-- Connect the generated repetition count, clipped cutoff and readout
addresses in one tape for acceptance-counter compilation. -/
noncomputable def rawCoherentCounterInput_polytime (gapBound : UnaryArithmetic) :
    TM2ComputableInPolyTime (rawVerifierPromiseTape (gapBound := gapBound)) rawCoherentCounterInputTape id := by
  let F := machineEncodedFanout_polytime (rawCoherentReplicaWidth_polytime gapBound)
    (rawVerifierUnaryCounts_polytime gapBound) verifierLayoutBlank () (.inl ())
  let G := machineEncodedFanout_polytime F (rawCoherentReadoutAddresses_polytime gapBound)
    verifierLayoutBlank (.inl ()) none
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  exact G.outputsFun p

end QMA1D
