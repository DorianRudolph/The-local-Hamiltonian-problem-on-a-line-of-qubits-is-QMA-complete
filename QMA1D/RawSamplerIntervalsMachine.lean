import QMA1D.RawCoherentLayoutMachine
import QMA1D.TuringMachinePrefixes
import QMA1D.TuringMachineAdjacentRecords

/-! Generate cumulative sampler interval boundaries from raw coefficient
words. The last boundary is the computed size of the uniform sample space. -/

namespace QMA1D

open Turing

private def sumMagnitudePrefix (xs : List BinaryInteger) : BinaryRational :=
  (binaryRationalFold .sum ((xs.map binaryMagnitudeRational).reverse)).1

private def magnitudeFoldInput (xs : List BinaryInteger) : RationalFoldMachineInput :=
  ⟨xs.map binaryMagnitudeRational,by
    intro x h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact binaryMagnitudeRational_canonical z⟩

private noncomputable def sumMagnitudePrefix_polytime :
    TM2ComputableInPolyTime (encodedRows signedWord) binaryRationalWord sumMagnitudePrefix := by
  let F := machineMapRows_polytime binaryMagnitudeRational_polytime (.inr false)
  let A : TM2ComputableInPolyTime (encodedRows signedWord)
      (fun p : RationalFoldMachineInput => encodedRows binaryRationalWord p.operands) magnitudeFoldInput :=
    {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=F.outputsFun}
  let G := machineComposition_polytime A (binaryRationalFoldRows_polytime .sum) none
  exact G

private theorem sumMagnitudePrefix_value (xs : List BinaryInteger) :
    (sumMagnitudePrefix xs).value=(((xs.map BinaryInteger.value).map Int.natAbs).sum : ℚ) := by
  have he := (binaryRationalFold_exact .sum (((xs.map binaryMagnitudeRational).reverse)) (by
    intro x h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
    exact binaryMagnitudeRational_canonical z)).2
  change (sumMagnitudePrefix xs).value=_
    at he
  rw [he]
  change ((xs.map binaryMagnitudeRational).reverse.map BinaryRational.value).foldr (·+·) 0=_
  rw [← List.sum_eq_foldr,List.map_reverse,List.sum_reverse]
  clear he
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,binaryMagnitudeRational_exact,ih]

private def samplerPrefixSums (xs : List BinaryInteger) : List BinaryRational :=
  (recordPrefixes xs).map sumMagnitudePrefix

private noncomputable def samplerPrefixSums_polytime :
    TM2ComputableInPolyTime (encodedRows signedWord) (encodedRows binaryRationalWord) samplerPrefixSums := by
  let F := machineRecordPrefixes_polytime (A := Bool ⊕ Bool)
  let A : TM2ComputableInPolyTime (encodedRows signedWord) (encodedRows (encodedRows signedWord)) recordPrefixes := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro xs
    simpa only [recordPrefixes,← List.map_take,List.map_map,Function.comp_def,List.length_map,encodedRows,List.flatMap_map,id]
      using F.outputsFun (xs.map signedWord)
  exact machineComposition_polytime A (machineMapRows_polytime sumMagnitudePrefix_polytime none) none

def rawSamplerBoundaries (p : RawVerifierInstance) : List BinaryRational :=
  samplerPrefixSums (rawVerifierNumerators p)++[binaryTwoPower (rawVerifierCoinCount p)]

private noncomputable def rawSamplerLastBoundary_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape (encodedRows binaryRationalWord)
      (fun p => [binaryTwoPower (rawVerifierCoinCount p)]) := by
  let A := machineComposition_polytime rawCoinCount_polytime binaryTwoPower_polytime ()
  let B := machineMapOutputLetters_polytime A some (.inr false) none
  let F := wordAppendOne_polytime (none : Option RationalWordLetter)
  let C : TM2ComputableInPolyTime (fun q => (binaryRationalWord q).map some) (encodedRows binaryRationalWord)
      (fun q => [q]) := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro q
    simpa only [encodedRows,List.flatMap_cons,List.flatMap_nil,List.append_nil] using F.outputsFun ((binaryRationalWord q).map some)
  let G := machineComposition_polytime B C none
  exact G

/-- Starting with the original verifier input, produce all cumulative
interval boundaries, including the fallback interval's upper boundary. -/
noncomputable def rawSamplerBoundaries_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape (encodedRows binaryRationalWord) rawSamplerBoundaries := by
  let A := machineComposition_polytime rawVerifierNumerators_polytime samplerPrefixSums_polytime none
  let F := machineCollect_polytime A rawSamplerLastBoundary_polytime (.inl (.inl ())) none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [rawSamplerBoundaries,Function.comp_def,encodedRows,List.flatMap_append] using F.outputsFun p

theorem rawSamplerBoundaries_exact (p : RawVerifierInstance) :
    let weights := (rawCoherentNumerators p).map Int.natAbs
    let D := 2^dyadicVerifierSamplingBits (rawCoherentNumerators p)
    (rawSamplerBoundaries p).map BinaryRational.value=
      (recordPrefixes (completeSamplerWeights weights D)).map (fun xs => (xs.sum : ℚ)) := by
  intro weights D
  let zs := rawVerifierNumerators p
  have hb : (binaryTwoPower (rawVerifierCoinCount p)).value=(D : ℚ) := by
    rw [binaryTwoPower_exact,rawVerifierCoinCount_matches]
    simp only [D,Nat.cast_pow,Nat.cast_ofNat]
  have hw : weights.sum≤D := dyadicVerifierSamplingBits_spec (rawCoherentNumerators p)
  unfold rawSamplerBoundaries
  rw [List.map_append,List.map_singleton,hb]
  have hl : weights.length=zs.length := by simp only [weights,rawCoherentNumerators,List.length_map,zs]
  have hk : (completeSamplerWeights weights D).length=zs.length+1 := by
    simp only [completeSamplerWeights,List.length_append,List.length_singleton,hl]
  simp only [samplerPrefixSums,recordPrefixes,List.map_map,Function.comp_def,hk]
  conv_rhs => rw [List.range_succ,List.map_append,List.map_singleton,
    List.take_of_length_le (Nat.le_of_eq hk),completeSamplerWeights_sum weights D hw]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hI : i≤weights.length := by
    rw [hl]
    exact Nat.lt_succ_iff.mp (List.mem_range.mp hi)
  have he : (completeSamplerWeights weights D).take i=weights.take i :=
    List.take_append_of_le_length hI
  rw [sumMagnitudePrefix_value,he]
  simp only [weights,rawCoherentNumerators,zs,List.map_take]

private theorem samplerBoundary_canonical (p : RawVerifierInstance) (q : BinaryRational)
    (hq : q ∈ rawSamplerBoundaries p) : q.Canonical := by
  simp only [rawSamplerBoundaries,List.mem_append,List.mem_singleton,samplerPrefixSums,List.mem_map] at hq
  rcases hq with ⟨xs,_,rfl⟩|rfl
  · apply (binaryRationalFold_exact .sum _ ?_).1
    intro x h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp h)
    exact binaryMagnitudeRational_canonical z
  · exact binaryTwoPower_canonical _

private theorem samplerBoundary_readNatural (p : RawVerifierInstance) (q : BinaryRational)
    (hq : q ∈ rawSamplerBoundaries p) :
    ∃ n : ℕ, n≤2^(rawVerifierCoinCount p) ∧ q.value=(n : ℚ) := by
  let ws := (rawCoherentNumerators p).map Int.natAbs
  let D := 2^dyadicVerifierSamplingBits (rawCoherentNumerators p)
  have he : q.value ∈ (recordPrefixes (completeSamplerWeights ws D)).map (fun xs => (xs.sum : ℚ)) := by
    rw [← rawSamplerBoundaries_exact]
    exact List.mem_map_of_mem hq
  obtain ⟨xs,hxs,hx⟩ := List.mem_map.mp he
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hxs
  have hs : (completeSamplerWeights ws D).sum=D :=
    completeSamplerWeights_sum _ _ (dyadicVerifierSamplingBits_spec _)
  have h := congrArg List.sum (List.take_append_drop k (completeSamplerWeights ws D))
  rw [List.sum_append,hs] at h
  refine ⟨((completeSamplerWeights ws D).take k).sum,?_,hx.symm⟩
  rw [rawVerifierCoinCount_matches]
  exact Nat.le.intro h

private abbrev BoundaryBitInput := ℕ × BinaryRational
private abbrev BoundaryBitLetter := RationalWordLetter ⊕ Unit

private def boundaryBitTape (p : BoundaryBitInput) : List BoundaryBitLetter :=
  framedRow (unaryRationalWord p.1) (binaryRationalWord p.2)

private def bitPadCell : BoundaryBitLetter → Option (Bool ⊕ Bool)
  | .inl (.inl (.inl b)) => some (.inl b)
  | .inr _ => some (.inr false)
  | _ => none

private theorem bitPadCell_exact (p : BoundaryBitInput) :
    (boundaryBitTape p).filterMap bitPadCell=p.2.numerator.magnitude.map Sum.inl++
      (List.replicate p.1 false).map Sum.inr := by
  simp only [boundaryBitTape,framedRow,binaryRationalWord,List.map_append,List.map_map,List.map_cons,List.map_nil,
    List.filterMap_append,List.filterMap_map,List.filterMap_cons,Function.comp_def,bitPadCell,List.filterMap_none,
    List.filterMap_eq_map',List.filterMap_replicate,List.append_nil,unaryRationalWord,List.map_replicate,Option.toList]

private def boundaryBitWord (p : BoundaryBitInput) : List Bool :=
  (zipWithDefaults false false p.2.numerator.magnitude (List.replicate p.1 false)).map Prod.fst

private noncomputable def boundaryBitWord_polytime :
    TM2ComputableInPolyTime boundaryBitTape id boundaryBitWord := by
  let F := wordFilterMap_polytime bitPadCell (.inl false)
  let A := machineComposition_polytime F (taggedPadZip_polytime false false) (.inl false)
  let J := machineMapOutputLetters_polytime A Prod.fst (false,false) false
  refine {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,outputsFun:=?_}
  intro p
  have h := J.outputsFun (boundaryBitTape p)
  change TM2OutputsInTime J.tm _ (some (((taggedPadZip false false
    ((boundaryBitTape p).filterMap bitPadCell)).map Prod.fst).map _)) _ at h
  rw [bitPadCell_exact,taggedPadZip,taggedLeft_concat,taggedRight_concat] at h
  exact h

private theorem padFalse_exact (xs : List Bool) (n : ℕ) (h : xs.length≤n) :
    (zipWithDefaults false false xs (List.replicate n false)).map Prod.fst=
      xs++List.replicate (n-xs.length) false := by
  induction xs generalizing n with
  | nil => simp [zipWithDefaults,List.map_replicate]
  | cons x xs ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      have h' : xs.length≤n := Nat.le_of_succ_le_succ h
      simpa only [zipWithDefaults,List.replicate_succ,List.map_cons,List.length_cons,Nat.succ_sub_succ_eq_sub,
        List.cons_append] using congrArg (x::·) (ih n h')

private theorem padFalse_value (xs : List Bool) (n : ℕ) :
    binaryValueLE (xs++List.replicate n false)=binaryValueLE xs := by
  induction xs with
  | nil =>
    induction n with
    | zero => rfl
    | succ k ih => simp only [List.replicate_succ,binaryValueLE,Bool.toNat_false,List.nil_append,zero_add,mul_eq_zero,
        OfNat.ofNat_ne_zero,false_or] at ih ⊢
                   exact ih
  | cons x xs ih => simp only [List.cons_append,binaryValueLE,ih]

private theorem boundaryBitWord_exact (p : BoundaryBitInput) (hc : p.2.Canonical)
    (hv : binaryReadNatural p.2<2^p.1) :
    boundaryBitWord p=binaryWordLE p.1 (binaryReadNatural p.2) := by
  have hl := binaryCanonicalWord_fits hv
  change (binaryCanonicalWord p.2.numerator.magnitude).length≤p.1 at hl
  rw [hc.1] at hl
  unfold boundaryBitWord
  rw [padFalse_exact _ _ hl]
  apply binaryValueLE_injective_width
  · rw [binaryWordLE_length,List.length_append,List.length_replicate,Nat.add_sub_of_le hl]
  · rw [padFalse_value,binaryWordLE_value hv]
    rfl

private def boundaryBitFrame (p : RawVerifierInstance) : List Unit × List (List RationalWordLetter) :=
  (unaryRationalWord (rawVerifierCoinCount p+1),(rawSamplerBoundaries p).map binaryRationalWord)

private noncomputable def boundaryBitFrame_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape rowFrameTaggedEncoding boundaryBitFrame := by
  let A := machineComposition_polytime rawCoinCount_polytime
    (unaryArithmetic_polytime (.add .input (.constant 1))) ()
  let F := machineEncodedFanout_polytime A rawSamplerBoundaries_polytime (.inl (.inl ())) () none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun p
  have he : rowFrameTaggedEncoding (boundaryBitFrame p) =
      (unaryArithmeticWord (rawVerifierCoinCount p+1)).map Sum.inl++
        (encodedRows binaryRationalWord (rawSamplerBoundaries p)).map Sum.inr := by
    simp only [boundaryBitFrame,rowFrameTaggedEncoding,encodedRows,List.flatMap_map,id,unaryArithmeticWord,unaryRationalWord]
  rw [he]
  simpa only [Function.comp_def,UnaryArithmetic.eval] using h

private def boundaryBitInputs (p : RawVerifierInstance) : List BoundaryBitInput :=
  (rawSamplerBoundaries p).map (fun q => (rawVerifierCoinCount p+1,q))

private noncomputable def boundaryBitInputs_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape (encodedRows boundaryBitTape) boundaryBitInputs := by
  let F := machineComposition_polytime boundaryBitFrame_polytime (machineRowFrameTagged_polytime ()) (.inl ())
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,boundaryBitFrame,boundaryBitInputs,boundaryBitTape,encodedRows,List.flatMap_map,
    List.map_map,id] using F.outputsFun p

def rawSamplerBoundaryBits (p : RawVerifierInstance) : List (List Bool) :=
  (rawSamplerBoundaries p).map (fun q => binaryWordLE (rawVerifierCoinCount p+1) (binaryReadNatural q))

/-- Generate the fixed-length little-endian comparison words used by the
reversible interval tests, including their leading zero padding. -/
noncomputable def rawSamplerBoundaryBits_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape (encodedRows id) rawSamplerBoundaryBits := by
  let F := machineComposition_polytime boundaryBitInputs_polytime
    (machineMapRows_polytime boundaryBitWord_polytime (.inr ())) none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : (boundaryBitInputs p).map boundaryBitWord=rawSamplerBoundaryBits p := by
    simp only [boundaryBitInputs,rawSamplerBoundaryBits,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro q hq
    have hc := samplerBoundary_canonical p q hq
    obtain ⟨n,hn,hv⟩ := samplerBoundary_readNatural p q hq
    have hx : binaryReadNatural q<2^(rawVerifierCoinCount p+1) := by
      rw [binaryReadNatural_exact q n hc hv,pow_succ]
      have h : 0<(2 : ℕ)^rawVerifierCoinCount p := by positivity
      omega
    exact boundaryBitWord_exact (rawVerifierCoinCount p+1,q) hc hx
  simpa only [Function.comp_def,he] using F.outputsFun p

theorem rawSamplerBoundaryBits_exact (p : RawVerifierInstance) :
    let zs := rawCoherentNumerators p
    let k := dyadicVerifierSamplingBits zs
    rawSamplerBoundaryBits p=
      (recordPrefixes (completeSamplerWeights (zs.map Int.natAbs) (2^k))).map
        (fun xs => binaryWordLE (k+1) xs.sum) := by
  intro zs k
  have h (q : BinaryRational) (hq : q ∈ rawSamplerBoundaries p) :
      binaryReadNatural q=⌊q.value⌋₊ := by
    obtain ⟨n,_,hv⟩ := samplerBoundary_readNatural p q hq
    rw [binaryReadNatural_exact q n (samplerBoundary_canonical p q hq) hv,hv,Nat.floor_natCast]
  unfold rawSamplerBoundaryBits
  rw [rawVerifierCoinCount_matches]
  trans (rawSamplerBoundaries p).map (fun q => binaryWordLE (k+1) ⌊q.value⌋₊)
  · apply List.map_congr_left
    intro q hq
    rw [h q hq]
  · change (rawSamplerBoundaries p).map ((fun x : ℚ => binaryWordLE (k+1) ⌊x⌋₊) ∘ BinaryRational.value)=_
    rw [← List.map_map,rawSamplerBoundaries_exact,List.map_map]
    simp only [Function.comp_def,Nat.floor_natCast,k,zs]

private def rawSamplerEqualWidth (p : RawVerifierInstance) : EqualWidthRecords Bool where
  rows := rawSamplerBoundaryBits p
  width := rawVerifierCoinCount p+1
  exactWidth := by
    intro xs hx
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hx
    exact binaryWordLE_length _ _

def rawSamplerIntervalWords (p : RawVerifierInstance) : List (List (Bool × Bool)) :=
  adjacentRecords (rawSamplerBoundaryBits p)

/-- Emit one record per interval, with the low and high comparison bits
aligned and generated from the original rational verifier input. -/
noncomputable def rawSamplerIntervalWords_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape (encodedRows id) rawSamplerIntervalWords := by
  let F := rawSamplerBoundaryBits_polytime
  let A : TM2ComputableInPolyTime rawVerifierInputTape
      (fun p : EqualWidthRecords Bool => encodedRows id p.rows) rawSamplerEqualWidth :=
    {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=F.outputsFun}
  let G := machineComposition_polytime A adjacentRecords_polytime none
  exact G

theorem rawSamplerIntervalWords_exact (p : RawVerifierInstance) :
    let zs := rawCoherentNumerators p
    let k := dyadicVerifierSamplingBits zs
    let boundaries := (recordPrefixes (completeSamplerWeights (zs.map Int.natAbs) (2^k))).map
      (fun xs => binaryWordLE (k+1) xs.sum)
    rawSamplerIntervalWords p=List.zipWith List.zip boundaries.dropLast boundaries.tail := by
  dsimp only
  rw [rawSamplerIntervalWords,rawSamplerBoundaryBits_exact]
  rfl

end QMA1D
