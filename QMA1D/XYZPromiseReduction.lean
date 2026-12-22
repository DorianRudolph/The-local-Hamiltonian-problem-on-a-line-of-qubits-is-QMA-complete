import QMA1D.XYZPromiseStatement
import QMA1D.RawPartIDyadicHardness

/-! Connect the standalone Part I promise problem to the checked tape machine. -/

namespace QMA1D.PromiseStatement

open Turing

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- Acceptance and rejection for the arbitrary-wire verifier input, with
completeness `2/3` and soundness `1/3`. -/
noncomputable def circuitVerification : PromiseProblem RawHNNHardnessInput where
  yes := {p | pairVerifierAccepts p.ancillas p.circuit.gates}
  no := {p | pairVerifierRejects p.ancillas p.circuit.gates}
  disjoint := by
    rw [Set.disjoint_left]
    rintro p ⟨v,hv,hClean,hAccept⟩ hReject
    have h := hReject v hClean
    rw [hv,one_pow,mul_one] at h
    linarith

def OpenXYZHasCircuitReduction : Prop :=
  PromiseProblem.PolyTimeReducible rawHNNHardnessTape encOpenXYZBits circuitVerification openXYZ

private def inputPower : ℕ → UnaryArithmetic
  | 0 => .constant 1
  | d+1 => .mul (inputPower d) .input

private theorem inputPower_eval (d t : ℕ) : (inputPower d).eval t = t^d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [inputPower,UnaryArithmetic.eval,ih,pow_succ]

private def gapBoundWord (C d : ℕ) : UnaryArithmetic :=
  .add (.mul (.constant C) (inputPower d)) (.constant 1)

private theorem gapBoundWord_eval (C d t : ℕ) : (gapBoundWord C d).eval t = C*t^d+1 := by
  simp only [gapBoundWord,UnaryArithmetic.eval,inputPower_eval]

private noncomputable def inputLengthRoutine : UnaryTapeRoutine rawHNNHardnessTape :=
  UnaryTapeRoutine.ofFilter (fun p => (rawHNNHardnessTape p).length) (fun _ => some ())
    (by intro p; simp only [List.filterMap_eq_map',List.map_const',unaryRationalWord])

private noncomputable def reducedInput (params : PartIRationalParameters) (C d : ℕ) (p : RawHNNHardnessInput) : OpenXYZInput :=
  (rawPartIDyadicXYZOutputRecords params p,C*(rawHNNHardnessTape p).length^d+1)

private noncomputable def reducedInput_polytime (params : PartIRationalParameters) (C d : ℕ) :
    TM2ComputableInPolyTime rawHNNHardnessTape encOpenXYZ (reducedInput params C d) := by
  let F := machineMapOutputLetters_polytime (rawPartIDyadicXYZOutput_polytime params)
    (Sum.inl : Option RationalWordLetter → OpenXYZLetter) none (.inl none)
  let G := machineMapOutputLetters_polytime (unaryThen inputLengthRoutine.machine (gapBoundWord C d))
    (Sum.inr : Unit → OpenXYZLetter) () (.inr ())
  let M := machineCollect_polytime F G (.inl ()) (.inl none)
  refine {toTM2ComputableAux := M.toTM2ComputableAux,time := M.time,outputsFun := ?_}
  intro p
  simpa only [Function.comp_def,id,reducedInput,encOpenXYZ,List.map_replicate,gapBoundWord_eval,
    inputLengthRoutine,UnaryTapeRoutine.ofFilter,unaryRationalWord] using M.outputsFun p

/-- Encode the framed XYZ records and gap suffix as fixed-width binary cells. -/
noncomputable def xyzBits_polytime :
    TM2ComputableInPolyTime encOpenXYZ encOpenXYZBits id := by
  let W : TM2ComputableInPolyTime id id xyzBitPairs := by
    simpa only [Option.toList_some,List.singleton_append] using!
      wordExpandTwo_polytime (fun x : OpenXYZLetter => (some (letterBitPairs x).1,some (letterBitPairs x).2))
        (false,false)
  let B : TM2ComputableInPolyTime id id xyzPairBits := by
    simpa only [Option.toList_some,List.singleton_append] using!
      wordExpandTwo_polytime (fun x : Bool × Bool => (some x.1,some x.2)) false
  let M := machineComposition_polytime W B (false,false)
  refine {toTM2ComputableAux := M.toTM2ComputableAux,time := M.time,outputsFun := ?_}
  intro p
  exact M.outputsFun (encOpenXYZ p)

private theorem inputLength_pos (p : RawHNNHardnessInput) : 0 < (rawHNNHardnessTape p).length := by
  have h := rawPartIPhysicalLength_le_input p
  have hL : 2 ≤ rawHNNPhysicalLength p := (rawHNNPartISetupInput p).lengthValid
  by_contra! hZero
  simp only [Nat.le_zero.mp hZero,zero_pow (by decide : (3 : ℕ)≠0),mul_zero] at h
  omega

private theorem inverse_gap_bound {c : ℚ} (hc : 0<c) (C d t : ℕ) (hC : 1/c ≤ (C : ℚ)) (ht : 0<t) :
    1/((C*t^d+1 : ℕ) : ℚ) ≤ c/(t : ℚ)^d := by
  have hT : 0 < (t : ℚ)^d := pow_pos (by exact_mod_cast ht) _
  have hM : 1≤(C : ℚ)*c := (div_le_iff₀ hc).mp hC
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.succ_pos (C*t^d)) hT]
  simp only [one_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one]
  calc
    _ ≤ ((C : ℚ)*c)*(t : ℚ)^d := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hM hT.le
    _ ≤ _ := by nlinarith only [hc]

/-- The standalone ground-energy promise problem receives the verified
polynomial-time reduction from arbitrary-wire circuit verification. -/
theorem openXYZ_hasCircuitReduction : OpenXYZHasCircuitReduction := by
  obtain ⟨params,c,d,hc,_,H⟩ := rawPartIDyadicHardness
  let C := ⌈1/c⌉₊
  have hC : 1/c ≤ (C : ℚ) := Nat.le_ceil _
  have valid (p : RawHNNHardnessInput) :
      OpenXYZValid (reducedInput params C d p) (rawPartIOutputXYZ params true p)
        ((rawPartIDyadicThreshold params false).value p).value
        ((rawPartIDyadicThreshold params true).value p).value := by
    obtain ⟨hr,hd,hs,he,hf,_,_,hg⟩ := H p
    have hSize : 0 < nPath (rawHNNPhysicalLength p) := by
      have h := (rawHNNPartISetupInput p).lengthValid
      change 2 ≤ rawHNNPhysicalLength p at h
      unfold nPath
      omega
    let a := ((rawPartIDyadicThreshold params false).value p).value
    let b := ((rawPartIDyadicThreshold params true).value p).value
    change (reducedInput params C d p).1.map BinaryRational.value =
      xyzValues (rawPartIOutputXYZ params true p) a b at hr
    refine ⟨hSize,hr,?_,hs,he,hf,Nat.succ_pos _,?_⟩
    · rw [← hr]
      exact hd
    · exact (inverse_gap_bound hc C d _ hC (inputLength_pos p)).trans hg
  refine ⟨reducedInput params C d,
    ⟨machineComposition_polytime (reducedInput_polytime params C d) xyzBits_polytime (.inl none)⟩,?_,?_⟩
  · intro p hp
    exact ⟨_,_,_,_,valid p,(H p).2.2.2.2.2.1 hp⟩
  · intro p hp
    exact ⟨_,_,_,_,valid p,(H p).2.2.2.2.2.2.1 hp⟩

end QMA1D.PromiseStatement
