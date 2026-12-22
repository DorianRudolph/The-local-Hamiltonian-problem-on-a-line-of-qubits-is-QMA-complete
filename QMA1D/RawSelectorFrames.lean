import QMA1D.RawSelectorSchedule
import QMA1D.IndexPayloadMachine

/-! Attach the generated selector register dimensions and interval index to each comparison. -/

namespace QMA1D

open Turing

private abbrev SelectorHeaderLetter := Bool
private abbrev SelectorFrameLetter := (Unit ⊕ (Bool × Bool)) ⊕ SelectorHeaderLetter

def rawSelectorHeader (p : RawVerifierInstance) : List SelectorHeaderLetter :=
  List.replicate (trialSelectorWidth (rawCoherentNumerators p)-1) false ++
    List.replicate (rawVerifierCoinCount p+1) true

private noncomputable def rawSelectorHeader_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape id rawSelectorHeader := by
  let W := machineComposition_polytime rawCoherentSelectorWidthOnTape unaryPred_polytime ()
  let F := machineMapOutputLetters_polytime W (fun _ => false) () false
  let k := unaryThen rawCoinCount_polytime (.add .input (.constant 1))
  let G := machineMapOutputLetters_polytime k (fun _ => true) () false
  let H := machineCollect_polytime F G verifierLayoutBlank false
  refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
  intro p
  simpa only [rawSelectorHeader,Function.comp_def,unaryRationalWord,List.map_replicate,Nat.pred_eq_sub_one,
    UnaryArithmetic.eval,id] using H.outputsFun p

def rawSelectorFrames (p : RawVerifierInstance) : List (List SelectorFrameLetter) :=
  (rawSamplerIntervalWords p).zipIdx |>.map (fun r =>
    framedRow (rawSelectorHeader p) (framedRow r.1 (unaryRationalWord r.2)))

/-- Number each generated interval and copy the register dimensions into
its aligned comparison word, including for the final fallback interval. -/
noncomputable def rawSelectorFrames_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape (encodedRows id) rawSelectorFrames := by
  let S := machineComposition_polytime rawSamplerIntervalWords_polytime (machineIndexPayloads_polytime (false,false)) none
  let F := machineEncodedFanout_polytime rawSelectorHeader_polytime S verifierLayoutBlank false none
  let A : TM2ComputableInPolyTime rawVerifierInputTape rowFrameTaggedEncoding
      (fun p => (rawSelectorHeader p,((rawSamplerIntervalWords p).zipIdx).map
        (fun r => framedRow r.1 (unaryRationalWord r.2)))) :=
    {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=F.outputsFun}
  let G := machineComposition_polytime A (machineRowFrameTagged_polytime false) (.inl false)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  simpa only [rawSelectorFrames,Function.comp_def,List.map_map] using G.outputsFun p

end QMA1D
