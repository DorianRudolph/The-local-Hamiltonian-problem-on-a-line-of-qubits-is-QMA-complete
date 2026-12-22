import QMA1D.RawCoherentLayoutMachine
import QMA1D.BinaryPreparedMeasurement

/-! The sign record for each controlled Pauli branch. -/

namespace QMA1D

open Turing

private def signCell (s : Bool × Bool) (x : Bool ⊕ Bool) : (Bool × Bool) × Option Bool :=
  match x with
  | .inr sign => ((sign,s.2),none)
  | .inl bit => ((s.1,s.2 || bit),none)

private def signEnd (s : Bool × Bool) : List Bool := [s.1 && s.2]

private theorem scanSignMagnitude (sign seen : Bool) (xs : List Bool) :
    columnScan signCell signEnd (sign,seen) (xs.map Sum.inl)=[sign && (seen || xs.any id)] := by
  induction xs generalizing seen with
  | nil => simp [columnScan,signEnd]
  | cons x xs ih =>
    change columnScan signCell signEnd (sign,seen || x) (xs.map Sum.inl)=_
    rw [ih,List.any_cons]
    simp only [id,Bool.or_assoc]

private noncomputable def coefficientSign_polytime :
    TM2ComputableInPolyTime signedWord (fun b => [b]) binaryCoefficientNegative := by
  let F := columnScanOptional_polytime (false,false) signCell (some ∘ fun s => s.1 && s.2) false
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : columnScan signCell signEnd (false,false) (signedWord p)=[binaryCoefficientNegative p] := by
    change columnScan signCell signEnd (p.negative,false) (p.magnitude.map Sum.inl)=_
    simpa only [Bool.false_or,binaryCoefficientNegative] using scanSignMagnitude p.negative false p.magnitude
  have h := F.outputsFun (signedWord p)
  change TM2OutputsInTime F.tm _ (some ((columnScan signCell signEnd (false,false) (signedWord p)).reverse.map _)) _ at h
  rw [he,List.reverse_singleton] at h
  exact h

def rawCoherentReadoutSigns (p : RawVerifierInstance) : List Bool :=
  (rawCoherentNumerators p).map (fun z => decide (z<0))

/-- Generate the negative-branch bits in order from the original chain and bounds.
The sign bit of a zero magnitude cannot trigger a sign flip. -/
noncomputable def rawCoherentReadoutSigns_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape (encodedRows (fun b => [b])) rawCoherentReadoutSigns := by
  let F := machineComposition_polytime rawVerifierNumerators_polytime
    (machineMapRows_polytime coefficientSign_polytime (.inl false)) none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : (rawVerifierNumerators p).map binaryCoefficientNegative=rawCoherentReadoutSigns p := by
    simp only [rawCoherentReadoutSigns,rawCoherentNumerators,List.map_map,Function.comp_def]
    exact List.map_congr_left (fun x _ => binaryCoefficientNegative_exact x)
  simpa only [Function.comp_def,he] using F.outputsFun p

theorem rawCoherentReadoutSigns_getElem (p : RawVerifierInstance)
    (i : Fin (rawCoherentNumerators p).length) :
    (rawCoherentReadoutSigns p)[i.val]'(by simp [rawCoherentReadoutSigns,i.isLt])=
      decide ((rawCoherentNumerators p)[i.val]<0) := by
  simp only [rawCoherentReadoutSigns,List.getElem_map]

end QMA1D
