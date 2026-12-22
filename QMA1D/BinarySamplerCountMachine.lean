import QMA1D.BinarySamplerMachine
import QMA1D.BinaryRationalFoldMachine
import QMA1D.BinaryDyadicExponentMachine

/-! Compute the sampler's number of fair coins directly from the signed
mesh coefficient tape. -/

namespace QMA1D

open Turing

theorem binaryMagnitudeRational_canonical (x : BinaryInteger) : (binaryMagnitudeRational x).Canonical :=
  binaryIntegerRat_canonical ⟨false,x.magnitude⟩

noncomputable def binaryMagnitudeRational_polytime :
    TM2ComputableInPolyTime signedWord binaryRationalWord binaryMagnitudeRational := by
  let A := wordFilterMap_polytime (Sum.elim (some : Bool → Option Bool) (fun _ : Bool => none)) false
  let B := machineComposition_polytime A binaryCanonicalWord_polytime false
  let C := machineComposition_polytime B
    (wordFilterMap_polytime (fun b => some (.inl (.inl b))) (.inr false : RationalWordLetter)) false
  let R := wordReverse_polytime (.inr false : RationalWordLetter)
  let D := machineComposition_polytime C (wordAppendOne_polytime (.inl (.inr true) : RationalWordLetter)) (.inr false)
  let E := machineComposition_polytime (machineComposition_polytime D R (.inr false))
    (machineComposition_polytime (wordAppendOne_polytime (.inr false : RationalWordLetter)) R (.inr false)) (.inr false)
  refine {toTM2ComputableAux:=E.toTM2ComputableAux,time:=E.time,outputsFun:=?_}
  intro p
  have he : (signedWord p).filterMap (Sum.elim some (fun _ => none))=p.magnitude := by
    simp only [signedWord,List.filterMap_cons,Sum.elim_inr,List.filterMap_map,Function.comp_def,Sum.elim_inl,
      List.filterMap_some]
  simpa only [Function.comp_def,id,he,List.filterMap_eq_map',List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.reverse_reverse,List.nil_append,List.singleton_append,binaryMagnitudeRational,binaryIntegerRat,binaryRationalWord,List.map_cons,List.map_nil]
    using E.outputsFun (signedWord p)

private def samplerCountFoldInput (zs : List BinaryInteger) : RationalFoldMachineInput :=
  ⟨zs.map binaryMagnitudeRational,by
    intro x h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact binaryMagnitudeRational_canonical z⟩

private def samplerCountSum (zs : List BinaryInteger) : BinaryRational :=
  (binaryRationalFold .sum ((samplerCountFoldInput zs).operands.reverse)).1

private theorem samplerCountSum_canonical (zs : List BinaryInteger) : (samplerCountSum zs).Canonical :=
  (binaryRationalFold_exact .sum _ (fun x hx =>
    (samplerCountFoldInput zs).canonical x (List.mem_reverse.mp hx))).1

private theorem samplerCountSum_exact (zs : List BinaryInteger) :
    (binaryCeilDyadicExponent (samplerCountSum zs)).1=(binarySamplerCount zs).1 := by
  let xs := (samplerCountFoldInput zs).operands
  have hC (a : BinaryRational) (ha : a∈xs) := (samplerCountFoldInput zs).canonical a ha
  obtain ⟨hF,hB⟩ := binaryRationalFold_exact .sum xs hC
  obtain ⟨hR,hA⟩ := binaryRationalFold_exact .sum xs.reverse (fun a ha => hC a (List.mem_reverse.mp ha))
  have he : (samplerCountSum zs).value=(binaryRationalFold .sum xs).1.value := by
    change (binaryRationalFold .sum xs.reverse).1.value=(binaryRationalFold .sum xs).1.value
    rw [hA,hB]
    change ((xs.reverse.map BinaryRational.value).foldr (·+·) 0)=((xs.map BinaryRational.value).foldr (·+·) 0)
    rw [← List.sum_eq_foldr,← List.sum_eq_foldr,List.map_reverse,List.sum_reverse]
  change (binaryCeilDyadicExponent (samplerCountSum zs)).1=(binaryCeilDyadicExponent (binaryRationalFold .sum xs).1).1
  rw [binaryCeilDyadicExponent_exact _ (samplerCountSum_canonical zs),binaryCeilDyadicExponent_exact _ hF,he]

/-- Consume signed mesh coefficients and compute the sampler coin count in
unary. The absolute-value sum is evaluated on the tape. -/
noncomputable def binarySamplerCount_polytime :
    TM2ComputableInPolyTime (encodedRows signedWord) (fun n => List.replicate n ())
      (fun zs => (binarySamplerCount zs).1) := by
  let F := machineMapRows_polytime binaryMagnitudeRational_polytime (.inr false)
  let A : TM2ComputableInPolyTime (encodedRows signedWord)
      (fun p : RationalFoldMachineInput => encodedRows binaryRationalWord p.operands) samplerCountFoldInput :=
    {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=F.outputsFun}
  let B := machineComposition_polytime A (binaryRationalFoldRows_polytime .sum) none
  let C : TM2ComputableInPolyTime (encodedRows signedWord)
      (fun q : PositiveRationalTape => binaryRationalWord q.val)
      (fun zs => ⟨samplerCountSum zs,(samplerCountSum_canonical zs).2.2.1⟩) :=
    {toTM2ComputableAux:=B.toTM2ComputableAux,time:=B.time,outputsFun:=B.outputsFun}
  let G := machineComposition_polytime C binaryCeilDyadicExponent_polytime (.inr false)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,samplerCountSum_exact] using G.outputsFun p

/-- Compute the number of fair coins from the mesh-coefficient program tape. -/
noncomputable def binarySamplerCoinBits_polytime :
    TM2ComputableInPolyTime samplerCoefficientEncoding (fun n => List.replicate n ())
      (fun p => (binarySamplerCount (binarySamplerCoefficients p.chain p.precision).1).1) := by
  let G := machineComposition_polytime binarySamplerCoefficients_polytime binarySamplerCount_polytime none
  exact G

end QMA1D
