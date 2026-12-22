import QMA1D.PartIBondTargetMachine
import QMA1D.BinaryPrecisionScales

/-! Generate the numerical controls for the Part I site table. -/

namespace QMA1D

open Turing

private def countNumerator : RationalWordLetter → Option Unit
  | .inl (.inl _) => some ()
  | _ => none

private noncomputable def unaryLog2Length_polytime :
    TM2ComputableInPolyTime unaryRationalWord unaryRationalWord (fun n => (n+1).log2+1) := by
  let S := unaryThen (UnaryTapeRoutine.ofFilter (encoding := unaryRationalWord) id some
    (by intro n; simp only [List.filterMap_some,id])).machine (.add .input (.constant 1))
  let C := machineComposition_polytime S unaryCountRational_polytime ()
  let F := wordFilterMap_polytime countNumerator ()
  let R : TM2ComputableInPolyTime binaryRationalWord unaryRationalWord (fun q => q.numerator.magnitude.length) := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro q
    simpa only [binaryRationalWord,List.filterMap_cons,List.filterMap_append,List.filterMap_map,Function.comp_def,
      countNumerator,List.filterMap_none,List.append_nil,List.filterMap_eq_map',List.map_const',unaryRationalWord]
      using F.outputsFun (binaryRationalWord q)
  let G := machineComposition_polytime C R (.inr false)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  let q := unaryCountRational (p+1)
  have hc : binaryCanonicalWord q.numerator.magnitude=q.numerator.magnitude :=
    (unaryCountRational_exact (p+1)).1.1
  have hv : binaryValueLE q.numerator.magnitude=p+1 := by
    simp only [q,unaryCountRational_encode (p+1) (Nat.succ_pos p),binaryEncodeRational,
      binaryEncodeNatural_value,Rat.num_natCast,Int.natAbs_natCast]
  have h := binaryCanonicalWord_length_log2 q.numerator.magnitude (by rw [hv]; omega)
  rw [hc,hv] at h
  simpa only [Function.comp_def,UnaryArithmetic.eval,UnaryTapeRoutine.ofFilter,id,q,h] using G.outputsFun p

noncomputable def handoffSitePrecision (params : PartIRationalParameters) (p : RawHNNHardnessInput) : ℕ :=
  (binaryPartISetup params (rawHNNPartISetupInput p).length (rawHNNPartISetupInput p).gap).1.sitePrecision

private def handoffPrecisionCell :
    RawPartISetupLetter ⊕ (RawHNNSetupLetter ⊕ Option (Option RationalWordLetter)) → Option Unit
  | .inl (.inr (.inl u)) => some u
  | _ => none

private noncomputable def sitePrecisionOnHandoff (params : PartIRationalParameters) :
    UnaryTapeRoutine (rawHNNPartIHandoffTape params) :=
  .ofFilter (handoffSitePrecision params) handoffPrecisionCell (fun p => by
    simp only [rawHNNPartIHandoffTape,rawPartISetupWord,handoffSitePrecision,List.map_append,List.map_map,
      List.filterMap_append,List.filterMap_map,Function.comp_def,handoffPrecisionCell,
      List.filterMap_some,List.filterMap_none,List.nil_append,List.append_nil])

def partISitePrecisionWord (params : PartIRationalParameters) (p : ℕ) : List (Fin 3) :=
  let v := p+params.siteExtra
  List.replicate v 0++List.replicate (siteContactPrecision v params.contactExtra) 1++
    List.replicate (params.siteStride*p) 2

/-- The extra moment precision, contact precision and inverse iteration
count are computed from the site precision produced by the HNN handoff. -/
noncomputable def partISitePrecisionsFromHandoff_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime (rawHNNPartIHandoffTape params) (partISitePrecisionWord params) (handoffSitePrecision params) := by
  let a := (.inl (.inl none) : RawPartISetupLetter ⊕ (RawHNNSetupLetter ⊕ Option (Option RationalWordLetter)))
  let P := sitePrecisionOnHandoff params
  let E := unaryThen P.machine (.add .input (.constant params.siteExtra))
  let L := machineComposition_polytime E unaryLog2Length_polytime ()
  let M := unaryThen L (.add (.mul (.constant 4) .input) (.constant params.contactExtra))
  let K := unaryAddOn a E M
  let T := unaryThen P.machine (.mul (.constant params.siteStride) .input)
  let U := machineMapOutputLetters_polytime E (fun _ => (0 : Fin 3)) () 0
  let V := machineMapOutputLetters_polytime K (fun _ => (1 : Fin 3)) () 0
  let W := machineMapOutputLetters_polytime T (fun _ => (2 : Fin 3)) () 0
  let F := machineCollect_polytime U (machineCollect_polytime V W a 0) a 0
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [partISitePrecisionWord,siteContactPrecision,P,sitePrecisionOnHandoff,UnaryTapeRoutine.ofFilter,
    UnaryArithmetic.eval,Function.comp_def,unaryRationalWord,List.map_replicate,List.append_assoc,id,Nat.add_assoc]
    using F.outputsFun p

noncomputable def rawPartISitePrecisions_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (partISitePrecisionWord params) (handoffSitePrecision params) := by
  let F := machineComposition_polytime (rawHNNPartIHandoff_polytime params)
    (partISitePrecisionsFromHandoff_polytime params) (.inl (.inl none))
  exact F

/-- The occupation weights of the site solve are generated from the
original circuit's reconstructed length and gap. -/
noncomputable def rawPartIOccupationWeights_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows binaryRationalWord) (fun p =>
      let q := rawHNNPartISetupInput p
      let S := (binaryPartISetup params q.length q.gap).1
      List.ofFn (binaryOccupationWeights S.oddDrive).1 ++ List.ofFn (binaryOccupationWeights S.evenDrive).1) := by
  let F := machineComposition_polytime rawHNNPartISetupInput_polytime (partIOccupationWeights_polytime params) (.inl ())
  exact F

noncomputable def contactPrecision_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime (partISitePrecisionWord params) unaryRationalWord
      (fun p => siteContactPrecision (p+params.siteExtra) params.contactExtra) :=
  (UnaryTapeRoutine.ofFilter (encoding := partISitePrecisionWord params)
    (fun p => siteContactPrecision (p+params.siteExtra) params.contactExtra)
    (fun x => if x=1 then some () else none) (fun p => by
      simp [partISitePrecisionWord,unaryRationalWord,List.filterMap_append])).machine

private def contactRootInput (r : ℚ) (p : ℕ) : DyadicSquareRootTapeInput :=
  ⟨binaryEncodeRational r,p,(binaryEncodeRational_canonical r).2.2.1⟩

private noncomputable def contactRootRoutine (r : ℚ) : RationalTapeArithmetic unaryRationalWord where
  value := fun p => (binaryRationalSqrtDyadic (binaryEncodeRational r) p).1
  canonical := fun p => (binaryRationalSqrtDyadic_exact _ p (binaryEncodeRational_canonical r)).1
  machine := by
    let C : RationalTapeArithmetic unaryRationalWord := RationalTapeArithmetic.constant r
    let P : UnaryTapeRoutine unaryRationalWord := .ofFilter id some (fun p => by simp)
    let F := machineEncodedFanout_polytime C.machine P.machine () (.inr false) ()
    let G : TM2ComputableInPolyTime unaryRationalWord binaryRawDyadicRootTape (contactRootInput r) := by
      refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
      intro p
      simpa only [C,P,contactRootInput,binaryRawDyadicRootTape,RationalTapeArithmetic.constant_value,
        UnaryTapeRoutine.ofFilter,unaryRationalWord,List.map_replicate,id] using F.outputsFun p
    let H := machineComposition_polytime G binaryRawDyadicRoot_polytime (.inr ())
    exact H

noncomputable def contactEntryRoutine (k : Fin 8 × Fin 8 × Bool) : RationalTapeArithmetic unaryRationalWord :=
  let (i,j,im) := k
  if im then .constant (if i=j then 1 else 0)
  else
    let r := contactRootRoutine (dataContactDickeRatio i j)
    let c : RationalTapeArithmetic unaryRationalWord := .constant (dataContactOffDiagonalCoefficient i j)
    let d : RationalTapeArithmetic unaryRationalWord := .constant (if i=j then 2 else 0)
    d.add () (c.mul () r)

theorem contactEntryRoutine_exact (p : ℕ) (k : Fin 8 × Fin 8 × Bool) :
    (contactEntryRoutine k).value p=
      if k.2.2 then ((binaryDataContact p).1 k.1 k.2.1).im else ((binaryDataContact p).1 k.1 k.2.1).re := by
  obtain ⟨i,j,b⟩ := k
  cases b <;> simp only [contactEntryRoutine,binaryDataContact,eagerFiniteMatrix_apply,Matrix.of_apply,
    Bool.false_eq_true,ite_true,ite_false,RationalTapeArithmetic.constant_value,RationalTapeArithmetic.add_value,
    RationalTapeArithmetic.mul_value,contactRootRoutine,binaryDataContactEntry,BinaryRationalExpression.inputConstant,
    BinaryRationalExpression.add,BinaryRationalExpression.mul,BinaryRationalExpression.run,BinaryRationalFoldOp.applyBinary]

private noncomputable def contactEntriesOnPrecision_polytime (ks : List (Fin 8 × Fin 8 × Bool)) :
    TM2ComputableInPolyTime unaryRationalWord (encodedRows binaryRationalWord)
      (fun p => ks.map (fun k => (contactEntryRoutine k).value p)) := by
  induction ks with
  | nil =>
    let F := machineLiteralWord_polytime (encoding := unaryRationalWord) () (none : Option RationalWordLetter) []
    exact {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=F.outputsFun}
  | cons k ks ih =>
    let A := machineMapOutputLetters_polytime (contactEntryRoutine k).machine some (.inr false) none
    let T := wordAppendOne_polytime (none : Option RationalWordLetter)
    let B : TM2ComputableInPolyTime (fun q => (binaryRationalWord q).map some) id
        (fun q => (binaryRationalWord q).map some++[none]) :=
      {toTM2ComputableAux:=T.toTM2ComputableAux,time:=T.time,outputsFun:=fun q => T.outputsFun _}
    let F := machineCollect_polytime (machineComposition_polytime A B none) ih () none
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [Function.comp_def,encodedRows,List.map_cons,List.flatMap_cons,List.append_assoc,id] using F.outputsFun p

private def dataContactIndices : List (Fin 8 × Fin 8 × Bool) :=
  (List.ofFn fun i : Fin 8 => (List.ofFn fun j : Fin 8 => [(i,j,false),(i,j,true)]).flatten).flatten

/-- Emit every exact dyadic contact-matrix entry used by the local site
tables from the computed precision of the original circuit. -/
noncomputable def rawPartIDataContact_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows binaryRationalWord) (fun p =>
      let c := siteContactPrecision (handoffSitePrecision params p+params.siteExtra) params.contactExtra
      dataContactIndices.map (fun k =>
        let q := (binaryDataContact c).1 k.1 k.2.1
        if k.2.2 then q.im else q.re)) := by
  let A := machineComposition_polytime (rawPartISitePrecisions_polytime params) (contactPrecision_polytime params) 0
  let F := machineComposition_polytime A (contactEntriesOnPrecision_polytime dataContactIndices) ()
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,contactEntryRoutine_exact] using F.outputsFun p

end QMA1D
