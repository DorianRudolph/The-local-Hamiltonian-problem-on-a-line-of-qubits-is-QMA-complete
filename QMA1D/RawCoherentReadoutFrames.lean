import QMA1D.RawCoherentReadoutSigns
import QMA1D.IndexPayloadMachine
import QMA1D.SelectorAddressSchedule
import QMA1D.UnaryAxisMachine
import QMA1D.CoherentReadoutMachine

/-! Generate input records for the controlled Pauli branches. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

structure ReadoutDimensions where
  sites : ℕ
  selectorWidth : ℕ
  comparisonWidth : ℕ

private def ReadoutDimensions.word (p : ReadoutDimensions) : List (Fin 3) :=
  List.replicate p.sites 0++List.replicate p.selectorWidth 1++List.replicate p.comparisonWidth 2

def rawReadoutDimensions (p : RawVerifierInstance) : ReadoutDimensions :=
  ⟨p.bounds.sites,trialSelectorWidth (rawCoherentNumerators p),rawVerifierCoinCount p+1⟩

private noncomputable def rawReadoutDimensions_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape ReadoutDimensions.word rawReadoutDimensions := by
  let k := unaryThen rawCoinCount_polytime (.add .input (.constant 1))
  let a := verifierLayoutBlank
  let L := machineMapOutputLetters_polytime verifierSiteCount_polytime (fun _ => (0 : Fin 3)) () 0
  let M := machineMapOutputLetters_polytime rawCoherentSelectorWidthOnTape (fun _ => (1 : Fin 3)) () 0
  let R := machineMapOutputLetters_polytime k (fun _ => (2 : Fin 3)) () 0
  let F := machineCollect_polytime L (machineCollect_polytime M R a 0) a 0
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [ReadoutDimensions.word,rawReadoutDimensions,id,unaryRationalWord,List.map_replicate,
    List.append_assoc,UnaryArithmetic.eval] using F.outputsFun p

private abbrev ReadoutTermFrame := ReadoutDimensions × (Bool × ℕ)
private abbrev ReadoutTermCell := (Unit ⊕ Bool) ⊕ Fin 3

private def readoutTermFrameWord (p : ReadoutTermFrame) : List ReadoutTermCell :=
  framedRow p.1.word (framedRow [p.2.1] (unaryRationalWord p.2.2))

def rawReadoutTermFrames (p : RawVerifierInstance) : List ReadoutTermFrame :=
  (rawCoherentReadoutSigns p).zipIdx |>.map (fun r => (rawReadoutDimensions p,r))

private theorem indexedSignWord (xs : List Bool) (start : ℕ) :
    ((xs.map (fun b => [b])).zipIdx start).map (fun r => framedRow r.1 (unaryRationalWord r.2))=
      (xs.zipIdx start).map (fun r => framedRow [r.1] (unaryRationalWord r.2)) := by
  induction xs generalizing start with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.zipIdx_cons,ih]

private noncomputable def rawReadoutIndexedSigns_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape (encodedRows id)
      (fun p => (rawCoherentReadoutSigns p).zipIdx |>.map (fun r => framedRow [r.1] (unaryRationalWord r.2))) := by
  let F := machineIndexPayloads_polytime false
  let R : TM2ComputableInPolyTime (encodedRows (fun b : Bool => [b])) (encodedRows id)
      (fun xs => xs.zipIdx |>.map (fun r => framedRow [r.1] (unaryRationalWord r.2))) := by
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro xs
    simpa only [encodedRows,List.flatMap_map,id,indexedSignWord] using F.outputsFun (xs.map (fun b => [b]))
  let G := machineComposition_polytime rawCoherentReadoutSigns_polytime R none
  exact G

private noncomputable def rawReadoutTermFrames_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape (encodedRows readoutTermFrameWord) rawReadoutTermFrames := by
  let F := machineEncodedFanout_polytime rawReadoutDimensions_polytime rawReadoutIndexedSigns_polytime verifierLayoutBlank 0 none
  let G : TM2ComputableInPolyTime rawVerifierInputTape rowFrameTaggedEncoding (fun p => ((rawReadoutDimensions p).word,
      ((rawCoherentReadoutSigns p).zipIdx).map (fun r => framedRow [r.1] (unaryRationalWord r.2)))) :=
    {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=F.outputsFun}
  let H := machineComposition_polytime G (machineRowFrameTagged_polytime 0) (.inl 0)
  refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,rawReadoutTermFrames,readoutTermFrameWord,encodedRows,List.flatMap_map,List.map_map,id]
    using H.outputsFun p

/-- Each controlled Pauli branch receives the site count, selector width,
comparison width, computed sign and index derived from its record position. -/
noncomputable def rawCoherentReadoutFrames_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape
      (fun p => encodedRows readoutTermFrameWord (rawReadoutTermFrames p)) id := by
  let F := rawReadoutTermFrames_polytime
  exact {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=F.outputsFun}

private def termDimensionCell (lane : Fin 3) : ReadoutTermCell → Option Unit
  | .inr j => if j=lane then some () else none
  | .inl _ => none

private theorem termDimensionCells (p : ReadoutTermFrame) (j : Fin 3) :
    (readoutTermFrameWord p).filterMap (termDimensionCell j)=
      unaryRationalWord (if j=0 then p.1.sites else if j=1 then p.1.selectorWidth else p.1.comparisonWidth) := by
  fin_cases j <;>
    simp [readoutTermFrameWord,framedRow,ReadoutDimensions.word,List.filterMap_replicate,
      List.filterMap_cons,termDimensionCell,unaryRationalWord]

private noncomputable def termDimension (j : Fin 3) : UnaryTapeRoutine readoutTermFrameWord :=
  .ofFilter (fun p => if j=0 then p.1.sites else if j=1 then p.1.selectorWidth else p.1.comparisonWidth)
    (termDimensionCell j) (fun p => termDimensionCells p j)

private def termIndexCell : ReadoutTermCell → Option Unit
  | .inl (.inl _) => some ()
  | _ => none

private noncomputable def termIndex : UnaryTapeRoutine readoutTermFrameWord :=
  .ofFilter (fun p => p.2.2) termIndexCell (fun p => by
    simp [readoutTermFrameWord,framedRow,List.filterMap_map,List.filterMap_cons,List.filterMap_replicate,
      Function.comp_def,termIndexCell,unaryRationalWord])

private def termSignCell : ReadoutTermCell → Option Bool
  | .inl (.inr s) => some s
  | _ => none

private noncomputable def termSign_polytime :
    TM2ComputableInPolyTime readoutTermFrameWord (fun b => [b]) (fun p => p.2.1) := by
  let F := wordFilterMap_polytime termSignCell false
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa [readoutTermFrameWord,framedRow,List.filterMap_map,Function.comp_def,termSignCell]
    using F.outputsFun (readoutTermFrameWord p)

def readoutPacket (w : ℕ) (tag : ReadoutTemplate) (a b c : ℕ) :
    List (Option (CircuitTemplateLetter ReadoutTemplate)) :=
  (circuitTemplateWord w tag ![a,b,c,a]).map some++[none]

def readoutTermTape (p : ReadoutTermFrame) : List (Option (CircuitTemplateLetter ReadoutTemplate)) :=
  let n := p.1.sites
  let s := p.1.selectorWidth
  let flag := samplerFlagAddress p.1.comparisonWidth p.2.2
  let out := s+n
  let w := out+1
  let j := p.2.2-1
  let numBondTerms := 3*(n-1)
  let d := s+(if j<numBondTerms then j else j-numBondTerms)/3
  let axis := if j%3=0 then ReadoutTemplate.basisX else if j%3=1 then .basisY else .basisZ
  let R := readoutPacket w
  (if p.2.2=0 then []
    else if j<numBondTerms then R axis flag d flag++R axis flag (d+1) flag++
      R .parity flag (d+1) out++R .parity flag d out
    else R axis flag d flag++R .parity flag d out)++
      (if p.2.1 then R .sign flag out flag else [])

private noncomputable def readoutWordCongr {f g : ReadoutTermFrame → List (Option (CircuitTemplateLetter ReadoutTemplate))}
    (F : TM2ComputableInPolyTime readoutTermFrameWord id f) (h : ∀ p, f p=g p) :
    TM2ComputableInPolyTime readoutTermFrameWord id g := by
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he := F.outputsFun p
  rw [h p] at he
  exact he

private noncomputable def readoutTermTape_polytime :
    TM2ComputableInPolyTime readoutTermFrameWord id readoutTermTape := by
  let a : ReadoutTermCell := .inl (.inl ())
  let z : Option (CircuitTemplateLetter ReadoutTemplate) := none
  let c := UnaryTapeRoutine.constant (encoding := readoutTermFrameWord)
  let add := UnaryTapeRoutine.add (encoding := readoutTermFrameWord) a
  let mul := UnaryTapeRoutine.mul (encoding := readoutTermFrameWord) a
  let n := termDimension 0
  let s := termDimension 1
  let k := termDimension 2
  let i := termIndex
  let j := i.pred
  let flag := (add k (mul (add i (c 1)) (add (c 4) (mul (c 6) k)))).pred
  let out := add s n
  let w := add out (c 1)
  let limit := mul (c 3) n.pred
  let bond := ((add j (c 1)).sub a limit).isZero
  let siteTerm := ((add j (c 1)).sub a limit).chooseZero a j (j.sub a limit)
  let site : UnaryTapeRoutine readoutTermFrameWord := ⟨fun p => siteTerm.value p/3,
    machineComposition_polytime siteTerm.machine unaryDivideThree_polytime ()⟩
  let d := add s site
  let r := add d (c 1)
  let empty := machineLiteralWord_polytime (encoding := readoutTermFrameWord) a z []
  let packet (tag : ReadoutTemplate) (b c e : UnaryTapeRoutine readoutTermFrameWord) :=
    circuitTemplateRowOn_polytime a tag w ![b,c,e,b]
  let join {f g : ReadoutTermFrame → List (Option (CircuitTemplateLetter ReadoutTemplate))}
      (F : TM2ComputableInPolyTime readoutTermFrameWord id f)
      (G : TM2ComputableInPolyTime readoutTermFrameWord id g) := machineCollect_polytime F G a z
  let choose {q : ReadoutTermFrame → Bool} {f g : ReadoutTermFrame → List (Option (CircuitTemplateLetter ReadoutTemplate))}
      (T : TM2ComputableInPolyTime readoutTermFrameWord (fun b => [b]) q)
      (F : TM2ComputableInPolyTime readoutTermFrameWord id f)
      (G : TM2ComputableInPolyTime readoutTermFrameWord id g) :=
    machineChooseWord_polytime a z T F G
  let fixedAxis (tag : ReadoutTemplate) := choose bond
    (join (packet tag flag d flag) (join (packet tag flag r flag)
      (join (packet .parity flag r out) (packet .parity flag d out))))
    (join (packet tag flag d flag) (packet .parity flag d out))
  let C0 := machineComposition_polytime j.machine (unaryResidueThree_polytime 0) ()
  let C1 := machineComposition_polytime j.machine (unaryResidueThree_polytime 1) ()
  let body := choose i.isZero empty
    (choose C0 (fixedAxis .basisX) (choose C1 (fixedAxis .basisY) (fixedAxis .basisZ)))
  let sign := choose termSign_polytime (packet .sign flag out flag) empty
  let F := join body sign
  refine readoutWordCongr F (fun p => ?_)

  have hw (l : Fin 4) (b c e : UnaryTapeRoutine readoutTermFrameWord) :
      (![b,c,e,b] l).value p=![b.value p,c.value p,e.value p,b.value p] l := by
    fin_cases l <;> rfl
  have hl (j limit : ℕ) : j+1-limit=0 ↔ j<limit := by omega
  simp only [packet,site,siteTerm,r,d,w,out,flag,limit,j,i,n,s,k,c,
    add,mul,hw,termIndex,termDimension,UnaryTapeRoutine.ofFilter,UnaryTapeRoutine.constant_value,
    UnaryTapeRoutine.add_value,UnaryTapeRoutine.mul_value,UnaryTapeRoutine.pred_value,UnaryTapeRoutine.sub_value,
    UnaryTapeRoutine.chooseZero_value,Nat.pred_eq_sub_one,Function.comp_def,id,hl,
    show (0 : Fin 3).val=0 from rfl,show (1 : Fin 3).val=1 from rfl,
    show (1 : Fin 3)≠0 by decide,show (2 : Fin 3)≠0 by decide,show (2 : Fin 3)≠1 by decide,
    ite_true,ite_false,decide_eq_true_eq,List.append_assoc]
  by_cases hz : p.2.2=0
  · simp only [readoutTermTape,hz,ite_true,List.nil_append,samplerFlagAddress,readoutPacket,id]
  · by_cases h0 : (p.2.2-1)%3=0
    · simp only [readoutTermTape,hz,h0,ite_true,ite_false,decide_true,decide_false,Bool.false_eq_true,
        samplerFlagAddress,readoutPacket,id,List.append_assoc]
    · by_cases h1 : (p.2.2-1)%3=1 <;> simp only [readoutTermTape,hz,h0,h1,ite_true,ite_false,
        decide_true,decide_false,Bool.false_eq_true,Nat.one_ne_zero,samplerFlagAddress,
        readoutPacket,id,List.append_assoc]

/-- Generate the aligned basis, parity and sign instructions of each term. -/
noncomputable def rawCoherentPauliBranchRecords_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape id
      (fun p => ((rawReadoutTermFrames p).map readoutTermTape).flatten) := by
  let F := machineComposition_polytime rawReadoutTermFrames_polytime
    (machineMapRows_polytime readoutTermTape_polytime (.inl (.inl ()))) none
  let G := machineComposition_polytime F (machineFlattenWordRows_polytime none) none
  exact G

end QMA1D
