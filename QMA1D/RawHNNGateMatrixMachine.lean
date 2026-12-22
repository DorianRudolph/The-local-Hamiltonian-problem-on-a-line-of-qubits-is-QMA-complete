import QMA1D.BinaryHNNGateTable
import QMA1D.RationalTapeArithmetic
import QMA1D.TuringMachineWordExpand
import QMA1D.BinaryCircuitRoutingMachine

/-! Expand one scheduled gate into its 4-by-4 Gaussian rational matrix.
The only variable numerical word is the already computed dyadic factor. -/

namespace QMA1D

open Turing Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private inductive HNNGateAtom
  | zero | one | factor | negativeFactor
  deriving DecidableEq

private instance : Fintype HNNGateAtom :=
  ⟨{.zero,.one,.factor,.negativeFactor},by intro x; cases x <;> decide⟩

private def gateAtomValue (r : BinaryRational) : HNNGateAtom → BinaryRational
  | .zero => binaryEncodeRational 0
  | .one => binaryEncodeRational 1
  | .factor => r
  | .negativeFactor => r.negate

private abbrev GateCode := HNNGateAtom × HNNGateAtom

private def gateCodeZero : GateCode := (.zero,.zero)
private def gateCodeOne : GateCode := (.one,.zero)

private def singleGateCode (g : CircuitSingleGate) : Matrix (Fin 2) (Fin 2) GateCode :=
  match g with
  | .hadamard => !![(.factor,.zero),(.factor,.zero);(.factor,.zero),(.negativeFactor,.zero)]
  | .phase => !![gateCodeOne,gateCodeZero;gateCodeZero,(.factor,.factor)]
  | .phaseInv => !![gateCodeOne,gateCodeZero;gateCodeZero,(.factor,.negativeFactor)]

private def adjacentGateCode (g : CircuitAdjacentGate) (i j : Fin 4) : GateCode :=
  let u := (finProdFinEquiv (m := 2) (n := 2)).symm i
  let v := (finProdFinEquiv (m := 2) (n := 2)).symm j
  match g with
  | .left a => if u.2=v.2 then singleGateCode a u.1 v.1 else gateCodeZero
  | .right a => if u.1=v.1 then singleGateCode a u.2 v.2 else gateCodeZero
  | .cnot => if i.val=(if j.val<2 then j.val else 5-j.val) then gateCodeOne else gateCodeZero
  | .swap => if i.val=(if j.val=1 then 2 else if j.val=2 then 1 else j.val) then gateCodeOne else gateCodeZero

private def scheduledGateCode (g : Option CircuitAdjacentGate) (i j : Fin 4) : GateCode :=
  match g with
  | none => if i=j then gateCodeOne else gateCodeZero
  | some a => adjacentGateCode a i j

private def atomPairValue (r : BinaryRational) (g : GateCode) : BinaryGaussianRat :=
  ⟨gateAtomValue r g.1,gateAtomValue r g.2⟩

private theorem singleGateCode_exact (r : BinaryRational) (g : CircuitSingleGate) (i j : Fin 2) :
    atomPairValue r (singleGateCode g i j)=binarySingleGate r g i j := by
  cases g <;> fin_cases i <;> fin_cases j <;> rfl

private theorem adjacentGateCode_exact (r : BinaryRational) (g : CircuitAdjacentGate) (i j : Fin 4) :
    atomPairValue r (adjacentGateCode g i j)=binaryAdjacentGate r g i j := by
  cases g with
  | left g => simp only [adjacentGateCode,binaryAdjacentGate,Matrix.of_apply]; split <;> first | rfl | exact singleGateCode_exact .. 
  | right g => simp only [adjacentGateCode,binaryAdjacentGate,Matrix.of_apply]; split <;> first | rfl | exact singleGateCode_exact ..
  | cnot =>
    simp only [adjacentGateCode,binaryAdjacentGate,Matrix.of_apply]
    by_cases h : i.val=(if j.val<2 then j.val else 5-j.val)
    all_goals simp only [h,ite_true,ite_false]; rfl
  | swap =>
    simp only [adjacentGateCode,binaryAdjacentGate,Matrix.of_apply]
    by_cases h : i.val=(if j.val=1 then 2 else if j.val=2 then 1 else j.val)
    all_goals simp only [h,ite_true,ite_false]; rfl

def rawScheduledGateMatrix (r : BinaryRational) (g : Option CircuitAdjacentGate) :
    Matrix (Fin 4) (Fin 4) BinaryGaussianRat :=
  match g with
  | none => Matrix.of fun i j => if i=j then binaryGateOne else binaryGateZero
  | some a => binaryAdjacentGate r a

private theorem scheduledGateCode_exact (r : BinaryRational) (g : Option CircuitAdjacentGate) (i j : Fin 4) :
    atomPairValue r (scheduledGateCode g i j)=rawScheduledGateMatrix r g i j := by
  cases g with
  | none => simp only [scheduledGateCode,rawScheduledGateMatrix,Matrix.of_apply]; split <;> rfl
  | some g => exact adjacentGateCode_exact r g i j

structure RawHNNGateMatrixInput where
  gate : Option CircuitAdjacentGate
  factor : BinaryRational

abbrev RawHNNGateMatrixLetter := Option CircuitAdjacentGate ⊕ RationalWordLetter
private abbrev AtomScanLetter := RationalWordLetter ⊕ Bool

def rawHNNGateMatrixTape (p : RawHNNGateMatrixInput) : List RawHNNGateMatrixLetter :=
  .inl p.gate::(binaryRationalWord p.factor).map Sum.inr

private def toggleSign : RationalWordLetter → RationalWordLetter
  | .inr neg => .inr (!neg)
  | .inl b => .inl b

private theorem toggleSign_exact (r : BinaryRational) :
    (binaryRationalWord r).map toggleSign=binaryRationalWord r.negate := by
  simp only [binaryRationalWord,BinaryRational.negate,List.map_cons,List.map_append,List.map_map,
    Function.comp_def,toggleSign]

private def gateAtomStep (code : Option CircuitAdjacentGate → HNNGateAtom) (atom : HNNGateAtom) :
    RawHNNGateMatrixLetter → HNNGateAtom × Option AtomScanLetter
  | .inl g => (code g,none)
  | .inr x =>
    match atom with
    | .factor => (atom,some (.inl x))
    | .negativeFactor => (atom,some (.inl (toggleSign x)))
    | _ => (atom,none)

private def gateAtomEnd : HNNGateAtom → Option AtomScanLetter
  | .zero => some (.inr false)
  | .one => some (.inr true)
  | _ => none

private theorem gateAtomScan_payload (code : Option CircuitAdjacentGate → HNNGateAtom) (atom : HNNGateAtom)
    (xs : List RationalWordLetter) :
    columnScan (gateAtomStep code) (fun s => (gateAtomEnd s).toList) atom (xs.map Sum.inr)=
      match atom with
      | .zero => [.inr false]
      | .one => [.inr true]
      | .factor => xs.map Sum.inl
      | .negativeFactor => (xs.map toggleSign).map Sum.inl := by
  induction xs with
  | nil => cases atom <;> rfl
  | cons x xs ih =>
    cases atom with
    | zero => exact ih
    | one => exact ih
    | factor => exact congrArg (List.cons (.inl x)) ih
    | negativeFactor => exact congrArg (List.cons (.inl (toggleSign x))) ih

private def constantAtomToken : AtomScanLetter → Option AtomScanLetter × Option AtomScanLetter
  | .inl a => (some (.inl a),none)
  | .inr k => (some (.inl (.inr false)),some (.inr k))

private def emitAtomToken : AtomScanLetter → Option RationalWordLetter × Option RationalWordLetter
  | .inl a => (some a,none)
  | .inr false => (some (.inl (.inr true)),none)
  | .inr true => (some (.inl (.inl true)),some (.inl (.inr true)))

private def atomFrame (xs : List AtomScanLetter) : List RationalWordLetter :=
  (xs.flatMap (fun x => (constantAtomToken x).1.toList++(constantAtomToken x).2.toList)).flatMap
    (fun x => (emitAtomToken x).1.toList++(emitAtomToken x).2.toList)

private theorem atomFrame_words (xs : List RationalWordLetter) :
    atomFrame (xs.map Sum.inl)=xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons x) ih

private theorem atomFrame_exact (g : Option CircuitAdjacentGate → HNNGateAtom) (p : RawHNNGateMatrixInput) :
    atomFrame (columnScan (gateAtomStep g) (fun s => (gateAtomEnd s).toList) .zero (rawHNNGateMatrixTape p))=
      binaryRationalWord (gateAtomValue p.factor (g p.gate)) := by
  unfold rawHNNGateMatrixTape
  change atomFrame (columnScan (gateAtomStep g) (fun s => (gateAtomEnd s).toList)
    (g p.gate) ((binaryRationalWord p.factor).map Sum.inr))=_
  rw [gateAtomScan_payload]
  cases g p.gate with
  | zero => rfl
  | one => rfl
  | factor => exact atomFrame_words _
  | negativeFactor => rw [atomFrame_words,toggleSign_exact]; rfl

private noncomputable def hnnGateAtom_polytime (g : Option CircuitAdjacentGate → HNNGateAtom) :
    TM2ComputableInPolyTime rawHNNGateMatrixTape binaryRationalWord (fun p => gateAtomValue p.factor (g p.gate)) := by
  let F := columnScanOptional_polytime .zero (gateAtomStep g) gateAtomEnd (.inr false)
  let A := machineComposition_polytime F (wordReverse_polytime (.inr false : AtomScanLetter)) (.inr false)
  let B := machineComposition_polytime (wordExpandTwo_polytime constantAtomToken (.inr false))
    (wordExpandTwo_polytime emitAtomToken (.inr false)) (.inr false)
  let G := machineComposition_polytime A B (.inr false)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have he := atomFrame_exact g p
  simp only [atomFrame] at he
  simpa only [Function.comp_def,List.reverse_reverse,he] using G.outputsFun (rawHNNGateMatrixTape p)

private def matrixAtom (idx : Fin 4 × Fin 4 × Bool) (g : Option CircuitAdjacentGate) : HNNGateAtom :=
  let row := scheduledGateCode g idx.1 idx.2.1
  if idx.2.2 then row.2 else row.1

def rawGateMatrixIndices : List (Fin 4 × Fin 4 × Bool) :=
  (List.ofFn fun i : Fin 4 => (List.ofFn fun j : Fin 4 => [(i,j,false),(i,j,true)]).flatten).flatten

def rawHNNGateMatrixWords (p : RawHNNGateMatrixInput) : List BinaryRational :=
  rawGateMatrixIndices.map (fun k =>
    let z := rawScheduledGateMatrix p.factor p.gate k.1 k.2.1
    if k.2.2 then z.im else z.re)

private theorem matrixAtom_exact (p : RawHNNGateMatrixInput) (idx : Fin 4 × Fin 4 × Bool) :
    gateAtomValue p.factor (matrixAtom idx p.gate)=
      (if idx.2.2 then (rawScheduledGateMatrix p.factor p.gate idx.1 idx.2.1).im else
        (rawScheduledGateMatrix p.factor p.gate idx.1 idx.2.1).re) := by
  obtain ⟨i,j,b⟩ := idx
  have h := scheduledGateCode_exact p.factor p.gate i j
  cases b
  · exact congrArg BinaryGaussianRat.re h
  · exact congrArg BinaryGaussianRat.im h

private noncomputable def hnnGateMatrixRows_polytime (idx : List (Fin 4 × Fin 4 × Bool)) :
    TM2ComputableInPolyTime rawHNNGateMatrixTape (fun xs => xs)
      (fun p => encodedRows binaryRationalWord (idx.map (fun i => gateAtomValue p.factor (matrixAtom i p.gate)))) := by
  induction idx with
  | nil =>
    let F := wordFilterMap_polytime (fun _ : RawHNNGateMatrixLetter => (none : Option (Option RationalWordLetter))) none
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [List.filterMap_none,List.map_nil,encodedRows,List.flatMap_nil] using F.outputsFun (rawHNNGateMatrixTape p)
  | cons i is ih =>
    let F := machineMapOutputLetters_polytime (hnnGateAtom_polytime (matrixAtom i)) some (.inr false) none
    let J := wordAppendOne_polytime (none : Option RationalWordLetter)
    let A : TM2ComputableInPolyTime (fun q => (binaryRationalWord q).map some) (fun xs => xs)
        (fun q => (binaryRationalWord q).map some++[none]) :=
      {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,
        outputsFun:=fun q => J.outputsFun ((binaryRationalWord q).map some)}
    let G := machineComposition_polytime F A none
    let H := machineCollect_polytime G ih (.inl none) none
    refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
    intro p
    simpa only [Function.comp_def,encodedRows,List.map_cons,List.flatMap_cons] using H.outputsFun p

/-- Generate all 32 rational entries of a scheduled gate matrix, including
the identity entries and the complex phases. -/
noncomputable def rawHNNGateMatrix_polytime :
    TM2ComputableInPolyTime rawHNNGateMatrixTape (encodedRows binaryRationalWord) rawHNNGateMatrixWords := by
  let F := hnnGateMatrixRows_polytime rawGateMatrixIndices
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [matrixAtom_exact,rawHNNGateMatrixWords] using F.outputsFun p

theorem rawHNNGateMatrixWords_canonical (p : RawHNNGateMatrixInput) (hp : p.factor.Canonical)
    (q : BinaryRational) (hq : q ∈ rawHNNGateMatrixWords p) : q.Canonical := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  rw [← matrixAtom_exact p i]
  cases matrixAtom i p.gate with
  | zero | one => exact binaryEncodeRational_canonical _
  | factor => exact hp
  | negativeFactor => exact p.factor.negate_canonical hp

private theorem rawGateMatrixIndices_mem (i j : Fin 4) (b : Bool) : (i,j,b) ∈ rawGateMatrixIndices := by
  apply List.mem_flatten.mpr
  refine ⟨(List.ofFn fun k : Fin 4 => [(i,k,false),(i,k,true)]).flatten,List.mem_ofFn.mpr ⟨i,rfl⟩,?_⟩
  apply List.mem_flatten.mpr
  refine ⟨[(i,j,false),(i,j,true)],List.mem_ofFn.mpr ⟨j,rfl⟩,?_⟩
  cases b <;> simp

def hnnGateWordIndex (i j : Fin 4) (b : Bool) : ℕ := rawGateMatrixIndices.idxOf (i,j,b)

theorem rawHNNGateMatrixWords_at (p : RawHNNGateMatrixInput) (i j : Fin 4) (b : Bool) :
    (rawHNNGateMatrixWords p)[hnnGateWordIndex i j b]?=
      some (if b then (rawScheduledGateMatrix p.factor p.gate i j).im else
        (rawScheduledGateMatrix p.factor p.gate i j).re) := by
  rw [rawHNNGateMatrixWords,List.getElem?_map,hnnGateWordIndex,List.getElem?_idxOf (rawGateMatrixIndices_mem i j b)]
  rfl

end QMA1D
