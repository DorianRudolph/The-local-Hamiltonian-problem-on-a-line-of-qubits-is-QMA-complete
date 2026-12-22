import QMA1D.TuringMachineUniform
import QMA1D.RationalOperandEncoding
import QMA1D.RationalOperandUnaryEncoding
import QMA1D.RationalRegisterTape
import QMA1D.RationalRegisterProgram

/-! Read two addressed rational registers, run a verified binary operation,
and write the result back to its addressed register. -/

namespace QMA1D

open Turing

inductive RationalRegisterRole
  | left | right | test | destination
  deriving DecidableEq

instance : Fintype RationalRegisterRole :=
  ⟨{.left,.right,.test,.destination},by intro k; cases k <;> decide⟩

abbrev RationalRegisterBinaryLetter := RationalRegisterRole ⊕ RegisterCell RationalWordLetter

structure RationalBinaryRegisterCommand (r : ℕ) where
  destination : Fin r
  left : Fin r
  right : Fin r
  test : Fin r
  registers : Fin r → BinaryRational
  leftPositive : 0<binaryValueLE (registers left).denominator
  rightPositive : 0<binaryValueLE (registers right).denominator

def rationalBinaryRegisterInput {r : ℕ} (p : RationalBinaryRegisterCommand r) :
    List RationalRegisterBinaryLetter :=
  List.replicate p.left.val (.inl .left)++
    List.replicate p.right.val (.inl .right)++
    List.replicate p.test.val (.inl .test)++
    List.replicate p.destination.val (.inl .destination)++
    (rationalRegisterTape p.registers).map Sum.inr

private def pickAddress (role : RationalRegisterRole) (a : RationalRegisterBinaryLetter) :
    Option (RegisterCell RationalWordLetter) :=
  match a with
  | .inl x => if x=role then some none else none
  | .inr x => some x

private theorem filterMap_replicate_const {A B : Type} (f : A → Option B) (a : A) (n : ℕ) :
    (List.replicate n a).filterMap f=
      if let some b := f a then List.replicate n b else [] := by
  induction n with
  | zero => cases f a <;> rfl
  | succ n ih => cases h : f a <;> simp [List.replicate_succ,List.filterMap_cons,h,ih]

private theorem pickLeft_exact {r : ℕ} (p : RationalBinaryRegisterCommand r) :
    (rationalBinaryRegisterInput p).filterMap (pickAddress .left)=
      rationalRegisterReadInput (p.left,p.registers) := by
  simp only [rationalBinaryRegisterInput,List.filterMap_append,filterMap_replicate_const,pickAddress,ite_true,
    show RationalRegisterRole.right ≠ .left by decide,show RationalRegisterRole.destination ≠ .left by decide,
    show RationalRegisterRole.test ≠ .left by decide,
    ite_false,List.append_nil,List.nil_append,List.filterMap_map,Function.comp_def,rationalRegisterReadInput,
    registerReadInput,rationalRegisterTape]
  have h : (registerRows (rationalRegisterWords p.registers)).filterMap some=
      registerRows (rationalRegisterWords p.registers) := by simp
  rw [h]

private theorem pickRight_exact {r : ℕ} (p : RationalBinaryRegisterCommand r) :
    (rationalBinaryRegisterInput p).filterMap (pickAddress .right)=
      rationalRegisterReadInput (p.right,p.registers) := by
  simp only [rationalBinaryRegisterInput,List.filterMap_append,filterMap_replicate_const,pickAddress,ite_true,
    show RationalRegisterRole.left ≠ .right by decide,show RationalRegisterRole.destination ≠ .right by decide,
    show RationalRegisterRole.test ≠ .right by decide,
    ite_false,List.append_nil,List.nil_append,List.filterMap_map,Function.comp_def,rationalRegisterReadInput,
    registerReadInput,rationalRegisterTape]
  have h : (registerRows (rationalRegisterWords p.registers)).filterMap some=
      registerRows (rationalRegisterWords p.registers) := by simp
  rw [h]

private theorem pickDestination_exact {r : ℕ} (p : RationalBinaryRegisterCommand r) :
    (rationalBinaryRegisterInput p).filterMap (pickAddress .destination)=
      List.replicate p.destination.val none++rationalRegisterTape p.registers := by
  simp only [rationalBinaryRegisterInput,List.filterMap_append,filterMap_replicate_const,pickAddress,ite_true,
    show RationalRegisterRole.left ≠ .destination by decide,show RationalRegisterRole.right ≠ .destination by decide,
    show RationalRegisterRole.test ≠ .destination by decide,
    ite_false,List.append_nil,List.nil_append,List.filterMap_map,Function.comp_def]
  have h : (rationalRegisterTape p.registers).filterMap some=rationalRegisterTape p.registers := by simp
  rw [h]

private theorem pickTest_exact {r : ℕ} (p : RationalBinaryRegisterCommand r) :
    (rationalBinaryRegisterInput p).filterMap (pickAddress .test)=
      rationalRegisterReadInput (p.test,p.registers) := by
  simp only [rationalBinaryRegisterInput,List.filterMap_append,filterMap_replicate_const,pickAddress,ite_true,
    show RationalRegisterRole.left ≠ .test by decide,show RationalRegisterRole.right ≠ .test by decide,
    show RationalRegisterRole.destination ≠ .test by decide,
    ite_false,List.append_nil,List.nil_append,List.filterMap_map,Function.comp_def,rationalRegisterReadInput,
    registerReadInput,rationalRegisterTape]
  have h : (registerRows (rationalRegisterWords p.registers)).filterMap some=
      registerRows (rationalRegisterWords p.registers) := by simp
  rw [h]

private noncomputable def readLeft_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) binaryRationalWord (fun p => p.registers p.left) := by
  let F := wordFilterMap_polytime (pickAddress .left) (some none)
  let G : TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) rationalRegisterReadInput
      (fun p => (p.left,p.registers)) := by
    refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
    intro p
    have h := F.outputsFun (rationalBinaryRegisterInput p)
    simpa only [pickLeft_exact] using h
  let H := machineComposition_polytime G (rationalRegisterRead_polytime r) (some none)
  exact H

private noncomputable def readRight_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) binaryRationalWord (fun p => p.registers p.right) := by
  let F := wordFilterMap_polytime (pickAddress .right) (some none)
  let G : TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) rationalRegisterReadInput
      (fun p => (p.right,p.registers)) := by
    refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
    intro p
    have h := F.outputsFun (rationalBinaryRegisterInput p)
    simpa only [pickRight_exact] using h
  let H := machineComposition_polytime G (rationalRegisterRead_polytime r) (some none)
  exact H

private noncomputable def readTest_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) binaryRationalWord (fun p => p.registers p.test) := by
  let F := wordFilterMap_polytime (pickAddress .test) (some none)
  let G : TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) rationalRegisterReadInput
      (fun p => (p.test,p.registers)) := by
    refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
    intro p
    have h := F.outputsFun (rationalBinaryRegisterInput p)
    simpa only [pickTest_exact] using h
  let H := machineComposition_polytime G (rationalRegisterRead_polytime r) (some none)
  exact H

private def readOperandPair {r : ℕ} (p : RationalBinaryRegisterCommand r) : PositiveRationalOperands :=
  ⟨(p.registers p.left,p.registers p.right),p.leftPositive,p.rightPositive⟩

private noncomputable def readOperands_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r))
      (fun p : PositiveRationalOperands => rationalOperandWords p.val.1 p.val.2) readOperandPair := by
  let F := machineEncodedFanout_polytime (readLeft_polytime r) (readRight_polytime r)
    (.inr (some none)) (.inr false) (.inr false)
  exact {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=F.outputsFun}

private def writePart (a : RationalRegisterBinaryLetter) : Option (RegisterWriteCell RationalWordLetter) :=
  (pickAddress .destination a).map Sum.inr

private def prepareReplacement (xs : List RationalWordLetter) : List (RegisterWriteCell RationalWordLetter) :=
  xs.reverse.map (fun x => .inl (some x))++[.inl none]

private noncomputable def prepareReplacement_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalWordLetter => xs)
      (fun ys : List (RegisterWriteCell RationalWordLetter) => ys) prepareReplacement := by
  let A := wordReverse_polytime (.inr false : RationalWordLetter)
  let B := wordFilterMap_polytime (fun a : RationalWordLetter => some (Sum.inl (some a) : RegisterWriteCell RationalWordLetter))
    (Sum.inl none)
  let C := machineComposition_polytime A B (Sum.inr false)
  let D := machineComposition_polytime C (wordAppendOne_polytime (Sum.inl none : RegisterWriteCell RationalWordLetter))
    (Sum.inl none)
  refine {tm:=D.tm,inputAlphabet:=D.inputAlphabet,outputAlphabet:=D.outputAlphabet,time:=D.time,outputsFun:=?_}
  intro xs
  simpa only [Function.comp_def,List.filterMap_eq_map',prepareReplacement] using D.outputsFun xs

private def writeFrame (xs : List (RationalRegisterBinaryLetter ⊕ RationalWordLetter)) :
    List (RegisterWriteCell RationalWordLetter) :=
  let ys := xs.map Sum.swap
  prepareReplacement (taggedLeft ys)++(taggedRight ys).filterMap writePart

private noncomputable def writeFrame_polytime :
    TM2ComputableInPolyTime (fun xs : List (RationalRegisterBinaryLetter ⊕ RationalWordLetter) => xs)
      (fun ys : List (RegisterWriteCell RationalWordLetter) => ys) writeFrame := by
  let a := (Sum.inr false : RationalWordLetter)
  let b := (Sum.inr (some none) : RationalRegisterBinaryLetter)
  let c := (Sum.inl none : RegisterWriteCell RationalWordLetter)
  let A := wordFilterMap_polytime (fun x : RationalRegisterBinaryLetter ⊕ RationalWordLetter => some x.swap)
    (Sum.inl a : RationalWordLetter ⊕ RationalRegisterBinaryLetter)
  let B := machineTaggedMap_polytime prepareReplacement_polytime (wordFilterMap_polytime writePart c) a b c c
  let C := machineComposition_polytime A B (.inl a)
  let D := wordFilterMap_polytime (Sum.elim some some) c
  let F := machineComposition_polytime C D (.inl c)
  refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
  intro xs
  have h := F.outputsFun xs
  have hf (w : List (RegisterWriteCell RationalWordLetter)) : w.filterMap (fun x => some x)=w := by simp
  simpa only [Function.comp_def,List.filterMap_eq_map',writeFrame,List.filterMap_append,List.filterMap_map,
    Sum.elim_inl,Sum.elim_inr,hf] using h

private theorem writeFrame_exact {r : ℕ} (p : RationalBinaryRegisterCommand r) (x : BinaryRational) :
    writeFrame ((rationalBinaryRegisterInput p).map Sum.inl++(binaryRationalWord x).map Sum.inr)=
      rationalRegisterWriteInput (p.destination,p.registers,x) := by
  have ha : taggedLeft (((rationalBinaryRegisterInput p).map Sum.inl++(binaryRationalWord x).map Sum.inr).map Sum.swap)=
      binaryRationalWord x := by
    simp only [List.map_append,List.map_map,Function.comp_def,Sum.swap_inl,Sum.swap_inr,taggedLeft,
      List.filterMap_append,List.filterMap_map,Sum.elim_inl,Sum.elim_inr,List.filterMap_none,List.nil_append]
    simp
  have hb : taggedRight (((rationalBinaryRegisterInput p).map Sum.inl++(binaryRationalWord x).map Sum.inr).map Sum.swap)=
      rationalBinaryRegisterInput p := by
    simp only [List.map_append,List.map_map,Function.comp_def,Sum.swap_inl,Sum.swap_inr,taggedRight,
      List.filterMap_append,List.filterMap_map,Sum.elim_inl,Sum.elim_inr,List.filterMap_none,List.append_nil]
    simp
  have hc : (rationalBinaryRegisterInput p).filterMap writePart=
      (List.replicate p.destination.val none++rationalRegisterTape p.registers).map Sum.inr := by
    rw [← pickDestination_exact p,List.map_filterMap]
    rfl
  rw [writeFrame,ha,hb,hc]
  simp only [prepareReplacement,rationalRegisterWriteInput,registerWriteInput,List.map_append,List.map_replicate,
    List.append_assoc,List.singleton_append,rationalRegisterTape]
  rfl

private noncomputable def rationalComputedRegister_polytime (r : ℕ)
    {result : RationalBinaryRegisterCommand r → BinaryRational}
    (A : TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) binaryRationalWord result) :
    TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) rationalRegisterTape
      (fun p => Function.update p.registers p.destination (result p)) := by
  let B := machineKeepInput_polytime A (.inr (some none)) (.inr false)
  let C := machineComposition_polytime B writeFrame_polytime (.inr (.inr false))
  let D : TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) rationalRegisterWriteInput
      (fun p => (p.destination,p.registers,result p)) := by
    refine {tm:=C.tm,inputAlphabet:=C.inputAlphabet,outputAlphabet:=C.outputAlphabet,time:=C.time,outputsFun:=?_}
    intro p
    have h := C.outputsFun p
    simpa only [Function.comp_def,writeFrame_exact] using h
  let E := machineComposition_polytime D (rationalRegisterWrite_polytime r) (Sum.inl none)
  exact E

/-- Uniform in the register count and the three addresses. The machine reads
both operands from the encoded register state and replaces the destination. -/
noncomputable def rationalBinaryRegister_polytime (r : ℕ)
    (op : BinaryRational → BinaryRational → BinaryRational)
    (F : TM2ComputableInPolyTime (fun p : PositiveRationalOperands => rationalOperandWords p.val.1 p.val.2)
      binaryRationalWord (fun p => op p.val.1 p.val.2)) :
    TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) rationalRegisterTape
      (fun p => Function.update p.registers p.destination (op (p.registers p.left) (p.registers p.right))) := by
  let A := machineComposition_polytime (readOperands_polytime r) F (Sum.inl (Sum.inr false))
  exact rationalComputedRegister_polytime r A

noncomputable def rationalRegisterAddInstruction_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) rationalRegisterTape
      (fun p => ((RationalInstruction.add p.destination p.left p.right).runBinary p.registers).1) :=
  rationalBinaryRegister_polytime r (fun x y => (x.add y).1) rationalRegisterAdd_polytime

noncomputable def rationalRegisterMultiplyInstruction_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) rationalRegisterTape
      (fun p => ((RationalInstruction.mul p.destination p.left p.right).runBinary p.registers).1) :=
  rationalBinaryRegister_polytime r (fun x y => (x.multiply y).1) rationalRegisterMultiply_polytime

noncomputable def rationalRegisterNegateInstruction_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) rationalRegisterTape
      (fun p => ((RationalInstruction.neg p.destination p.left).runBinary p.registers).1) := by
  let F := machineComposition_polytime (readLeft_polytime r) binaryRationalNegate_polytime (Sum.inr false)
  exact rationalComputedRegister_polytime r F

noncomputable def rationalRegisterReciprocalInstruction_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) rationalRegisterTape
      (fun p => ((RationalInstruction.inv p.destination p.left).runBinary p.registers).1) := by
  let F := machineComposition_polytime (readLeft_polytime r) rationalRegisterReciprocalWord_polytime (Sum.inr false)
  exact rationalComputedRegister_polytime r F

noncomputable def rationalRegisterFloorInstruction_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) rationalRegisterTape
      (fun p => ((RationalInstruction.floor p.destination p.left).runBinary p.registers).1) := by
  let A := readLeft_polytime r
  let B : TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r))
      (fun q : {q : BinaryRational // 0<binaryValueLE q.denominator} => binaryRationalWord q.val)
      (fun p => ⟨p.registers p.left,p.leftPositive⟩) :=
    {tm:=A.tm,inputAlphabet:=A.inputAlphabet,outputAlphabet:=A.outputAlphabet,time:=A.time,outputsFun:=A.outputsFun}
  let F := machineComposition_polytime B rationalRegisterFloorWord_polytime (Sum.inr false)
  exact rationalComputedRegister_polytime r F

noncomputable def rationalRegisterSelectInstruction_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r)) rationalRegisterTape
      (fun p => ((RationalInstruction.selectNegative p.destination p.test p.left p.right).runBinary p.registers).1) := by
  let a := (Sum.inr (some none) : RationalRegisterBinaryLetter)
  let b := (Sum.inr false : RationalWordLetter)
  let A := machineEncodedFanout_polytime (readLeft_polytime r) (readRight_polytime r) a b b
  let B := machineEncodedFanout_polytime (readTest_polytime r) A a b (.inr b)
  let C : TM2ComputableInPolyTime (rationalBinaryRegisterInput (r := r))
      (fun p : BinaryRational × BinaryRational × BinaryRational => binaryRationalChoiceInput p.1 p.2.1 p.2.2)
      (fun p => (p.registers p.test,p.registers p.left,p.registers p.right)) := by
    refine {tm:=B.tm,inputAlphabet:=B.inputAlphabet,outputAlphabet:=B.outputAlphabet,time:=B.time,outputsFun:=?_}
    intro p
    simpa only [binaryRationalChoiceInput,List.map_append,List.map_map,List.append_assoc,Function.comp_def] using B.outputsFun p
  let F := machineComposition_polytime C binaryRationalSelectNegative_polytime (.inl b)
  exact rationalComputedRegister_polytime r F

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem computedRegisterHardware_congr {r s : ℕ}
    {f : RationalBinaryRegisterCommand r → BinaryRational}
    {g : RationalBinaryRegisterCommand s → BinaryRational}
    {F : TM2ComputableInPolyTime rationalBinaryRegisterInput binaryRationalWord f}
    {G : TM2ComputableInPolyTime rationalBinaryRegisterInput binaryRationalWord g}
    (h : machineHardware F=machineHardware G) :
    machineHardware (rationalComputedRegister_polytime r F)=
      machineHardware (rationalComputedRegister_polytime s G) := by
  unfold rationalComputedRegister_polytime
  apply compositionHardware_congr
  · apply compositionHardware_congr
    · exact keepInputHardware_congr h _ _
    · rfl
  · rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem rationalRegisterSelectHardware_uniform (r s : ℕ) :
    machineHardware (rationalRegisterSelectInstruction_polytime r)=
      machineHardware (rationalRegisterSelectInstruction_polytime s) := by
  unfold rationalRegisterSelectInstruction_polytime
  apply computedRegisterHardware_congr
  apply compositionHardware_congr
  · apply encodedFanoutHardware_congr
    · rfl
    · apply encodedFanoutHardware_congr <;> rfl
  · rfl

end QMA1D
