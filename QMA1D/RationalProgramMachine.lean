import QMA1D.RationalRegisterInstructionMachine
import QMA1D.TuringMachineIteration

/-! A uniform Turing-machine interpreter for the rational register language.
The program is a sequence of delimited opcode and address records. One call
consumes one record and updates the register tape. -/

namespace QMA1D

open Turing

private abbrev TapeCell := RegisterCell RationalWordLetter
private abbrev RequestToken := RationalRegisterOpcode ⊕ RationalRegisterRole
private abbrev ProgramHeader := Option RequestToken ⊕ Unit
abbrev RationalProgramLetter := ProgramHeader ⊕ TapeCell

structure RationalProgramState (r : ℕ) where
  instructions : List (RationalInstruction (r+1))
  registers : Fin (r+1) → BinaryRational
  width : ℕ
  positive : RationalRegisters.positiveDenominators registers
  fits : RationalRegisters.fitsThrough width instructions registers

private structure OpcodeRequest (r : ℕ) where
  opcode : RationalRegisterOpcode
  destination : Fin r
  left : Fin r
  right : Fin r
  test : Fin r

private def requestOf {r : ℕ} : RationalInstruction r → OpcodeRequest r
  | .add d a b => ⟨.add,d,a,b,a⟩
  | .mul d a b => ⟨.mul,d,a,b,a⟩
  | .neg d a => ⟨.neg,d,a,a,a⟩
  | .inv d a => ⟨.inv,d,a,a,a⟩
  | .floor d a => ⟨.floor,d,a,a,a⟩
  | .selectNegative d test a b => ⟨.selectNegative,d,a,b,test⟩

private def noopRequest (r : ℕ) : OpcodeRequest (r+1) := ⟨.noop,0,0,0,0⟩

private def nextRequest {r : ℕ} (p : RationalProgramState r) : OpcodeRequest (r+1) :=
  (p.instructions.head?.map requestOf).getD (noopRequest r)

private def asCommand {r : ℕ} (p : RationalProgramState r) (q : OpcodeRequest (r+1)) :
    RationalBinaryRegisterCommand (r+1) :=
  ⟨q.destination,q.left,q.right,q.test,p.registers,p.positive q.left,p.positive q.right⟩

private def requestPayload {r : ℕ} (q : OpcodeRequest r) : List RequestToken :=
  .inl q.opcode::(List.replicate q.left.val (.inr .left)++
    List.replicate q.right.val (.inr .right)++List.replicate q.test.val (.inr .test)++
    List.replicate q.destination.val (.inr .destination))

private def tokenCell (a : RequestToken) : RationalProgramLetter := .inl (.inl (some a))
private def endRecord : RationalProgramLetter := .inl (.inl none)
private def widthCell : RationalProgramLetter := .inl (.inr ())

private def requestWord {r : ℕ} (q : OpcodeRequest r) : List RationalProgramLetter :=
  (requestPayload q).map tokenCell++[endRecord]

private def programHeaders {r : ℕ} (L : List (RationalInstruction (r+1))) : List RationalProgramLetter :=
  L.flatMap (fun i => requestWord (requestOf i))++requestWord (noopRequest r)

def rationalProgramWord {r : ℕ} (p : RationalProgramState r) : List RationalProgramLetter :=
  List.replicate p.width widthCell++programHeaders p.instructions++(rationalRegisterTape p.registers).map Sum.inr

private def programRegisterStep {r : ℕ} (L : List (RationalInstruction r))
    (s : Fin r → BinaryRational) : Fin r → BinaryRational :=
  match L with
  | [] => s
  | i::_ => (i.runBinary s).1

def rationalProgramNext {r : ℕ} (p : RationalProgramState r) : RationalProgramState r where
  instructions := p.instructions.tail
  registers := programRegisterStep p.instructions p.registers
  width := p.width
  positive := by
    cases h : p.instructions with
    | nil => exact p.positive
    | cons i is => exact (i.runBinary_exact p.registers p.positive).1
  fits := by
    have H := p.fits
    cases h : p.instructions with
    | nil => rw [h] at H; exact H
    | cons i is => rw [h] at H; exact H.2

private theorem next_registers_exact {r : ℕ} (p : RationalProgramState r) :
    let q := nextRequest p
    (rationalProgramNext p).registers=rationalRegisterExecute (asCommand p q) q.opcode := by
  intro q
  cases h : p.instructions with
  | nil => simp only [rationalProgramNext,programRegisterStep,h,q,nextRequest,List.head?_nil,Option.map_none,Option.getD,
      noopRequest,rationalRegisterExecute,instantiateRationalOpcode,asCommand]
  | cons i is =>
    cases i <;> simp only [rationalProgramNext,programRegisterStep,h,q,nextRequest,List.head?_cons,Option.map_some,Option.getD,
      requestOf,rationalRegisterExecute,instantiateRationalOpcode,asCommand]

private def instructionToken : RequestToken → RationalInstructionLetter
  | .inl op => .inl op
  | .inr tag => .inr (.inl tag)

private def readFrameStep (active : Bool) (x : RationalProgramLetter) :
    Bool × Option RationalInstructionLetter :=
  match x with
  | .inl (.inl (some a)) => (active,if active then some (instructionToken a) else none)
  | .inl (.inl none) => (false,none)
  | .inl (.inr _) => (active,none)
  | .inr cell => (active,some (.inr (.inr cell)))

private def readProgramFrame (xs : List RationalProgramLetter) : List RationalInstructionLetter :=
  columnScan readFrameStep (fun _ => []) true xs

private noncomputable def readProgramFrame_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalProgramLetter => xs)
      (fun ys : List RationalInstructionLetter => ys) readProgramFrame := by
  let F := columnScanOptional_polytime true readFrameStep (fun _ => none) (.inl .noop)
  let G := machineComposition_polytime F (wordReverse_polytime (.inl .noop : RationalInstructionLetter)) (.inl .noop)
  have he : List.reverse ∘ (fun xs => (readProgramFrame xs).reverse)=readProgramFrame := by
    funext xs
    exact List.reverse_reverse _
  exact he ▸ G

private theorem readFrame_width (w : ℕ) (xs : List RationalProgramLetter) :
    readProgramFrame (List.replicate w widthCell++xs)=readProgramFrame xs := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [readProgramFrame,List.replicate_succ,List.cons_append,columnScan,widthCell,readFrameStep,Option.toList,
      List.nil_append] at ih ⊢
    exact ih

private theorem readFrame_payload (ts : List RequestToken) (xs : List RationalProgramLetter) :
    columnScan readFrameStep (fun _ => []) true (ts.map tokenCell++xs)=
      ts.map instructionToken++columnScan readFrameStep (fun _ => []) true xs := by
  induction ts with
  | nil => rfl
  | cons a ts ih => simp only [List.map_cons,List.cons_append,columnScan,tokenCell,readFrameStep,ite_true,
      Option.toList,List.nil_append,ih]

private theorem readFrame_after (cs : List RationalProgramLetter) (xs : List TapeCell)
    (h : ∀ a∈cs, ∃ t : ProgramHeader, a=.inl t) :
    columnScan readFrameStep (fun _ => []) false (cs++xs.map Sum.inr)=
      xs.map (fun cell => .inr (.inr cell)) := by
  induction cs with
  | nil =>
    simp only [List.nil_append]
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons,columnScan,readFrameStep,Option.toList,List.singleton_append,ih]
  | cons a cs ih =>
    obtain ⟨t,rfl⟩ := h a (List.mem_cons_self ..)
    have hCs : ∀ a∈cs, ∃ t : ProgramHeader, a=.inl t := fun a ha => h a (List.mem_cons_of_mem _ ha)
    obtain x|x := t
    · cases x <;>
        simpa only [List.cons_append,columnScan,readFrameStep,Bool.false_eq_true,ite_false,Option.toList,List.nil_append]
          using ih hCs
    · simpa only [List.cons_append,columnScan,readFrameStep,Option.toList,List.nil_append] using ih hCs

private theorem requestWord_header {r : ℕ} (p : RationalProgramState r) :
    ∃ tail, programHeaders p.instructions=requestWord (nextRequest p)++tail ∧
      (∀ a∈tail, ∃ t : ProgramHeader, a=.inl t) := by
  have hRecord {n : ℕ} (q : OpcodeRequest n) :
      ∀ a∈requestWord q, ∃ t : ProgramHeader, a=.inl t := by
    intro a ha
    rw [requestWord,List.mem_append] at ha
    rcases ha with ha|ha
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨.inl (some x),rfl⟩
    · rw [List.mem_singleton] at ha
      exact ⟨.inl none,ha⟩
  cases h : p.instructions with
  | nil =>
    refine ⟨[],?_,by simp⟩
    simp only [programHeaders,h,nextRequest,List.head?_nil,Option.map_none,Option.getD,List.flatMap_nil,
      List.nil_append,List.append_nil]
  | cons i is =>
    refine ⟨programHeaders is,?_,?_⟩
    · simp only [programHeaders,h,nextRequest,List.head?_cons,Option.map_some,Option.getD,List.flatMap_cons,
        List.append_assoc]
    · intro a ha
      rw [programHeaders,List.mem_append] at ha
      rcases ha with ha|ha
      · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ha
        exact hRecord (requestOf j) a hj
      · exact hRecord (noopRequest r) a ha

private theorem readProgramFrame_exact {r : ℕ} (p : RationalProgramState r) :
    readProgramFrame (rationalProgramWord p)=
      rationalRegisterInstructionInput ((nextRequest p).opcode,asCommand p (nextRequest p)) := by
  obtain ⟨tail,ht,hsep⟩ := requestWord_header p
  unfold rationalProgramWord
  rw [List.append_assoc,readFrame_width,ht]
  simp only [requestWord,List.append_assoc]
  unfold readProgramFrame
  rw [readFrame_payload]
  simp only [List.singleton_append,columnScan,readFrameStep,endRecord,Option.toList,List.nil_append]
  rw [readFrame_after _ _ hsep]
  simp only [rationalRegisterInstructionInput,rationalBinaryRegisterInput,asCommand,requestPayload,List.map_cons,
    List.map_append,List.map_replicate,List.map_map,Function.comp_def,instructionToken,List.cons_append,List.append_assoc]


private def nextFrameStep (keep : Bool) (x : RationalProgramLetter ⊕ TapeCell) :
    Bool × Option RationalProgramLetter :=
  match x with
  | .inl (.inl (.inr u)) => (keep,some (.inl (.inr u)))
  | .inl (.inl (.inl (some (.inl .noop)))) => (true,some (tokenCell (.inl .noop)))
  | .inl (.inl (.inl (some a))) => (keep,if keep then some (tokenCell a) else none)
  | .inl (.inl (.inl none)) => (true,if keep then some endRecord else none)
  | .inl (.inr _) => (keep,none)
  | .inr c => (keep,some (.inr c))

private def nextProgramFrame (xs : List (RationalProgramLetter ⊕ TapeCell)) : List RationalProgramLetter :=
  columnScan nextFrameStep (fun _ => []) false xs

private noncomputable def nextProgramFrame_polytime :
    TM2ComputableInPolyTime (fun xs : List (RationalProgramLetter ⊕ TapeCell) => xs)
      (fun ys : List RationalProgramLetter => ys) nextProgramFrame := by
  let F := columnScanOptional_polytime false nextFrameStep (fun _ => none) widthCell
  let G := machineComposition_polytime F (wordReverse_polytime widthCell) widthCell
  have he : List.reverse ∘ (fun xs => (nextProgramFrame xs).reverse)=nextProgramFrame := by
    funext xs
    exact List.reverse_reverse _
  exact he ▸ G

private theorem nextFrame_width (w : ℕ) (xs : List (RationalProgramLetter ⊕ TapeCell)) :
    columnScan nextFrameStep (fun _ => []) false
      ((List.replicate w widthCell).map Sum.inl++xs)=
      List.replicate w widthCell++columnScan nextFrameStep (fun _ => []) false xs := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have h : nextFrameStep false (.inl widthCell)=(false,some widthCell) := rfl
    simp only [List.replicate_succ,List.map_cons,List.cons_append,columnScan,h,Option.toList,List.nil_append,ih]

private theorem nextFrame_skip_roles (tags : List RationalRegisterRole) (xs : List (RationalProgramLetter ⊕ TapeCell)) :
    columnScan nextFrameStep (fun _ => []) false (tags.map (fun k => .inl (tokenCell (.inr k)))++xs)=
      columnScan nextFrameStep (fun _ => []) false xs := by
  induction tags with
  | nil => rfl
  | cons a xs ih =>
    have h : nextFrameStep false (.inl (tokenCell (.inr a)))=(false,none) := rfl
    simp only [List.map_cons,List.cons_append,columnScan,h,Option.toList,List.nil_append,ih]

private theorem nextFrame_skip_request {r : ℕ} (q : OpcodeRequest r) (h : q.opcode≠.noop)
    (xs : List (RationalProgramLetter ⊕ TapeCell)) :
    columnScan nextFrameStep (fun _ => []) false ((requestWord q).map Sum.inl++xs)=
      columnScan nextFrameStep (fun _ => []) true xs := by
  have he : nextFrameStep false (.inl (tokenCell (.inl q.opcode)))=(false,none) := by
    cases hm : q.opcode <;> first | exact (h hm).elim | rfl
  let roles := List.replicate q.left.val RationalRegisterRole.left++
    List.replicate q.right.val .right++List.replicate q.test.val .test++
    List.replicate q.destination.val .destination
  have hReq : (requestWord q).map (Sum.inl : RationalProgramLetter → RationalProgramLetter ⊕ TapeCell)=
      Sum.inl (tokenCell (.inl q.opcode))::(roles.map (fun a => .inl (tokenCell (.inr a)))++[.inl endRecord]) := by
    simp only [requestWord,requestPayload,List.map_append,List.map_cons,List.map_replicate,
      roles,List.map_nil,List.cons_append,List.append_assoc]
  rw [hReq]
  simp only [List.cons_append,columnScan,he,Option.toList,List.nil_append,List.append_assoc]
  rw [nextFrame_skip_roles]
  rfl

private theorem programHeaders_only {r : ℕ} (L : List (RationalInstruction (r+1))) :
    ∀ a∈programHeaders L, ∃ t : ProgramHeader, a=.inl t := by
  have hRequest {n : ℕ} (q : OpcodeRequest n) :
      ∀ a∈requestWord q, ∃ t : ProgramHeader, a=.inl t := by
    intro a ha
    rw [requestWord,List.mem_append] at ha
    rcases ha with ha|ha
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      exact ⟨.inl (some x),rfl⟩
    · exact ⟨.inl none,List.mem_singleton.mp ha⟩
  intro a ha
  rw [programHeaders,List.mem_append] at ha
  rcases ha with ha|ha
  · obtain ⟨q,_,hq⟩ := List.mem_flatMap.mp ha
    exact hRequest (requestOf q) a hq
  · exact hRequest (noopRequest r) a ha

private theorem nextFrame_copy (cs : List RationalProgramLetter)
    (xs : List (RationalProgramLetter ⊕ TapeCell)) (h : ∀ a∈cs, ∃ t : ProgramHeader, a=.inl t) :
    columnScan nextFrameStep (fun _ => []) true (cs.map Sum.inl++xs)=
      cs++columnScan nextFrameStep (fun _ => []) true xs := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    obtain ⟨t,rfl⟩ := h a (List.mem_cons_self ..)
    have ht : nextFrameStep true (.inl (.inl t))=(true,some (.inl t)) := by
      rcases t with a|u
      · rcases a with (_|a)
        · rfl
        · rcases a with a|a
          · cases a <;> rfl
          · rfl
      · rfl
    simp only [List.map_cons,List.cons_append,columnScan,ht,Option.toList,List.nil_append,
      ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]

private theorem nextFrame_registers (xs ys : List TapeCell) :
    columnScan nextFrameStep (fun _ => []) true
      (xs.map (fun a => .inl (.inr a))++ys.map Sum.inr)=ys.map Sum.inr := by
  induction xs with
  | nil =>
    simp only [List.map_nil,List.nil_append]
    induction ys with
    | nil => rfl
    | cons a ys ih => simp only [List.map_cons,columnScan,nextFrameStep,Option.toList,List.singleton_append,ih]
  | cons a xs ih => simp only [List.map_cons,List.cons_append,columnScan,nextFrameStep,Option.toList,List.nil_append,ih]

private theorem nextProgramFrame_exact {r : ℕ} (p : RationalProgramState r) (ys : List TapeCell) :
    nextProgramFrame ((rationalProgramWord p).map Sum.inl++ys.map Sum.inr)=
      List.replicate p.width widthCell++programHeaders (rationalProgramNext p).instructions++ys.map Sum.inr := by
  simp only [nextProgramFrame,rationalProgramWord,List.map_append,List.map_map,Function.comp_def,List.append_assoc]
  rw [nextFrame_width]
  cases h : p.instructions with
  | nil =>
    simp only [programHeaders,List.flatMap_nil,List.nil_append]
    have hn : requestWord (noopRequest r)=[tokenCell (.inl .noop),endRecord] := rfl
    rw [hn]
    simp only [List.map_cons,List.map_nil,List.cons_append,List.nil_append,columnScan,nextFrameStep,
      tokenCell,endRecord,ite_true,Option.toList]
    rw [nextFrame_registers]
    simp only [rationalProgramNext,h,List.tail_nil,programHeaders,List.flatMap_nil,List.nil_append,hn,List.cons_append]
  | cons i is =>
    have hn : (requestOf i).opcode≠.noop := by cases i <;> intro he <;> cases he
    have hc : programHeaders (i::is)=requestWord (requestOf i)++programHeaders is := by
      simp only [programHeaders,List.flatMap_cons,List.append_assoc]
    rw [hc]
    simp only [List.map_append,List.append_assoc]
    rw [nextFrame_skip_request _ hn,nextFrame_copy _ _ (programHeaders_only is),nextFrame_registers]
    simp only [rationalProgramNext,h,List.tail_cons]

/-- A verified interpreter step removes one instruction record and produces the
same register update as the binary evaluator. -/
noncomputable def rationalProgramNext_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalProgramWord (r := r)) rationalProgramWord rationalProgramNext := by
  let X := readProgramFrame_polytime
  let A : TM2ComputableInPolyTime (rationalProgramWord (r := r)) rationalRegisterInstructionInput
      (fun p => ((nextRequest p).opcode,asCommand p (nextRequest p))) := by
    refine {tm:=X.tm,inputAlphabet:=X.inputAlphabet,outputAlphabet:=X.outputAlphabet,time:=X.time,outputsFun:=?_}
    intro p
    simpa only [readProgramFrame_exact] using X.outputsFun (rationalProgramWord p)
  let B := machineComposition_polytime A (rationalRegisterInstruction_polytime (r+1)) (Sum.inl .noop)
  let C := machineKeepInput_polytime B widthCell (some none)
  let D := machineComposition_polytime C nextProgramFrame_polytime (.inl widthCell)
  refine {tm:=D.tm,inputAlphabet:=D.inputAlphabet,outputAlphabet:=D.outputAlphabet,time:=D.time,outputsFun:=?_}
  intro p
  have hh := D.outputsFun p
  have h := next_registers_exact p
  simp only [Function.comp_def,← h] at hh
  rw [nextProgramFrame_exact] at hh
  simpa only [rationalProgramWord,rationalProgramNext] using hh


private theorem registerRows_length_lower {α : Type} (xs : List (List α)) :
    xs.length≤(registerRows xs).length := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    simp only [List.length_cons,registerRows,List.flatMap_cons,registerRow,List.length_append,
      List.length_map,List.length_singleton] at ih ⊢
    omega

private theorem registerRows_length_upper {α : Type} (w : ℕ) (xs : List (List α))
    (h : ∀ a∈xs, a.length≤w) : (registerRows xs).length≤xs.length*(w+1) := by
  induction xs with
  | nil => simp [registerRows]
  | cons a xs ih =>
    have ha := h a (List.mem_cons_self ..)
    have hb := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    change (registerRow a++registerRows xs).length≤(xs.length+1)*(w+1)
    rw [List.length_append,Nat.add_mul,one_mul]
    simp only [registerRow,List.length_append,List.length_map,List.length_singleton]
    omega

private theorem programTape_length_lower {r : ℕ} (p : RationalProgramState r) :
    r+1≤(rationalRegisterTape p.registers).length := by
  simpa only [rationalRegisterTape,rationalRegisterWords,List.length_ofFn] using
    registerRows_length_lower (rationalRegisterWords p.registers)

private theorem programTape_length_upper {r : ℕ} (p : RationalProgramState r) :
    (rationalRegisterTape p.registers).length≤(r+1)*(2*p.width+2) := by
  have hf : RationalRegisters.fits p.width p.registers := by
    have h := p.fits
    cases hc : p.instructions with
    | nil => rwa [hc] at h
    | cons i is =>
      rw [hc] at h
      exact h.1
  have hw : ∀ a∈rationalRegisterWords p.registers, a.length≤2*p.width+1 := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    obtain ⟨hn,hd⟩ := hf i
    simp only [binaryRationalWord,List.length_cons,List.length_append,List.length_map]
    omega
  have h := registerRows_length_upper (2*p.width+1) (rationalRegisterWords p.registers) hw
  simpa only [rationalRegisterTape,rationalRegisterWords,List.length_ofFn] using h

private theorem programNext_width {r : ℕ} (p : RationalProgramState r) :
    (rationalProgramNext p).width=p.width := by
  rfl

private theorem programNext_header_length {r : ℕ} (p : RationalProgramState r) :
    (programHeaders (rationalProgramNext p).instructions).length≤(programHeaders p.instructions).length := by
  cases h : p.instructions with
  | nil => simp only [rationalProgramNext,h,List.tail_nil,le_refl]
  | cons i is =>
    simp only [rationalProgramNext,h,List.tail_cons,programHeaders,List.flatMap_cons,List.length_append]
    omega

private theorem programIterate_width {r : ℕ} (p : RationalProgramState r) (j : ℕ) :
    (((rationalProgramNext^[j]) p).width)=p.width := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply,ih,programNext_width]

private theorem programIterate_header_length {r : ℕ} (p : RationalProgramState r) (j : ℕ) :
    (programHeaders ((rationalProgramNext^[j]) p).instructions).length≤(programHeaders p.instructions).length := by
  induction j generalizing p with
  | zero => exact le_rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    exact (ih _).trans (programNext_header_length p)

private theorem programIterate_word_length {r : ℕ} (p : RationalProgramState r) (j : ℕ) :
    (rationalProgramWord ((rationalProgramNext^[j]) p)).length ≤
      (4*(Polynomial.X+1)^2 : Polynomial ℕ).eval (p.instructions.length+(rationalProgramWord p).length) := by
  let q := (rationalProgramNext^[j]) p
  let s := p.instructions.length+(rationalProgramWord p).length
  have hw : q.width=p.width := programIterate_width p j
  have hm : (programHeaders q.instructions).length≤(programHeaders p.instructions).length := programIterate_header_length p j
  have hu := programTape_length_upper q
  rw [hw] at hu
  have hLower := programTape_length_lower p
  have hs : p.width+(programHeaders p.instructions).length+(rationalRegisterTape p.registers).length≤s := by
    unfold s
    simp only [rationalProgramWord,List.length_append,List.length_replicate,List.length_map]
    omega
  have hs₀ : p.width≤s := by omega
  have hs₁ : r+1≤s := by omega
  have hProduct : (r+1)*(2*p.width+2)≤s*(2*s+2) :=
    Nat.mul_le_mul hs₁ (by omega)
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_one,
    Polynomial.eval_ofNat]
  change (rationalProgramWord q).length≤4*(s+1)^2
  simp only [rationalProgramWord,List.length_append,List.length_replicate,List.length_map,hw]
  have hOverall : p.width+(programHeaders q.instructions).length+(rationalRegisterTape q.registers).length≤
      s+s*(2*s+2) := by omega
  exact hOverall.trans (by nlinarith)

private theorem programIterate_registers {r : ℕ} (p : RationalProgramState r) :
    ((rationalProgramNext^[p.instructions.length]) p).registers=
      p.instructions.foldl (fun st i => (i.runBinary st).1) p.registers := by
  generalize he : p.instructions = L
  induction L generalizing p with
  | nil => rfl
  | cons i is ih =>
    let q := rationalProgramNext p
    have hq : q.instructions=is := by simp only [q,rationalProgramNext,he,List.tail_cons]
    have hr : q.registers=(i.runBinary p.registers).1 := by simp only [q,rationalProgramNext,programRegisterStep,he]
    change ((rationalProgramNext^[is.length+1]) p).registers=_
    rw [Function.iterate_succ_apply]
    change ((rationalProgramNext^[is.length]) q).registers=_
    have h := ih q hq
    simpa only [List.foldl_cons,hr] using h

private theorem programRun_fold {r : ℕ} (L : List (RationalInstruction r)) (s : Fin r → BinaryRational) :
    (rationalProgramRunBinary L s).1=L.foldl (fun st i => (i.runBinary st).1) s := by
  have h (c : ℕ) :
      (L.foldl (fun st i => let z := i.runBinary st.1; (z.1,st.2+z.2)) (s,c)).1=
        L.foldl (fun st i => (i.runBinary st).1) s := by
    induction L generalizing s c with
    | nil => rfl
    | cons a L ih => exact ih _ _
  exact h 0

def rationalProgramInput {r : ℕ} (p : RationalProgramState r) : List (Option RationalProgramLetter) :=
  List.replicate p.instructions.length none++(rationalProgramWord p).map some

private theorem requestWord_length_le {r : ℕ} (a : OpcodeRequest (r+1)) :
    (requestWord a).length ≤ 4*r+2 := by
  obtain ⟨op,d,l,u,t⟩ := a
  have hd := d.isLt
  have hl := l.isLt
  have hu := u.isLt
  have ht := t.isLt
  simp only [requestWord,requestPayload,List.length_append,List.length_map,List.length_cons,List.length_replicate,
    List.length_nil]
  omega

private theorem programHeaders_length_le {r : ℕ} (xs : List (RationalInstruction (r+1))) :
    (programHeaders xs).length ≤ xs.length*(4*r+2)+2 := by
  induction xs with
  | nil => simp [programHeaders,requestWord,requestPayload,noopRequest]
  | cons i xs ih =>
    have h := requestWord_length_le (requestOf i)
    simp only [programHeaders,List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

/-- Count the unary address records, width declaration and encoded
registers in the serialized input program. -/
theorem rationalProgramInput_length_le {r : ℕ} (p : RationalProgramState r) :
    (rationalProgramInput p).length ≤
      p.instructions.length*(4*r+3)+p.width+(r+1)*(2*p.width+2)+2 := by
  have hC := programHeaders_length_le p.instructions
  have hR := programTape_length_upper p
  simp only [rationalProgramInput,rationalProgramWord,List.length_append,List.length_map,List.length_replicate]
  rw [show 4*r+3=(4*r+2)+1 by omega,Nat.mul_add,Nat.mul_one]
  omega

private def programTapePart : RationalProgramLetter → Option TapeCell :=
  Sum.elim (fun _ => none) some

private theorem programTapePart_exact {r : ℕ} (p : RationalProgramState r) :
    (rationalProgramWord p).filterMap programTapePart=rationalRegisterTape p.registers := by
  have hw : (List.replicate p.width widthCell).filterMap programTapePart=[] := by
    induction p.width with
    | zero => rfl
    | succ w ih => simpa only [List.replicate_succ,List.filterMap_cons,widthCell,programTapePart,Sum.elim_inl] using ih
  have hcode : (programHeaders p.instructions).filterMap programTapePart=[] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro a ha
    obtain ⟨t,rfl⟩ := programHeaders_only p.instructions a ha
    rfl
  simp only [rationalProgramWord,List.filterMap_append,hw,hcode,List.nil_append]
  simp only [List.filterMap_map,Function.comp_def,programTapePart,Sum.elim_inr]
  simp

/-- Run every instruction in the rational register program, with an explicit
polynomial in the program, register and unary width encodings. -/
noncomputable def rationalProgramRunBinary_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalProgramInput (r := r)) rationalRegisterTape
      (fun p => (rationalProgramRunBinary p.instructions p.registers).1) := by
  let A := machineEncodedIteration_polytime (rationalProgramNext_polytime r) widthCell
    (fun p : RationalProgramState r => p.instructions.length) id (4*(Polynomial.X+1)^2)
    (fun p j _ => programIterate_word_length p j)
  let F := wordFilterMap_polytime programTapePart (some none)
  let B : TM2ComputableInPolyTime (rationalProgramWord (r := r)) rationalRegisterTape
      RationalProgramState.registers := by
    refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [programTapePart_exact] using F.outputsFun (rationalProgramWord p)
  let C := machineComposition_polytime A B widthCell
  refine {tm:=C.tm,inputAlphabet:=C.inputAlphabet,outputAlphabet:=C.outputAlphabet,time:=C.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,id,rationalProgramInput,programIterate_registers,programRun_fold] using C.outputsFun p

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem rationalProgramNextHardware_uniform (r s : ℕ) :
    machineHardware (rationalProgramNext_polytime r)=machineHardware (rationalProgramNext_polytime s) := by
  unfold rationalProgramNext_polytime
  apply compositionHardware_congr
  · apply keepInputHardware_congr
    apply compositionHardware_congr
    · rfl
    · exact rationalRegisterInstructionHardware_uniform (r+1) (s+1)
  · rfl

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem programHardware_uniform (r s : ℕ) :
    machineHardware (rationalProgramRunBinary_polytime r)=machineHardware (rationalProgramRunBinary_polytime s) := by
  unfold rationalProgramRunBinary_polytime
  apply compositionHardware_congr
  · apply encodedIterationHardware_congr
    exact rationalProgramNextHardware_uniform r s
  · rfl

private def programRunTrace
    (F : TM2ComputableAux (Option RationalProgramLetter) TapeCell)
    (input : List (Option RationalProgramLetter)) (output : List TapeCell) (time : ℕ) : Type :=
  TM2OutputsInTime F.tm (input.map F.inputAlphabet.invFun)
    (some (output.map F.outputAlphabet.invFun)) time

/-- The same finite machine runs programs with any number of registers.
Addresses and register records are read from the tape. -/
noncomputable def rationalProgramRunUniform_polytime :
    TM2ComputableInPolyTime
      (fun p : Σ r, RationalProgramState r => rationalProgramInput p.2)
      (fun s : Σ r, Fin (r+1) → BinaryRational => rationalRegisterTape s.2)
      (fun p => ⟨p.1,(rationalProgramRunBinary p.2.instructions p.2.registers).1⟩) := by
  let F := rationalProgramRunBinary_polytime 0
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  rintro ⟨r,p⟩
  let input := rationalProgramInput p
  let output := rationalRegisterTape (rationalProgramRunBinary p.instructions p.registers).1
  let G := rationalProgramRunBinary_polytime r
  have h : programRunTrace G.toTM2ComputableAux input output (G.time.eval input.length) := G.outputsFun p
  have hA : G.toTM2ComputableAux=F.toTM2ComputableAux := congrArg Prod.fst (programHardware_uniform r 0)
  have ht : G.time=F.time := congrArg Prod.snd (programHardware_uniform r 0)
  rw [hA,ht] at h
  exact h

end QMA1D
