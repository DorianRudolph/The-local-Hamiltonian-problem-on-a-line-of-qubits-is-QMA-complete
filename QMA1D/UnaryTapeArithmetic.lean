import QMA1D.UnaryNumericalMachine
import QMA1D.TuringMachineTaggedMap

/-! Arithmetic and finite choices on unary tape fields. -/

namespace QMA1D

open Turing

noncomputable def unaryAddOn {X A : Type} [Fintype A] {enc : X → List A} {a b : X → ℕ}
    (blank : A) (L : TM2ComputableInPolyTime enc unaryRationalWord a)
    (R : TM2ComputableInPolyTime enc unaryRationalWord b) :
    TM2ComputableInPolyTime enc unaryRationalWord (fun x => a x+b x) := by
  let F := machineCollect_polytime L R blank ()
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [unaryRationalWord,List.replicate_add] using F.outputsFun p

noncomputable def unaryAddressInputOn {X A : Type} [Fintype A] {enc : X → List A} {a b : X → ℕ}
    (blank : A) (L : TM2ComputableInPolyTime enc unaryRationalWord a)
    (R : TM2ComputableInPolyTime enc unaryRationalWord b) :
    TM2ComputableInPolyTime enc unaryOffsetEncoding (fun x => (a x,b x)) := by
  let l : Unit → Option (Bool ⊕ Option Unit) := fun _ => some (.inl true)
  let r : Unit → Option (Bool ⊕ Option Unit) := fun _ => none
  let F := machineCollect_polytime (machineMapOutputLetters_polytime R r () none)
    (machineMapOutputLetters_polytime L l () none) blank none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [unaryOffsetEncoding,unaryRationalWord,List.map_replicate,l,r] using F.outputsFun p

noncomputable def unaryMulOn {X A : Type} [Fintype A] {enc : X → List A} {a b : X → ℕ}
    (blank : A) (L : TM2ComputableInPolyTime enc unaryRationalWord a)
    (R : TM2ComputableInPolyTime enc unaryRationalWord b) :
    TM2ComputableInPolyTime enc unaryRationalWord (fun x => a x*b x) := by
  let H := machineComposition_polytime (unaryAddressInputOn blank L R) unaryMultiply_polytime none
  refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,Nat.mul_comm,unaryRationalWord] using H.outputsFun p

noncomputable def unaryThen {X A : Type} {enc : X → List A} {a : X → ℕ}
    (L : TM2ComputableInPolyTime enc unaryRationalWord a) (e : UnaryArithmetic) :
    TM2ComputableInPolyTime enc unaryRationalWord (fun x => e.eval (a x)) :=
  machineComposition_polytime L (unaryArithmetic_polytime e) ()

/-- A fixed unary computation on a tape. -/
structure UnaryTapeRoutine {X A : Type} (encoding : X → List A) where
  value : X → ℕ
  machine : TM2ComputableInPolyTime encoding unaryRationalWord value

namespace UnaryTapeRoutine

variable {X A : Type} [Fintype A] {encoding : X → List A}

noncomputable def ofFilter (value : X → ℕ) (pick : A → Option Unit)
    (exactWord : ∀ p, (encoding p).filterMap pick=unaryRationalWord (value p)) : UnaryTapeRoutine encoding where
  value := value
  machine := by
    let F := wordFilterMap_polytime pick ()
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have h := F.outputsFun (encoding p)
    rw [exactWord p] at h
    exact h

noncomputable def constant (n : ℕ) : UnaryTapeRoutine encoding where
  value := fun _ => n
  machine := unaryThen (ofFilter (fun _ => 0) (fun _ => none)
    (fun p => by simp [unaryRationalWord])).machine (.constant n)

noncomputable def add (blank : A) (a b : UnaryTapeRoutine encoding) : UnaryTapeRoutine encoding :=
  ⟨fun p => a.value p+b.value p,unaryAddOn blank a.machine b.machine⟩

noncomputable def mul (blank : A) (a b : UnaryTapeRoutine encoding) : UnaryTapeRoutine encoding :=
  ⟨fun p => a.value p*b.value p,unaryMulOn blank a.machine b.machine⟩

noncomputable def pred (a : UnaryTapeRoutine encoding) : UnaryTapeRoutine encoding :=
  ⟨fun p => (a.value p).pred,machineComposition_polytime a.machine unaryPred_polytime ()⟩

private def unarySubCell (p : Bool × Bool) : Option Unit :=
  if p.1 && !p.2 then some () else none

private theorem unarySubExact (i j : ℕ) :
    (zipWithDefaults false false (List.replicate i true) (List.replicate j true)).filterMap unarySubCell=
      unaryRationalWord (i-j) := by
  induction i generalizing j with
  | zero =>
    cases j <;> simp [zipWithDefaults,unarySubCell,unaryRationalWord,List.map_replicate]
  | succ i ih =>
    cases j with
    | zero =>
      simp [zipWithDefaults,unarySubCell,unaryRationalWord,List.map_replicate]
    | succ j =>
      rw [List.replicate_succ,List.replicate_succ,zipWithDefaults,Nat.succ_sub_succ_eq_sub]
      change (zipWithDefaults false false (List.replicate i true) (List.replicate j true)).filterMap unarySubCell=_
      exact ih j

noncomputable def sub (blank : A) (a b : UnaryTapeRoutine encoding) : UnaryTapeRoutine encoding where
  value := fun p => a.value p-b.value p
  machine := by
    let L := machineMapOutputLetters_polytime a.machine (fun _ => true) () false
    let R := machineMapOutputLetters_polytime b.machine (fun _ => true) () false
    let F := machineEncodedFanout_polytime L R blank false false
    let G := machineComposition_polytime F (taggedPadZip_polytime false false) (.inl false)
    let H := machineComposition_polytime G (wordFilterMap_polytime unarySubCell ()) (false,false)
    refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
    intro p
    have h := H.outputsFun p
    have hl := taggedLeft_concat (List.replicate (a.value p) true) (List.replicate (b.value p) true)
    have hr := taggedRight_concat (List.replicate (a.value p) true) (List.replicate (b.value p) true)
    simp only [List.map_replicate] at hl hr
    simp only [Function.comp_def,taggedPadZip,unaryRationalWord,List.map_replicate,hl,hr] at h
    rw [unarySubExact] at h
    exact h

@[simp] theorem constant_value (n : ℕ) (p : X) :
    (constant (encoding := encoding) n).value p=n := rfl
@[simp] theorem add_value (blank : A) (a b : UnaryTapeRoutine encoding) (p : X) :
    (a.add blank b).value p=a.value p+b.value p := rfl
@[simp] theorem mul_value (blank : A) (a b : UnaryTapeRoutine encoding) (p : X) :
    (a.mul blank b).value p=a.value p*b.value p := rfl
omit [Fintype A] in
@[simp] theorem pred_value (a : UnaryTapeRoutine encoding) (p : X) :
    a.pred.value p=(a.value p).pred := rfl
@[simp] theorem sub_value (blank : A) (a b : UnaryTapeRoutine encoding) (p : X) :
    (a.sub blank b).value p=a.value p-b.value p := rfl

end UnaryTapeRoutine

private def zeroScan (_ : Bool) (_ : Unit) : Bool × Option Bool := (false,none)

private theorem zeroScanExact (n : ℕ) (s : Bool) :
    columnScan zeroScan (fun v => [v]) s (unaryRationalWord n)=[if n=0 then s else false] := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change columnScan zeroScan (fun v => [v]) false (unaryRationalWord n)=[false]
    rw [ih]
    simp

noncomputable def unaryIsZero_polytime :
    TM2ComputableInPolyTime unaryRationalWord (fun b => [b]) (fun n => decide (n=0)) := by
  let F := columnScanOptional_polytime true zeroScan some false
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (unaryRationalWord p)
  change TM2OutputsInTime F.tm _ (some ((columnScan zeroScan (fun v => [v]) true (unaryRationalWord p)).reverse.map _)) _ at h
  rw [zeroScanExact] at h
  by_cases hp : p=0 <;> simpa only [hp,ite_true,ite_false,decide_true,decide_false,List.reverse_singleton] using h

private def branchScan {B : Type} (choice : Bool) : Bool ⊕ (B ⊕ B) → Bool × Option B
  | .inl b => (b,none)
  | .inr (.inl t) => (choice,if choice then some t else none)
  | .inr (.inr f) => (choice,if choice then none else some f)

private theorem branchScanExact {B : Type} (b : Bool) (ts fs : List B) :
    columnScan branchScan (fun _ => []) false
      (.inl b::(ts.map (Sum.inr ∘ Sum.inl)++fs.map (Sum.inr ∘ Sum.inr)))=
      if b then ts else fs := by
  have tail (choice : Bool) : columnScan branchScan (fun _ => []) choice (fs.map (Sum.inr ∘ Sum.inr))=
      if choice then [] else fs := by
    induction fs with
    | nil => cases choice <;> rfl
    | cons x xs ih =>
      cases choice
      · exact congrArg (x::·) ih
      · exact ih
  change columnScan branchScan (fun _ => []) b (ts.map (Sum.inr ∘ Sum.inl)++fs.map (Sum.inr ∘ Sum.inr))=_
  induction ts with
  | nil => exact tail b
  | cons x xs ih =>
    cases b
    · exact ih
    · exact congrArg (x::·) ih

/-- Select the result of one of two verified routines using a computed bit. -/
noncomputable def machineChooseWord_polytime {X A B : Type} [Fintype A] [Fintype B] {encoding : X → List A}
    {test : X → Bool} {pos neg : X → List B} (a : A) (b : B)
    (T : TM2ComputableInPolyTime encoding (fun c => [c]) test)
    (F : TM2ComputableInPolyTime encoding id pos) (G : TM2ComputableInPolyTime encoding id neg) :
    TM2ComputableInPolyTime encoding id (fun p => if test p then pos p else neg p) := by
  let J := machineEncodedFanout_polytime F G a b b
  let K := machineEncodedFanout_polytime T J a false (.inl b)
  let L := columnScanOptional_polytime false branchScan (fun _ => none) b
  let M := machineComposition_polytime (machineComposition_polytime K L (.inl false)) (wordReverse_polytime b) b
  refine {toTM2ComputableAux:=M.toTM2ComputableAux,time:=M.time,outputsFun:=?_}
  intro p
  have h := M.outputsFun p
  simp only [Function.comp_def,id,List.map_cons,List.map_nil,List.singleton_append,List.map_append,List.map_map,
    Option.toList,List.reverse_reverse] at h
  have he : columnScan branchScan (fun _ => []) false
      (.inl (test p)::((pos p).map (fun x => .inr (.inl x))++(neg p).map (fun x => .inr (.inr x))))=
      if test p then pos p else neg p := branchScanExact (test p) (pos p) (neg p)
  rw [he] at h
  exact h

namespace UnaryTapeRoutine
variable {X A : Type} [Fintype A] {encoding : X → List A}

noncomputable def isZero (t : UnaryTapeRoutine encoding) :
    TM2ComputableInPolyTime encoding (fun b => [b]) (fun p => decide (t.value p=0)) :=
  machineComposition_polytime t.machine unaryIsZero_polytime ()

noncomputable def chooseZero (blank : A) (t a b : UnaryTapeRoutine encoding) : UnaryTapeRoutine encoding where
  value := fun p => if t.value p=0 then a.value p else b.value p
  machine := by
    let L : TM2ComputableInPolyTime encoding id (fun p => unaryRationalWord (a.value p)) :=
      {toTM2ComputableAux:=a.machine.toTM2ComputableAux,time:=a.machine.time,outputsFun:=a.machine.outputsFun}
    let R : TM2ComputableInPolyTime encoding id (fun p => unaryRationalWord (b.value p)) :=
      {toTM2ComputableAux:=b.machine.toTM2ComputableAux,time:=b.machine.time,outputsFun:=b.machine.outputsFun}
    let F := machineChooseWord_polytime blank () t.isZero L R
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    by_cases h : t.value p=0 <;> simpa only [h,ite_true,ite_false,decide_true,decide_false,
      Bool.false_eq_true,id] using F.outputsFun p

@[simp] theorem chooseZero_value (blank : A) (t a b : UnaryTapeRoutine encoding) (p : X) :
    (t.chooseZero blank a b).value p=if t.value p=0 then a.value p else b.value p := rfl

end UnaryTapeRoutine

end QMA1D
