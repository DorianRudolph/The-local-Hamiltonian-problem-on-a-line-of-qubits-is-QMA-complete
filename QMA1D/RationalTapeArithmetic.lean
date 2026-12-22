import QMA1D.BinaryNaturalCeilingMachine
import QMA1D.RationalOperandEncoding
import QMA1D.TuringMachineTaggedMap

/-! Compose rational computations directly on their input tapes. The
combinators join verified operand machines, so no expression opcode or
intermediate arithmetic value needs to be present in the input encoding. -/

namespace QMA1D

open Turing

private def rationalTapeBlank : RationalWordLetter := .inr false

/-- A fixed rational computation over an encoded input. -/
structure RationalTapeArithmetic {X A : Type} (encoding : X → List A) where
  value : X → BinaryRational
  canonical : ∀ x, (value x).Canonical
  machine : TM2ComputableInPolyTime encoding binaryRationalWord value

namespace RationalTapeArithmetic

variable {X A : Type} {encoding : X → List A}

/-- Append a constant word by fixed successive writes. -/
noncomputable def appendWord {B : Type} [Fintype B] (blank : B) (suffix : List B) :
    TM2ComputableInPolyTime (fun xs : List B => xs) (fun xs => xs) (· ++ suffix) := by
  induction suffix using List.reverseRecOn with
  | nil =>
    let F := wordFilterMap_polytime (fun a : B => some a) blank
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro xs
    simpa only [List.append_nil,List.filterMap_some] using F.outputsFun xs
  | append_singleton ys y ih =>
    let F := machineComposition_polytime ih (wordAppendOne_polytime y) blank
    simpa only [Function.comp_def,List.append_assoc] using F

/-- Extract the cells of a rational input word. -/
noncomputable def ofFilter [Fintype A] (value : X → BinaryRational)
    (canonical : ∀ x, (value x).Canonical) (pick : A → Option RationalWordLetter)
    (exactWord : ∀ x, (encoding x).filterMap pick=binaryRationalWord (value x)) :
    RationalTapeArithmetic encoding where
  value := value
  canonical := canonical
  machine := by
    let F := wordFilterMap_polytime pick rationalTapeBlank
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    have h := F.outputsFun (encoding p)
    rw [exactWord p] at h
    exact h

noncomputable def constant [Fintype A] (q : ℚ) : RationalTapeArithmetic encoding where
  value := fun _ => binaryEncodeRational q
  canonical := fun _ => binaryEncodeRational_canonical q
  machine := by
    let S := wordFilterMap_polytime (fun _ : A => (none : Option RationalWordLetter)) rationalTapeBlank
    let F := machineComposition_polytime S (appendWord rationalTapeBlank (binaryRationalWord (binaryEncodeRational q)))
      rationalTapeBlank
    refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
    intro p
    simpa only [Function.comp_def,List.filterMap_none,List.nil_append] using F.outputsFun (encoding p)

private def operandData (u v : RationalTapeArithmetic encoding) (x : X) : PositiveRationalOperands :=
  ⟨(u.value x,v.value x),(u.canonical x).2.2.1,(v.canonical x).2.2.1⟩

private noncomputable def binary [Fintype A] (blank : A) (u v : RationalTapeArithmetic encoding)
    (op : BinaryRational → BinaryRational → BinaryRational)
    (hc : ∀ {p q}, p.Canonical → q.Canonical → (op p q).Canonical)
    (M : TM2ComputableInPolyTime
      (fun p : PositiveRationalOperands => rationalOperandWords p.val.1 p.val.2)
      binaryRationalWord (fun p => op p.val.1 p.val.2)) :
    RationalTapeArithmetic encoding where
  value := fun p => op (u.value p) (v.value p)
  canonical := fun p => hc (u.canonical p) (v.canonical p)
  machine := by
    let F := machineEncodedFanout_polytime u.machine v.machine blank rationalTapeBlank rationalTapeBlank
    let G : TM2ComputableInPolyTime encoding
        (fun p : PositiveRationalOperands => rationalOperandWords p.val.1 p.val.2) (operandData u v) :=
      {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=F.outputsFun}
    let H := machineComposition_polytime G M (.inl rationalTapeBlank)
    exact H

noncomputable def add [Fintype A] (blank : A) (u v : RationalTapeArithmetic encoding) :
    RationalTapeArithmetic encoding :=
  binary blank u v (fun p q => (p.add q).1) BinaryRational.add_canonical rationalRegisterAdd_polytime

noncomputable def mul [Fintype A] (blank : A) (u v : RationalTapeArithmetic encoding) :
    RationalTapeArithmetic encoding :=
  binary blank u v (fun p q => (p.multiply q).1) BinaryRational.multiply_canonical rationalRegisterMultiply_polytime

noncomputable def neg (u : RationalTapeArithmetic encoding) : RationalTapeArithmetic encoding where
  value := fun p => (u.value p).negate
  canonical := fun p => BinaryRational.negate_canonical (u.canonical p)
  machine := machineComposition_polytime u.machine binaryRationalNegate_polytime rationalTapeBlank

noncomputable def inv (u : RationalTapeArithmetic encoding) : RationalTapeArithmetic encoding where
  value := fun p => (u.value p).reciprocal.1
  canonical := fun p => BinaryRational.reciprocal_canonical (u.canonical p)
  machine := by
    let F := machineComposition_polytime u.machine rationalRegisterReciprocalWord_polytime rationalTapeBlank
    exact F

noncomputable def sub [Fintype A] (blank : A) (u v : RationalTapeArithmetic encoding) : RationalTapeArithmetic encoding :=
  add blank u v.neg

noncomputable def div [Fintype A] (blank : A) (u v : RationalTapeArithmetic encoding) : RationalTapeArithmetic encoding :=
  mul blank u v.inv

noncomputable def floor (u : RationalTapeArithmetic encoding) : RationalTapeArithmetic encoding where
  value := fun p => (u.value p).floorRational.1
  canonical := fun p => by
    refine ⟨(u.value p).floorRational_canonical,?_,?_,?_⟩
    · change binaryCanonicalWord [true]=[true]; decide
    · change 0<binaryValueLE [true]; decide
    · change Nat.Coprime _ 1; simp
  machine := by
    let F : TM2ComputableInPolyTime encoding (fun q : PositiveRationalTape => binaryRationalWord q.val)
        (fun p => ⟨u.value p,(u.canonical p).2.2.1⟩) :=
      {toTM2ComputableAux:=u.machine.toTM2ComputableAux,time:=u.machine.time,outputsFun:=u.machine.outputsFun}
    let G := machineComposition_polytime F rationalRegisterFloorWord_polytime rationalTapeBlank
    exact G

noncomputable def selectNegative [Fintype A] (blank : A) (t u v : RationalTapeArithmetic encoding) :
    RationalTapeArithmetic encoding where
  value := fun p => if (t.value p).isNegative then u.value p else v.value p
  canonical := fun p => by split <;> first | exact u.canonical p | exact v.canonical p
  machine := by
    let F := machineEncodedFanout_polytime u.machine v.machine blank rationalTapeBlank rationalTapeBlank
    let G := machineEncodedFanout_polytime t.machine F blank rationalTapeBlank (.inl rationalTapeBlank)
    let H : TM2ComputableInPolyTime encoding
        (fun d : BinaryRational × BinaryRational × BinaryRational => binaryRationalChoiceInput d.1 d.2.1 d.2.2)
        (fun p => (t.value p,u.value p,v.value p)) := by
      refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
      intro p
      simpa only [binaryRationalChoiceInput,List.map_append,List.map_map,Function.comp_def,List.append_assoc] using G.outputsFun p
    let J := machineComposition_polytime H binaryRationalSelectNegative_polytime (.inl rationalTapeBlank)
    exact J

private def denomTick : RationalWordLetter → Option Unit
  | .inl (.inr _) => some ()
  | _ => none

/-- Count the denominator digits directly on the canonical rational tape. -/
noncomputable def denominatorLength_polytime :
    TM2ComputableInPolyTime binaryRationalWord (fun n => List.replicate n ()) (binarySufficientDyadicBits 0) := by
  let F := wordFilterMap_polytime denomTick ()
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : (binaryRationalWord p).filterMap denomTick=List.replicate (binarySufficientDyadicBits 0 p) () := by
    simp only [binaryRationalWord,List.filterMap_cons,List.filterMap_append,List.filterMap_map,Function.comp_def,
      denomTick,List.filterMap_none,List.nil_append,List.filterMap_eq_map',List.map_const',
      binarySufficientDyadicBits,zero_add]
  simpa only [he,id] using F.outputsFun (binaryRationalWord p)

noncomputable def sufficientBits (u : RationalTapeArithmetic encoding) :
    TM2ComputableInPolyTime encoding (fun n => List.replicate n ()) (fun p => binarySufficientDyadicBits 0 (u.value p)) := by
  let F := machineComposition_polytime u.machine denominatorLength_polytime rationalTapeBlank
  exact F

noncomputable def ceil (u : RationalTapeArithmetic encoding) :
    TM2ComputableInPolyTime encoding binaryRationalWord (fun p => (binaryNatCeilRational (u.value p)).1) := by
  let G : TM2ComputableInPolyTime encoding (fun q : PositiveRationalTape => binaryRationalWord q.val)
      (fun p => ⟨u.value p,(u.canonical p).2.2.1⟩) :=
    {toTM2ComputableAux:=u.machine.toTM2ComputableAux,time:=u.machine.time,outputsFun:=u.machine.outputsFun}
  let H := machineComposition_polytime G binaryNatCeilRational_polytime rationalTapeBlank
  exact H

noncomputable def ceilValue (u : RationalTapeArithmetic encoding) : RationalTapeArithmetic encoding where
  value := fun p => (binaryNatCeilRational (u.value p)).1
  canonical := fun p => (binaryNatCeilRational_exact (u.value p) (u.canonical p)).1
  machine := u.ceil

@[simp] theorem constant_value [Fintype A] (q : ℚ) (p : X) :
    (constant (encoding := encoding) q).value p=binaryEncodeRational q := rfl

@[simp] theorem add_value [Fintype A] (blank : A) (u v : RationalTapeArithmetic encoding) (p : X) :
    (u.add blank v).value p=((u.value p).add (v.value p)).1 := rfl

@[simp] theorem mul_value [Fintype A] (blank : A) (u v : RationalTapeArithmetic encoding) (p : X) :
    (u.mul blank v).value p=((u.value p).multiply (v.value p)).1 := rfl

@[simp] theorem neg_value (u : RationalTapeArithmetic encoding) (p : X) :
    u.neg.value p=(u.value p).negate := rfl

@[simp] theorem inv_value (u : RationalTapeArithmetic encoding) (p : X) :
    u.inv.value p=(u.value p).reciprocal.1 := rfl

@[simp] theorem sub_value [Fintype A] (blank : A) (u v : RationalTapeArithmetic encoding) (p : X) :
    (u.sub blank v).value p=((u.value p).add (v.value p).negate).1 := rfl

@[simp] theorem div_value [Fintype A] (blank : A) (u v : RationalTapeArithmetic encoding) (p : X) :
    (u.div blank v).value p=((u.value p).multiply (v.value p).reciprocal.1).1 := rfl

@[simp] theorem floor_value (u : RationalTapeArithmetic encoding) (p : X) :
    u.floor.value p=(u.value p).floorRational.1 := rfl

@[simp] theorem ceil_value (u : RationalTapeArithmetic encoding) (p : X) :
    u.ceilValue.value p=(binaryNatCeilRational (u.value p)).1 := rfl

end RationalTapeArithmetic

end QMA1D
