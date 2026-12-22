import QMA1D.TuringMachineKeepInput
import QMA1D.TuringMachineZip

/-! Independent routines on the two words of a tagged stream, with one
execution per routine and a bounded transfer between the calls. -/

namespace QMA1D

open Turing

private def pickRight {A B C : Type} : (A ⊕ B) ⊕ C → Option B
  | .inl (.inr b) => some b
  | _ => none

private def pickOutputs {U C D : Type} : (U ⊕ C) ⊕ D → Option (C ⊕ D)
  | .inl (.inr c) => some (.inl c)
  | .inr d => some (.inr d)
  | _ => none

theorem taggedLeft_concat {A B : Type} (ls : List A) (rs : List B) :
    taggedLeft (ls.map Sum.inl++rs.map Sum.inr)=ls := by
  simp only [taggedLeft,List.filterMap_append,List.filterMap_map,Function.comp_def,Sum.elim_inl,
    Sum.elim_inr,List.filterMap_none,List.append_nil]
  simp

theorem taggedRight_concat {A B : Type} (ls : List A) (rs : List B) :
    taggedRight (ls.map Sum.inl++rs.map Sum.inr)=rs := by
  simp only [taggedRight,List.filterMap_append,List.filterMap_map,Function.comp_def,Sum.elim_inl,
    Sum.elim_inr,List.filterMap_none,List.nil_append]
  simp

private theorem pickRight_exact {A B C : Type} (xs : List (A ⊕ B)) (ys : List C) :
    (xs.map Sum.inl++ys.map Sum.inr).filterMap pickRight=taggedRight xs := by
  simp only [List.filterMap_append,List.filterMap_map,Function.comp_def,pickRight,List.filterMap_none,List.append_nil]
  unfold taggedRight
  congr 1
  funext a
  cases a <;> rfl

private theorem pickOutputs_exact {U C D : Type} (xs : List U) (ys : List C) (zs : List D) :
    (((xs.map Sum.inl++ys.map Sum.inr).map Sum.inl++zs.map Sum.inr).filterMap pickOutputs)=
      ys.map Sum.inl++zs.map Sum.inr := by
  simp only [List.map_append,List.map_map,List.filterMap_append,List.filterMap_map,Function.comp_def,
    pickOutputs,List.filterMap_none,List.filterMap_eq_map',List.nil_append]

/-- Apply a polynomial-time routine to each component, returning the tagged
left result followed by the tagged right result. -/
noncomputable def machineTaggedMap_polytime {A B C D : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    {f : List A → List C} {g : List B → List D}
    (F : TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) f)
    (G : TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) g)
    (a₀ : A) (b₀ : B) (c₀ : C) (d₀ : D) :
    TM2ComputableInPolyTime (fun xs : List (A ⊕ B) => xs) (fun ys : List (C ⊕ D) => ys)
      (fun xs => (f (taggedLeft xs)).map Sum.inl++(g (taggedRight xs)).map Sum.inr) := by
  let L := machineComposition_polytime (wordFilterMap_polytime (Sum.elim some (fun _ : B => none)) a₀) F a₀
  let P := machineKeepInput_polytime L (.inl a₀) c₀
  let R := machineComposition_polytime (wordFilterMap_polytime (pickRight (A := A) (C := C)) b₀) G b₀
  let Q := machineKeepInput_polytime R (.inr c₀) d₀
  let S := machineComposition_polytime P Q (.inr c₀)
  let T := machineComposition_polytime S (wordFilterMap_polytime (pickOutputs (U := A ⊕ B) (C := C) (D := D))
    (.inl c₀)) (.inr d₀)
  have he : (fun xs : List (A ⊕ B) =>
      let y := xs.map Sum.inl++(f (taggedLeft xs)).map Sum.inr
      ((y.map Sum.inl++(g (y.filterMap pickRight)).map Sum.inr).filterMap pickOutputs)) =
      (fun xs => (f (taggedLeft xs)).map Sum.inl++(g (taggedRight xs)).map Sum.inr) := by
    funext xs
    dsimp only
    rw [pickOutputs_exact,pickRight_exact]
  exact he ▸ T

/-- Apply two routines to the same input word, keeping both encoded outputs. -/
noncomputable def machineFanout_polytime {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {f : List A → List B} {g : List A → List C}
    (F : TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) f)
    (G : TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) g)
    (a₀ : A) (b₀ : B) (c₀ : C) :
    TM2ComputableInPolyTime (fun xs : List A => xs) (fun ys : List (B ⊕ C) => ys)
      (fun xs => (f xs).map Sum.inl++(g xs).map Sum.inr) := by
  let L := machineKeepInput_polytime F a₀ b₀
  let R := machineComposition_polytime (wordFilterMap_polytime (Sum.elim some (fun _ : B => none)) a₀) G a₀
  let P := machineKeepInput_polytime R (.inl a₀) c₀
  let S := machineComposition_polytime L P (.inl a₀)
  let T := machineComposition_polytime S (wordFilterMap_polytime (pickOutputs (U := A) (C := B) (D := C))
    (.inl b₀)) (.inr c₀)
  have he : (fun xs : List A =>
      let y := xs.map Sum.inl++(f xs).map Sum.inr
      ((y.map Sum.inl++(g (taggedLeft y)).map Sum.inr).filterMap pickOutputs)) =
      (fun xs => (f xs).map Sum.inl++(g xs).map Sum.inr) := by
    funext xs
    dsimp only
    rw [pickOutputs_exact,taggedLeft_concat]
  exact he ▸ T


/-- Run independent encoded routines on the same structured input. The first
routine's workspace is reset before starting the second one. -/
noncomputable def machineEncodedFanout_polytime {X Y Z A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {ea : X → List A} {eb : Y → List B} {ec : Z → List C} {f : X → Y} {g : X → Z}
    (F : TM2ComputableInPolyTime ea eb f) (G : TM2ComputableInPolyTime ea ec g) (a₀ : A) (b₀ : B) (c₀ : C) :
    TM2ComputableInPolyTime ea (fun xs : List (B ⊕ C) => xs)
      (fun x => (eb (f x)).map Sum.inl++(ec (g x)).map Sum.inr) := by
  let E (x : X) := (ea x).map Sum.inl++(eb (f x)).map Sum.inr
  let L := machineKeepInput_polytime F a₀ b₀
  let L' : TM2ComputableInPolyTime ea E id :=
    {tm:=L.tm,inputAlphabet:=L.inputAlphabet,outputAlphabet:=L.outputAlphabet,time:=L.time,
      outputsFun:=L.outputsFun}
  let recover := wordFilterMap_polytime (Sum.elim some (fun _ : B => none)) a₀
  let R : TM2ComputableInPolyTime E ea id := by
    refine {
      tm:=recover.tm
      inputAlphabet:=recover.inputAlphabet
      outputAlphabet:=recover.outputAlphabet
      time:=recover.time
      outputsFun:=?_}
    intro x
    have h := recover.outputsFun (E x)
    change TM2OutputsInTime recover.tm _ (some ((taggedLeft (E x)).map _)) _ at h
    simpa only [E,taggedLeft_concat,id] using h
  let P := machineComposition_polytime R G a₀
  let Q := machineKeepInput_polytime P (.inl a₀) c₀
  let S := machineComposition_polytime L' Q (.inl a₀)
  let T := machineComposition_polytime S (wordFilterMap_polytime (pickOutputs (U := A) (C := B) (D := C))
    (.inl b₀)) (.inr c₀)
  refine {tm:=T.tm,inputAlphabet:=T.inputAlphabet,outputAlphabet:=T.outputAlphabet,time:=T.time,outputsFun:=?_}
  intro x
  have h := T.outputsFun x
  simpa only [Function.comp_def,E,id,pickOutputs_exact] using h

/-- Compile two tagged portions of the input independently and concatenate
their output tapes, in order. -/
noncomputable def machineEncodedAppend_polytime {X Y Z A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {ea : X → List A} {eb : X → List B} {ec : Y → List C} {ed : Z → List C}
    {f : X → Y} {g : X → Z}
    (F : TM2ComputableInPolyTime ea ec f) (G : TM2ComputableInPolyTime eb ed g) (a : A) (b : B) (c : C) :
    TM2ComputableInPolyTime (fun x => (ea x).map Sum.inl++(eb x).map Sum.inr)
      (fun xs => xs) (fun x => ec (f x)++ed (g x)) := by
  let L := wordFilterMap_polytime (Sum.elim (some : A → Option A) (fun _ : B => none)) a
  let R := wordFilterMap_polytime (Sum.elim (fun _ : A => none) (some : B → Option B)) b
  let L' : TM2ComputableInPolyTime (fun x => (ea x).map Sum.inl++(eb x).map Sum.inr) ea id := by
    refine {toTM2ComputableAux:=L.toTM2ComputableAux,time:=L.time,outputsFun:=?_}
    intro x
    let input := (ea x).map (Sum.inl : A → A ⊕ B)++(eb x).map Sum.inr
    have h := L.outputsFun input
    change TM2OutputsInTime L.tm _ (some ((taggedLeft input).map L.outputAlphabet.invFun)) _ at h
    rw [show taggedLeft input=ea x from taggedLeft_concat _ _] at h
    exact h
  let R' : TM2ComputableInPolyTime (fun x => (ea x).map Sum.inl++(eb x).map Sum.inr) eb id := by
    refine {toTM2ComputableAux:=R.toTM2ComputableAux,time:=R.time,outputsFun:=?_}
    intro x
    let input := (ea x).map (Sum.inl : A → A ⊕ B)++(eb x).map Sum.inr
    have h := R.outputsFun input
    change TM2OutputsInTime R.tm _ (some ((taggedRight input).map R.outputAlphabet.invFun)) _ at h
    rw [show taggedRight input=eb x from taggedRight_concat _ _] at h
    exact h
  let P := machineEncodedFanout_polytime (machineComposition_polytime L' F a)
    (machineComposition_polytime R' G b) (Sum.inl a) c c
  let D := machineComposition_polytime P (wordFilterMap_polytime (fun x : C ⊕ C => some (Sum.elim id id x)) c) (Sum.inl c)
  refine {toTM2ComputableAux:=D.toTM2ComputableAux,time:=D.time,outputsFun:=?_}
  intro x
  simpa only [Function.comp_def,id,List.filterMap_append,List.filterMap_map,Sum.elim_inl,Sum.elim_inr,List.filterMap_some]
    using D.outputsFun x

/-- Relabel the output alphabet by an explicit linear scan. -/
noncomputable def machineMapOutputLetters_polytime {X Y A B C : Type} [Fintype B] [Fintype C]
    {ea : X → List A} {eb : Y → List B} {f : X → Y}
    (F : TM2ComputableInPolyTime ea eb f) (label : B → C) (b : B) (c : C) :
    TM2ComputableInPolyTime ea (fun y => (eb y).map label) f := by
  let G := wordFilterMap_polytime (fun a : B => some (label a)) c
  let H : TM2ComputableInPolyTime eb (fun y => (eb y).map label) id := by
    refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
    intro y
    simpa only [id,List.filterMap_eq_map'] using G.outputsFun (eb y)
  let J := machineComposition_polytime F H b
  simpa only [Function.comp_def,id] using J

/-- Run two routines on the same encoded input and concatenate their words. -/
noncomputable def machineCollect_polytime {X Y Z A B : Type} [Fintype A] [Fintype B]
    {ea : X → List A} {eb : Y → List B} {ec : Z → List B} {f : X → Y} {g : X → Z}
    (F : TM2ComputableInPolyTime ea eb f) (G : TM2ComputableInPolyTime ea ec g) (a : A) (b : B) :
    TM2ComputableInPolyTime ea (fun xs => xs) (fun x => eb (f x)++ec (g x)) := by
  let H := machineEncodedFanout_polytime F G a b b
  let J := machineComposition_polytime H (wordFilterMap_polytime (fun x : B ⊕ B => some (Sum.elim id id x)) b) (.inl b)
  refine {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,id,List.filterMap_append,List.filterMap_map,Sum.elim_inl,Sum.elim_inr,List.filterMap_some]
    using J.outputsFun p

end QMA1D
