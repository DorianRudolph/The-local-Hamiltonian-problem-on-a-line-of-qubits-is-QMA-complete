import QMA1D.TuringMachineRowFrame
import QMA1D.TuringMachineTaggedMap

/-! Generate every prefix of a record list, including its empty prefix. -/

namespace QMA1D

open Turing

private abbrev PrefixState (A : Type) := List (List A) × List (List A) × List (List (List A))
private abbrev PrefixCell (A : Type) := Option A ⊕ (Option A ⊕ Option (Option A))

private def prefixStateTape {A : Type} (s : PrefixState A) : List (PrefixCell A) :=
  (encodedRows id s.1).map Sum.inl++
    (encodedRows id s.2.1).map (fun x => .inr (.inl x))++
    (encodedRows (encodedRows id) s.2.2).map (fun x => .inr (.inr x))

private def prefixStateStep {A : Type} (s : PrefixState A) : PrefixState A :=
  let p := s.2.1++s.1.take 1
  (s.1.drop 1,p,s.2.2++[p])

private def prefixPendingStep {A : Type} (first : Bool) (x : PrefixCell A) :
    Bool × Option (PrefixCell A) :=
  match x with
  | .inl v => (first && v.isSome,if first then none else some (.inl v))
  | _ => (first,none)

private def prefixHeadStep {A B : Type} (label : Option A → B) (first : Bool) (x : PrefixCell A) :
    Bool × Option B :=
  match x with
  | .inl v => (first && v.isSome,if first then some (label v) else none)
  | _ => (first,none)

private theorem prefixPendingScan {A : Type} (s : PrefixState A) :
    columnScan prefixPendingStep (fun _ => []) true (prefixStateTape s)=
      (encodedRows id (s.1.drop 1)).map Sum.inl := by
  rcases s with ⟨pending,used,history⟩
  let rest : List (PrefixCell A) := (encodedRows id used).map (fun x => .inr (.inl x))++
    (encodedRows (encodedRows id) history).map (fun x => .inr (.inr x))
  have hr (b : Bool) : columnScan prefixPendingStep (fun _ => []) b rest=[] := by
    have hc {B : Type} (f : B → Option A ⊕ Option (Option A)) (xs : List B) (b : Bool)
        (ys : List (PrefixCell A)) :
        columnScan prefixPendingStep (fun _ => []) b ((xs.map (Sum.inr ∘ f))++ys)=
          columnScan prefixPendingStep (fun _ => []) b ys := by
      induction xs with
      | nil => rfl
      | cons x xs ih => exact ih
    simp only [rest]
    change columnScan prefixPendingStep (fun _ => []) b
      (((encodedRows id used).map (Sum.inr ∘ Sum.inl))++
        ((encodedRows (encodedRows id) history).map (Sum.inr ∘ Sum.inr)))=[]
    rw [hc,show _=((encodedRows (encodedRows id) history).map (Sum.inr ∘ Sum.inr))++[] from (List.append_nil _).symm,hc]
    rfl
  unfold prefixStateTape
  rw [List.append_assoc]
  change columnScan prefixPendingStep (fun _ => []) true ((encodedRows id pending).map Sum.inl++rest)=_
  have hTail (xs : List (Option A)) :
      columnScan prefixPendingStep (fun _ => []) false (xs.map Sum.inl++rest)=xs.map Sum.inl := by
    induction xs with
    | nil => exact hr _
    | cons x xs ih => exact congrArg (.inl x::·) ih
  have hHead (xs : List A) (ys : List (Option A)) :
      columnScan prefixPendingStep (fun _ => []) true
        ((xs.map (Sum.inl ∘ some))++ (.inl none :: (ys.map Sum.inl++rest)))=ys.map Sum.inl := by
    induction xs with
    | nil => exact hTail ys
    | cons x xs ih => exact ih
  cases pending with
  | nil => exact hr _
  | cons x xs =>
    simp only [encodedRows,List.flatMap_cons,List.map_append,List.map_map,List.map_cons,List.map_nil,
      List.append_assoc,List.singleton_append,List.drop_succ_cons,List.drop_zero,id]
    simpa only [← List.cons_append,encodedRows,id] using hHead x (encodedRows id xs)

private theorem prefixHeadScan {A B : Type} (label : Option A → B) (s : PrefixState A) :
    columnScan (prefixHeadStep label) (fun _ => []) true (prefixStateTape s)=
      (encodedRows id (s.1.take 1)).map label := by
  have off (xs : List (PrefixCell A)) : columnScan (prefixHeadStep label) (fun _ => []) false xs=[] := by
    induction xs with
    | nil => rfl
    | cons x xs ih => cases x <;> exact ih
  have done (xs : List A) (ys : List (PrefixCell A)) :
      columnScan (prefixHeadStep label) (fun _ => []) true
        ((xs.map (Sum.inl ∘ some))++ .inl none::ys)=(xs.map (label ∘ some))++[label none] := by
    induction xs with
    | nil => exact congrArg (label none::·) (off ys)
    | cons x xs ih => exact congrArg (label (some x)::·) ih
  have suffix {C : Type} (f : C → Option A ⊕ Option (Option A)) (ys : List C) (zs : List (PrefixCell A)) :
      columnScan (prefixHeadStep label) (fun _ => []) true ((ys.map (Sum.inr ∘ f))++zs)=
        columnScan (prefixHeadStep label) (fun _ => []) true zs := by
    induction ys with
    | nil => rfl
    | cons y ys ih => exact ih
  rcases s with ⟨pending,used,history⟩
  cases pending with
  | nil =>
    change columnScan (prefixHeadStep label) (fun _ => []) true
      (((encodedRows id used).map (Sum.inr ∘ Sum.inl))++
        ((encodedRows (encodedRows id) history).map (Sum.inr ∘ Sum.inr)))=[]
    rw [suffix,show _=((encodedRows (encodedRows id) history).map (Sum.inr ∘ Sum.inr))++[] from (List.append_nil _).symm,suffix]
    rfl
  | cons x xs =>
    simp only [prefixStateTape,encodedRows,List.flatMap_cons,List.map_append,List.map_map,List.map_cons,List.map_nil,
      List.append_assoc,List.singleton_append,List.take_succ_cons,List.take_zero,List.flatMap_nil,List.append_nil,id]
    exact done x _

private def copyUsed {A B : Type} (label : Option A → B) : PrefixCell A → Option B
  | .inr (.inl x) => some (label x)
  | _ => none

private def copyArchived {A : Type} : PrefixCell A → Option (PrefixCell A)
  | .inr (.inr x) => some (.inr (.inr x))
  | _ => none

private theorem copyUsed_exact {A B : Type} (label : Option A → B) (s : PrefixState A) :
    (prefixStateTape s).filterMap (copyUsed label)=(encodedRows id s.2.1).map label := by
  simp only [prefixStateTape,List.filterMap_append,List.filterMap_map,Function.comp_def,copyUsed,List.filterMap_none,
    List.filterMap_eq_map',List.append_nil,List.nil_append]

private theorem copyArchived_exact {A : Type} (s : PrefixState A) :
    (prefixStateTape s).filterMap copyArchived=(encodedRows (encodedRows id) s.2.2).map (fun x => .inr (.inr x)) := by
  simp only [prefixStateTape,List.filterMap_append,List.filterMap_map,Function.comp_def,copyArchived,List.filterMap_none,
    List.filterMap_eq_map',List.append_nil,List.nil_append]

private noncomputable def prefixStep_polytime {A : Type} [Fintype A] :
    TM2ComputableInPolyTime (prefixStateTape (A := A)) prefixStateTape prefixStateStep := by
  let z : PrefixCell A := .inl none
  let H := columnScanOptional_polytime true prefixPendingStep (fun _ => none) z
  let rev := wordReverse_polytime z
  let P := machineComposition_polytime H rev z
  let W (label : Option A → PrefixCell A) := machineComposition_polytime
    (columnScanOptional_polytime true (prefixHeadStep label) (fun _ => none) z) rev z
  let u : Option A → PrefixCell A := fun x => .inr (.inl x)
  let v : Option A → PrefixCell A := fun x => .inr (.inr (some x))
  let U := machineCollect_polytime (wordFilterMap_polytime (copyUsed u) z) (W u) z z
  let V := machineCollect_polytime (wordFilterMap_polytime copyArchived z)
    (machineCollect_polytime (wordFilterMap_polytime (copyUsed v) z) (W v) z z) z z
  let D := machineComposition_polytime V (wordAppendOne_polytime (.inr (.inr none) : PrefixCell A)) z
  let F := machineCollect_polytime P (machineCollect_polytime U D z z) z z
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (prefixStateTape p)
  simp only [Function.comp_def,List.reverse_reverse,Option.toList] at h
  have hu : (prefixStateTape p).filterMap (fun x => copyUsed u x)=(encodedRows id p.2.1).map u :=
    copyUsed_exact u p
  have hv : (prefixStateTape p).filterMap (fun x => copyUsed v x)=(encodedRows id p.2.1).map v :=
    copyUsed_exact v p
  rw [prefixPendingScan,prefixHeadScan,hu,hv,copyArchived_exact,prefixHeadScan] at h
  simpa only [prefixStateTape,prefixStateStep,encodedRows,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,List.map_append,List.map_cons,List.map_nil,List.singleton_append,List.map_map,
    id,Function.comp_def,List.append_assoc,u,v] using h

def recordPrefixes {A : Type} (xs : List A) : List (List A) :=
  (List.range (xs.length+1)).map (fun j => xs.take j)

private def prefixStart {A : Type} (xs : List (List A)) : PrefixState A := (xs,[],[[]])

private theorem prefixIterate {A : Type} (xs : List (List A)) (j : ℕ) :
    (prefixStateStep^[j]) (prefixStart xs)=
      (xs.drop j,xs.take j,(List.range (j+1)).map (fun k => xs.take k)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',ih]
    simp only [prefixStateStep,List.drop_drop,Nat.add_comm 1 j,← List.take_add,List.range_succ,List.map_append,
      List.map_cons,List.map_nil]

private theorem prefixEncodedLength {A : Type} (xs : List (List A)) (j : ℕ) :
    (encodedRows id (xs.take j)).length≤(encodedRows id xs).length ∧
      (encodedRows id (xs.drop j)).length≤(encodedRows id xs).length := by
  have h : encodedRows id (xs.take j)++encodedRows id (xs.drop j)=encodedRows id xs := by
    simp only [encodedRows,← List.flatMap_append,List.take_append_drop]
  have h' := congrArg List.length h
  simp only [List.length_append] at h'
  omega

private theorem prefixWidth {A : Type} (xs : List (List A)) (j : ℕ) (hj : j≤xs.length) :
    (prefixStateTape ((prefixStateStep^[j]) (prefixStart xs))).length≤
      ((Polynomial.X+2)^2+2*(Polynomial.X+2) : Polynomial ℕ).eval
        (xs.length+(prefixStateTape (prefixStart xs)).length) := by
  let L := (encodedRows id xs).length
  have h := prefixEncodedLength xs j
  have hP : (encodedRows (encodedRows id) ((List.range (j+1)).map (fun k => xs.take k))).length≤(j+1)*(L+1) := by
    apply (encodedRows_length_le _ _ L ?_).trans_eq
    · simp only [List.length_map,List.length_range]
    · intro a ha
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp ha
      exact (prefixEncodedLength xs k).1
  rw [prefixIterate]
  simp only [prefixStateTape,List.length_append,List.length_map,Polynomial.eval_add,Polynomial.eval_pow,
    Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat,prefixStart]
  change (encodedRows id (xs.drop j)).length+(encodedRows id (xs.take j)).length+
    (encodedRows (encodedRows id) ((List.range (j+1)).map (fun k => xs.take k))).length≤
    (xs.length+(L+1)+2)^2+2*(xs.length+(L+1)+2)
  let N := xs.length+(L+1)+2
  have hl : L≤N := by dsimp [N]; omega
  have ht : (j+1)*(L+1)≤N*N := Nat.mul_le_mul (by dsimp [N]; omega) (by dsimp [N]; omega)
  rw [pow_two]
  change _≤N*N+2*N
  omega

private def prefixFuelCell {A : Type} (x : Option A) : Option (Option (PrefixCell A)) :=
  if x.isNone then some none else none

private theorem prefixFuel_exact {A : Type} (xs : List (List A)) :
    (encodedRows id xs).filterMap prefixFuelCell=List.replicate xs.length none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [encodedRows,List.flatMap_cons,List.filterMap_append,List.filterMap_map,Function.comp_def,id,
      prefixFuelCell,Option.isNone_some,Option.isNone_none,Bool.false_eq_true,ite_true,ite_false,List.filterMap_none,
      List.filterMap_cons,List.filterMap_nil,List.nil_append,List.length_cons,List.replicate_succ] at ih ⊢
    exact congrArg (none::·) ih

private noncomputable def prefixPrepare_polytime {A : Type} [Fintype A] :
    TM2ComputableInPolyTime (encodedRows (id : List A → _)) id
      (fun xs => List.replicate xs.length none++(prefixStateTape (prefixStart xs)).map some) := by
  let z : Option (PrefixCell A) := none
  let F := wordFilterMap_polytime prefixFuelCell z
  let G := wordFilterMap_polytime (fun x : Option A => some (some (.inl x) : Option (PrefixCell A))) z
  let H := machineCollect_polytime F G none z
  let J := machineComposition_polytime H (wordAppendOne_polytime (some (.inr (.inr none)) : Option (PrefixCell A))) z
  refine {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,outputsFun:=?_}
  intro p
  have h := J.outputsFun (encodedRows id p)
  simp only [Function.comp_def,prefixFuel_exact] at h
  simpa only [id,List.filterMap_eq_map',prefixStateTape,prefixStart,List.map_append,List.map_map,encodedRows,
    List.flatMap_nil,List.flatMap_cons,List.append_nil,List.nil_append,List.map_nil,List.map_cons,List.append_assoc,Function.comp_def] using h

/-- A finite machine creates the delimited prefix records with tape space
bounded quadratically in the original delimited input. -/
noncomputable def machineRecordPrefixes_polytime {A : Type} [Fintype A] :
    TM2ComputableInPolyTime (encodedRows (id : List A → _)) (encodedRows (encodedRows id)) recordPrefixes := by
  let P := prefixPrepare_polytime (A := A)
  let A₁ : TM2ComputableInPolyTime (encodedRows (id : List A → _))
      (fun xs : List (List A) => List.replicate xs.length none++(prefixStateTape (prefixStart xs)).map some) id :=
    {toTM2ComputableAux:=P.toTM2ComputableAux,time:=P.time,outputsFun:=P.outputsFun}
  let B := machineEncodedIteration_polytime (prefixStep_polytime (A := A)) (.inl none) List.length prefixStart
    ((Polynomial.X+2)^2+2*(Polynomial.X+2)) prefixWidth
  let D := wordFilterMap_polytime (fun x : PrefixCell A =>
    match x with | .inr (.inr y) => some y | _ => none) none
  let C : TM2ComputableInPolyTime (prefixStateTape (A := A)) (encodedRows (encodedRows id)) (fun s => s.2.2) := by
    refine {toTM2ComputableAux:=D.toTM2ComputableAux,time:=D.time,outputsFun:=?_}
    intro s
    simpa only [prefixStateTape,List.filterMap_append,List.filterMap_map,Function.comp_def,
      List.filterMap_none,List.filterMap_some,List.nil_append] using D.outputsFun (prefixStateTape s)
  let F := machineComposition_polytime (machineComposition_polytime A₁ B none) C (.inl none)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [Function.comp_def,id,prefixIterate,recordPrefixes] using F.outputsFun p

end QMA1D
