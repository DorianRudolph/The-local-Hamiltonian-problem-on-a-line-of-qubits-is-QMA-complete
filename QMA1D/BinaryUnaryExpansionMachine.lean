import QMA1D.TuringMachineRowFrame
import QMA1D.TuringMachineWordExpand
import QMA1D.BinaryRationalEncoding

/-! Expand a binary natural into unary. The caller supplies a unary size
bound on the result, so the certificate charges for the emitted word. -/

namespace QMA1D

open Turing

structure BoundedBinaryUnaryInput where
  digits : List Bool
  bound : ℕ
  fits : binaryValueLE digits ≤ bound

private abbrev ExpansionLetter := Unit ⊕ (Bool ⊕ Unit)
private abbrev ExpansionBuffer := ExpansionLetter ⊕ Unit

private structure ExpansionState where
  bound : ℕ
  remaining : List Bool
  accumulator : ℕ

private def expansionStateWord (s : ExpansionState) : List ExpansionLetter :=
  List.replicate s.bound (.inl ())++s.remaining.map (fun b => .inr (.inl b))++
    List.replicate s.accumulator (.inr (.inr ()))

private def expansionNext (s : ExpansionState) : ExpansionState :=
  match s.remaining with
  | [] => s
  | b::bs => ⟨s.bound,bs,2*s.accumulator+b.toNat⟩

private def expansionScan (seen : Option Bool) (x : ExpansionLetter) : Option Bool × Option ExpansionBuffer :=
  match x,seen with
  | .inr (.inl b),none => (some b,none)
  | _,_ => (seen,some (.inl x))

private def expansionScanEnd : Option Bool → Option ExpansionBuffer
  | some true => some (.inr ())
  | _ => none

private def expansionDouble : ExpansionBuffer → Option ExpansionLetter × Option ExpansionLetter
  | .inl (.inr (.inr ())) => (some (.inr (.inr ())),some (.inr (.inr ())))
  | .inr _ => (some (.inr (.inr ())),none)
  | .inl x => (some x,none)

/-- One scan consumes a digit and doubles the accumulated tally. -/
private theorem expansionStep_exact (s : ExpansionState) (h : s.remaining≠[]) :
    (columnScan expansionScan (fun v => (expansionScanEnd v).toList) none (expansionStateWord s)).flatMap
      (fun x => (expansionDouble x).1.toList++(expansionDouble x).2.toList)=expansionStateWord (expansionNext s) := by
  let z : ExpansionLetter := .inr (.inr ())
  have hs (b : Bool) (xs : List ExpansionLetter) :
      columnScan expansionScan (fun v => (expansionScanEnd v).toList) (some b) xs=
        xs.map Sum.inl++(expansionScanEnd (some b)).toList := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rcases x with a | b | a <;> exact congrArg (List.cons (.inl _)) ih
  have hp (n : ℕ) (xs : List ExpansionLetter) :
      columnScan expansionScan (fun v => (expansionScanEnd v).toList) none (List.replicate n (.inl ())++xs)=
        List.replicate n (Sum.inl (.inl ()))++columnScan expansionScan
          (fun v => (expansionScanEnd v).toList) none xs := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (List.cons (.inl (.inl ()))) ih
  have hx (n : ℕ) :
      (List.replicate n (.inl z : ExpansionBuffer)).flatMap
        (fun x => (expansionDouble x).1.toList++(expansionDouble x).2.toList)=List.replicate (2*n) z := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.flatMap_cons,ih,show 2*(n+1)=2*n+2 by omega,List.replicate_succ,List.replicate_succ]
      rfl
  have hc (bs : List Bool) :
      (bs.map (fun b => Sum.inl (.inr (.inl b)))).flatMap
        (fun x => (expansionDouble x).1.toList++(expansionDouble x).2.toList)=
      bs.map (fun b => .inr (.inl b)) := by
    induction bs with
    | nil => rfl
    | cons b bs ih => exact congrArg (List.cons (.inr (.inl b))) ih
  obtain ⟨n,d,k⟩ := s
  cases d with
  | nil => exact (h rfl).elim
  | cons b bs =>
    simp only [expansionStateWord,List.map_cons,List.append_assoc,List.cons_append,hp]
    change (List.replicate n (.inl (.inl ()) : ExpansionBuffer)++columnScan expansionScan (fun v => (expansionScanEnd v).toList)
      (some b) (bs.map (fun a => .inr (.inl a))++List.replicate k z)).flatMap _=_
    rw [hs]
    simp only [List.flatMap_append,List.map_append,List.map_map,Function.comp_def,List.map_replicate,hc,hx,
      expansionNext,expansionStateWord,z,List.replicate_add]
    have hn : (List.replicate n (.inl (.inl ()) : ExpansionBuffer)).flatMap
        (fun x => (expansionDouble x).1.toList++(expansionDouble x).2.toList)=List.replicate n (.inl ()) := by
      rw [List.flatMap_replicate]
      exact List.flatten_replicate_singleton
    rw [hn]
    cases b <;> simp only [expansionScanEnd,Option.toList,List.flatMap_nil,List.flatMap_cons,expansionDouble,
      List.append_nil,List.append_assoc,List.replicate_zero,List.replicate_one,Bool.toNat_false,Bool.toNat_true]

private def expansionStepWord (xs : List ExpansionLetter) : List ExpansionLetter :=
  (columnScan expansionScan (fun v => (expansionScanEnd v).toList) none xs).flatMap
    (fun x => (expansionDouble x).1.toList++(expansionDouble x).2.toList)

private theorem expansionStep_empty (n k : ℕ) :
    expansionStepWord (expansionStateWord ⟨n,[],k⟩)=expansionStateWord ⟨n,[],2*k⟩ := by
  have h (xs : List ExpansionLetter) (h : ∀ a∈xs, ∀ b : Bool, a≠.inr (.inl b)) :
      columnScan expansionScan (fun v => (expansionScanEnd v).toList) none xs=xs.map Sum.inl := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
      rcases a with u | b | u
      · exact congrArg (List.cons (.inl (.inl u))) ht
      · exact (h _ (List.mem_cons_self ..) b rfl).elim
      · exact congrArg (List.cons (.inl (.inr (.inr u)))) ht
  have he (k : ℕ) : (List.replicate k ([.inr (.inr ()),.inr (.inr ())] : List ExpansionLetter)).flatten=
      List.replicate (2*k) (.inr (.inr ())) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,List.flatten_cons,ih,show 2*(k+1)=2*k+2 by omega,List.replicate_succ,List.replicate_succ]
      rfl
  unfold expansionStepWord
  rw [h _]
  · simp only [expansionStateWord,List.map_nil,List.nil_append,List.map_append,List.map_replicate,
      List.flatMap_append,List.flatMap_replicate,expansionDouble,Option.toList,List.append_nil,
      List.singleton_append,List.flatten_replicate_singleton]
    rw [he]
  · simp [expansionStateWord]

private def expansionTotalNext (s : ExpansionState) : ExpansionState :=
  if s.remaining.isEmpty then ⟨s.bound,[],2*s.accumulator⟩ else expansionNext s

private noncomputable def expansionNext_polytime :
    TM2ComputableInPolyTime expansionStateWord expansionStateWord expansionTotalNext := by
  let F := columnScanOptional_polytime none expansionScan expansionScanEnd (.inr ())
  let G := machineComposition_polytime F (wordReverse_polytime (.inr () : ExpansionBuffer)) (.inr ())
  let H := machineComposition_polytime G (wordExpandTwo_polytime expansionDouble (.inl ())) (.inr ())
  refine {toTM2ComputableAux:=H.toTM2ComputableAux,time:=H.time,outputsFun:=?_}
  intro p
  have he : expansionStepWord (expansionStateWord p)=expansionStateWord (expansionTotalNext p) := by
    obtain ⟨n,ds,k⟩ := p
    cases ds with
    | nil => exact expansionStep_empty n k
    | cons b bs => exact expansionStep_exact ⟨n,b::bs,k⟩ (by simp)
  simp only [expansionStepWord] at he
  simpa only [Function.comp_def,List.reverse_reverse,he] using H.outputsFun (expansionStateWord p)

private def expansionStart (p : BoundedBinaryUnaryInput) : ExpansionState :=
  ⟨p.bound,p.digits.reverse,0⟩

private def readBigEndian (digits : List Bool) (start : ℕ) : ℕ :=
  digits.foldl (fun x b => 2*x+b.toNat) start

private theorem readBigEndian_ge (digits : List Bool) (start : ℕ) :
    start ≤ readBigEndian digits start := by
  induction digits generalizing start with
  | nil => exact le_rfl
  | cons b bs ih => exact (show start≤2*start+b.toNat by omega).trans (ih _)

private theorem readBigEndian_reverse (digits : List Bool) :
    readBigEndian digits.reverse 0=binaryValueLE digits := by
  induction digits with
  | nil => rfl
  | cons b ds ih =>
    rw [List.reverse_cons]
    simp only [readBigEndian,List.foldl_append,List.foldl_cons,List.foldl_nil,binaryValueLE] at ih ⊢
    omega

private theorem expansionIterate (s : ExpansionState) (j : ℕ) (h : j≤s.remaining.length) :
    (expansionTotalNext^[j]) s=
      ⟨s.bound,s.remaining.drop j,readBigEndian (s.remaining.take j) s.accumulator⟩ := by
  induction j generalizing s with
  | zero => rfl
  | succ j ih =>
    obtain ⟨n,ds,k⟩ := s
    cases ds with
    | nil => simp at h
    | cons b bs =>
      rw [Function.iterate_succ_apply]
      have h' : j≤bs.length := by simpa using h
      change (expansionTotalNext^[j]) ⟨n,bs,2*k+b.toNat⟩=
        ⟨n,(b::bs).drop (j+1),readBigEndian ((b::bs).take (j+1)) k⟩
      rw [ih ⟨n,bs,2*k+b.toNat⟩ h']
      rfl

private theorem expansionPrefix_le (digits : List Bool) (j : ℕ) :
    readBigEndian (digits.take j) 0≤readBigEndian digits 0 := by
  conv_rhs => rw [← List.take_append_drop j digits]
  simpa only [readBigEndian,List.foldl_append] using
    readBigEndian_ge (digits.drop j) (readBigEndian (digits.take j) 0)

private theorem expansionWidth (p : BoundedBinaryUnaryInput) (j : ℕ) (h : j≤p.digits.length) :
    (expansionStateWord ((expansionTotalNext^[j]) (expansionStart p))).length≤
      ((2*Polynomial.X : Polynomial ℕ).eval (p.digits.length+(expansionStateWord (expansionStart p)).length)) := by
  rw [expansionIterate (expansionStart p) j (by simpa only [expansionStart,List.length_reverse] using h)]
  have he := (expansionPrefix_le p.digits.reverse j).trans (le_of_eq (readBigEndian_reverse p.digits))
  have hd : (p.digits.reverse.drop j).length≤p.digits.length := by simp
  simp only [expansionStateWord,expansionStart,List.length_append,List.length_replicate,List.length_map,List.length_reverse,
    Nat.add_zero,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  have := p.fits
  omega

private def expansionFuelTape (p : BoundedBinaryUnaryInput) : List (Option ExpansionLetter) :=
  List.replicate p.digits.length none++(expansionStateWord (expansionStart p)).map some

private def expansionTallyCell : ExpansionLetter → Option Unit
  | .inr (.inr _) => some ()
  | _ => none

private noncomputable def expansionRun_polytime :
    TM2ComputableInPolyTime expansionFuelTape (fun n => List.replicate n ()) (fun p => binaryValueLE p.digits) := by
  let F := machineEncodedIteration_polytime expansionNext_polytime (.inl ()) (fun p => p.digits.length)
    expansionStart (2*Polynomial.X) expansionWidth
  let G := wordFilterMap_polytime expansionTallyCell ()
  let H : TM2ComputableInPolyTime expansionStateWord (fun xs => xs)
      (fun p => (expansionStateWord p).filterMap expansionTallyCell) :=
    {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=fun p => G.outputsFun (expansionStateWord p)}
  let J := machineComposition_polytime F H (.inl ())
  refine {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,outputsFun:=?_}
  intro p
  have he : (expansionStateWord ((expansionTotalNext^[p.digits.length]) (expansionStart p))).filterMap expansionTallyCell=
      List.replicate (binaryValueLE p.digits) () := by
    rw [expansionIterate (expansionStart p) p.digits.length (by simp [expansionStart])]
    simp only [expansionStart,← List.length_reverse (as := p.digits),List.take_length,List.drop_length,
      readBigEndian_reverse,expansionStateWord,List.map_nil,List.append_nil,List.nil_append,List.filterMap_append,
      List.filterMap_replicate,expansionTallyCell]
  simpa only [Function.comp_def,he,expansionFuelTape] using J.outputsFun p

def boundedBinaryUnaryTape (p : BoundedBinaryUnaryInput) : List (Unit ⊕ Bool) :=
  (List.replicate p.bound ()).map Sum.inl++p.digits.map Sum.inr

private def expansionBoundCell : Unit ⊕ Bool → Option (Option ExpansionLetter)
  | .inl _ => some (some (.inl ()))
  | _ => none

private def expansionFuelCell : Unit ⊕ Bool → Option (Option ExpansionLetter)
  | .inr _ => some none
  | _ => none

private def expansionDigitCell : Unit ⊕ Bool → Option (Option ExpansionLetter)
  | .inr b => some (some (.inr (.inl b)))
  | _ => none

private noncomputable def expansionPrepare_polytime :
    TM2ComputableInPolyTime boundedBinaryUnaryTape expansionFuelTape id := by
  let z : Unit ⊕ Bool := .inl ()
  let F := wordFilterMap_polytime expansionFuelCell none
  let G := wordFilterMap_polytime expansionBoundCell none
  let H := machineComposition_polytime (wordFilterMap_polytime expansionDigitCell none) (wordReverse_polytime none) none
  let N := machineFanout_polytime F (machineFanout_polytime G H z none none) z none (.inl none)
  let erase (a : Option ExpansionLetter ⊕ (Option ExpansionLetter ⊕ Option ExpansionLetter)) :
      Option (Option ExpansionLetter) := some (Sum.elim id (Sum.elim id id) a)
  let J := machineComposition_polytime N (wordFilterMap_polytime erase none) (.inl none)
  refine {toTM2ComputableAux:=J.toTM2ComputableAux,time:=J.time,outputsFun:=?_}
  intro p
  have hf : (boundedBinaryUnaryTape p).filterMap expansionFuelCell=List.replicate p.digits.length none := by
    simp only [boundedBinaryUnaryTape,List.map_replicate,List.filterMap_append,List.filterMap_map,Function.comp_def,
      expansionFuelCell,List.filterMap_replicate,List.filterMap_eq_map',List.map_const',List.nil_append]
  have hg : (boundedBinaryUnaryTape p).filterMap expansionBoundCell=List.replicate p.bound (some (.inl ())) := by
    simp only [boundedBinaryUnaryTape,List.map_replicate,List.filterMap_append,List.filterMap_map,Function.comp_def,
      expansionBoundCell,List.filterMap_replicate,List.filterMap_none,List.append_nil]
  have hh : (boundedBinaryUnaryTape p).filterMap expansionDigitCell=
      p.digits.map (fun b => some (.inr (.inl b))) := by
    simp only [boundedBinaryUnaryTape,List.map_replicate,List.filterMap_append,List.filterMap_map,Function.comp_def,
      expansionDigitCell,List.filterMap_replicate,List.filterMap_eq_map',List.nil_append]
  simpa only [Function.comp_def,erase,List.map_append,List.filterMap_append,List.filterMap_map,Sum.elim_inl,Sum.elim_inr,
    id,List.filterMap_some,hf,hg,hh,expansionFuelTape,expansionStart,expansionStateWord,List.replicate_zero,
    List.map_nil,List.append_nil,List.map_replicate,List.map_reverse,List.map_map,List.append_assoc,
    List.filterMap_reverse,List.filterMap_replicate,List.filterMap_eq_map'] using
    J.outputsFun (boundedBinaryUnaryTape p)

/-- Convert a bounded little-endian binary natural to a unary count. The
machine reads the binary digits and expands the count on its own tape. -/
noncomputable def boundedBinaryUnary_polytime :
    TM2ComputableInPolyTime boundedBinaryUnaryTape (fun n => List.replicate n ()) (fun p => binaryValueLE p.digits) := by
  let F := machineComposition_polytime expansionPrepare_polytime expansionRun_polytime none
  exact F

end QMA1D
