import QMA1D.BinarySignedArithmetic
import QMA1D.BinaryCanonicalMachine

/-! Signed addition with a finite comparison state and a final selection. The
first input column records both signs. The first output letter records the sign
of the result. -/

namespace QMA1D

open Turing

private abbrev Column := Bool × Bool
private abbrev Triple := Bool × Bool × Bool
private abbrev Header := Column × Triple
private abbrev Candidate := Triple ⊕ Header
private abbrev CandidateState := Bool × Header

private def candidateStep (c : Triple) (p : Column) : Triple × Triple :=
  let a := binaryAddLE c.1 [p]
  let b := binarySubtractColumns c.2.1 [p]
  let d := binarySubtractColumns c.2.2 [(p.2,p.1)]
  ((a.getLast?.getD false,b.2,d.2),(a.head?.getD false,b.1.head?.getD false,d.1.head?.getD false))

private def candidates : Triple → List Column → List Triple × Triple
  | c, [] => ([],c)
  | c, a::xs =>
    let t := candidateStep c a
    let r := candidates t.1 xs
    (t.2::r.1,r.2)

private def candidateScanStep (s : CandidateState) (p : Column) : CandidateState × Option Candidate :=
  if s.1 then
    let t := candidateStep s.2.2 p
    ((true,s.2.1,t.1),some (.inl t.2))
  else ((true,p,(false,false,false)),none)

private def candidateEnd (s : CandidateState) : Candidate := .inr s.2

private theorem candidateScan_exact (sign : Column) (c : Triple) (xs : List Column) :
    columnScan candidateScanStep (fun s => [candidateEnd s]) (true,sign,c) xs =
      (candidates c xs).1.map Sum.inl++[.inr (sign,(candidates c xs).2)] := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    rw [columnScan,candidateScanStep,if_pos rfl]
    simp only [Option.toList,List.nil_append,ih,candidates,List.map_cons,List.cons_append]

private def initialCandidate : CandidateState := (false,(false,false),(false,false,false))

private theorem candidates_add_rec (c : Triple) (p : Column) (xs : List Column) :
    binaryAddLE c.1 (p::xs)=(candidateStep c p).2.1::binaryAddLE (candidateStep c p).1.1 xs := by
  obtain ⟨a,b⟩ := p
  rcases c with ⟨c,d,e⟩
  cases a <;> cases b <;> cases c <;> rfl

private theorem candidates_sub_rec (c : Triple) (p : Column) (xs : List Column) :
    let q := binarySubtractColumns (candidateStep c p).1.2.1 xs
    binarySubtractColumns c.2.1 (p::xs)=((candidateStep c p).2.2.1::q.1,q.2) := by
  obtain ⟨a,b⟩ := p
  rcases c with ⟨c,d,e⟩
  cases a <;> cases b <;> cases d <;> rfl

private def swapColumn (p : Column) : Column := (p.2,p.1)

private theorem candidates_reverse_rec (c : Triple) (p : Column) (xs : List Column) :
    let q := binarySubtractColumns (candidateStep c p).1.2.2 (xs.map swapColumn)
    binarySubtractColumns c.2.2 ((p::xs).map swapColumn)=((candidateStep c p).2.2.2::q.1,q.2) := by
  obtain ⟨a,b⟩ := p
  rcases c with ⟨c,d,e⟩
  cases a <;> cases b <;> cases e <;> rfl

private def middle (c : Triple) : Bool := c.2.1
private def last (c : Triple) : Bool := c.2.2

private theorem candidates_exact (c : Triple) (xs : List Column) :
    let r := candidates c xs
    (r.1.map Prod.fst++[r.2.1]=binaryAddLE c.1 xs) ∧
    (r.1.map middle,r.2.2.1)=binarySubtractColumns c.2.1 xs ∧
    (r.1.map last,r.2.2.2)=binarySubtractColumns c.2.2 (xs.map swapColumn) := by
  induction xs generalizing c with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons p xs ih =>
    let t := candidateStep c p
    let r := candidates t.1 xs
    have h := ih t.1
    change (t.2.1::(r.1.map Prod.fst++[r.2.1])=binaryAddLE c.1 (p::xs)) ∧
      (t.2.2.1::r.1.map middle,r.2.2.1)=binarySubtractColumns c.2.1 (p::xs) ∧
      (t.2.2.2::r.1.map last,r.2.2.2)=binarySubtractColumns c.2.2 ((p::xs).map swapColumn)
    rw [candidates_add_rec,candidates_sub_rec,candidates_reverse_rec]
    obtain ⟨h₁,h₂,h₃⟩ := h
    rw [h₁]
    exact ⟨rfl,
      congrArg (fun q : List Bool × Bool => (t.2.2.1::q.1,q.2)) h₂,
      congrArg (fun q : List Bool × Bool => (t.2.2.2::q.1,q.2)) h₃⟩

private abbrev Choice := Bool × Bool × Bool

private def selectedBit (s : Choice) (v : Triple) : Bool :=
  if s.1 then v.1 else if s.2.1 then v.2.2 else v.2.1

private def selectStep (s : Choice) (a : Candidate) : Choice × Option (Bool ⊕ Bool) :=
  match a with
  | .inl v => (s,some (.inl (selectedBit s v)))
  | .inr (sign,c) =>
    if sign.1=sign.2 then ((true,false,sign.1),some (.inl c.1))
    else ((false,c.2.1,if c.2.1 then sign.2 else sign.1),none)

private def selectEnd (s : Choice) : Bool ⊕ Bool := .inr s.2.2

private theorem selectCandidates_exact (s : Choice) (xs : List Triple) :
    columnScan selectStep (fun t => [selectEnd t]) s (xs.map Sum.inl) =
      xs.map (fun v => Sum.inl (selectedBit s v))++[selectEnd s] := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons,columnScan,selectStep,Option.toList,List.nil_append,ih,List.cons_append]

def signedWord (x : BinaryInteger) : List (Bool ⊕ Bool) :=
  .inr x.negative::x.magnitude.map Sum.inl

private def signedCandidateOutput (xs : List Column) : List Candidate :=
  (columnScan candidateScanStep (fun s => [candidateEnd s]) initialCandidate xs).reverse

private def signedCandidateSelect (xs : List Candidate) : List (Bool ⊕ Bool) :=
  (columnScan selectStep (fun s => [selectEnd s]) (false,false,false) xs).reverse

def signedAdditionWord (xs : List Column) : List (Bool ⊕ Bool) :=
  signedCandidateSelect (signedCandidateOutput xs)

noncomputable def signedAdditionWord_polytime :
    TM2ComputableInPolyTime (fun xs : List Column => xs) (fun ys : List (Bool ⊕ Bool) => ys) signedAdditionWord :=
  machineComposition_polytime
    (columnScan_polytime initialCandidate candidateScanStep candidateEnd)
    (columnScan_polytime (false,false,false) selectStep selectEnd)
    (Sum.inl (false,false,false))

private theorem swapPadColumns (xs ys : List Bool) :
    (binaryPadColumns xs ys).map swapColumn=binaryPadColumns ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [binaryPadColumns,List.map_map,Function.comp_def,swapColumn]
  | cons a xs ih => cases ys <;> simp [binaryPadColumns,List.map_map,Function.comp_def,swapColumn,ih]

theorem signedAdditionWord_exact (x y : BinaryInteger) :
    signedAdditionWord ((x.negative,y.negative)::binaryPadColumns x.magnitude y.magnitude)=
      signedWord (x.add y).1 := by
  let bs := binaryPadColumns x.magnitude y.magnitude
  let c : Triple := (false,false,false)
  let r := candidates c bs
  have hr := candidates_exact c bs
  have ha : r.1.map Prod.fst++[r.2.1]=binaryAddLE false bs := hr.1
  have hb : (r.1.map middle,r.2.2.1)=binarySubtractColumns false bs := hr.2.1
  have hc : (r.1.map last,r.2.2.2)=binarySubtractColumns false (binaryPadColumns y.magnitude x.magnitude) := by
    have h := hr.2.2
    rw [swapPadColumns] at h
    exact h
  have h0 : signedCandidateOutput ((x.negative,y.negative)::bs)=
      Sum.inr ((x.negative,y.negative),r.2)::r.1.reverse.map Sum.inl := by
    change (columnScan candidateScanStep (fun s => [candidateEnd s]) (true,(x.negative,y.negative),c) bs).reverse=_
    rw [candidateScan_exact]
    simp only [List.reverse_append,List.map_reverse,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append]
    rfl
  unfold signedAdditionWord
  rw [h0]
  by_cases hs : x.negative=y.negative
  · have h : signedCandidateSelect (Sum.inr ((x.negative,y.negative),r.2)::r.1.reverse.map Sum.inl) =
        Sum.inr x.negative::(r.1.map Prod.fst++[r.2.1]).map Sum.inl := by
      unfold signedCandidateSelect
      simp only [columnScan,selectStep,if_pos hs,Option.toList,List.nil_append,selectCandidates_exact]
      simp only [selectEnd,selectedBit,ite_true,List.reverse_cons,List.reverse_append,List.map_reverse,List.reverse_reverse,
        List.reverse_nil,List.nil_append,List.map_append,List.map_cons,List.map_nil,List.append_assoc,List.map_map,
        Function.comp_def,List.singleton_append,List.cons_append]
    rw [h,ha]
    simp only [BinaryInteger.add,hs,ite_true,signedWord,bs]
  · have hb' : (binarySubtractColumns false bs).2=r.2.2.1 := (congrArg Prod.snd hb).symm
    rw [BinaryInteger.add,if_neg hs]
    change signedCandidateSelect _ =
      signedWord ((if (binarySubtractColumns false bs).2 then _ else _) : BinaryInteger × ℕ).1
    rw [hb']
    cases he : r.2.2.1
    · have h : (binarySubtractColumns false bs).1=r.1.map middle := (congrArg Prod.fst hb).symm
      rw [if_neg Bool.false_ne_true,h]
      unfold signedCandidateSelect signedWord
      simp only [columnScan,selectStep,if_neg hs,he,Bool.false_eq_true,ite_false,Option.toList,List.nil_append,selectCandidates_exact]
      simp only [selectEnd,selectedBit,Bool.false_eq_true,ite_false,List.reverse_append,List.map_reverse,List.reverse_reverse,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append,List.map_map,Function.comp_def,middle]
    · have h : (binarySubtractColumns false (binaryPadColumns y.magnitude x.magnitude)).1=r.1.map last :=
        (congrArg Prod.fst hc).symm
      rw [if_pos rfl,h]
      unfold signedCandidateSelect signedWord
      simp only [columnScan,selectStep,if_neg hs,he,ite_false,ite_true,Option.toList,List.nil_append,selectCandidates_exact]
      simp only [selectEnd,selectedBit,Bool.false_eq_true,ite_false,ite_true,List.reverse_append,List.map_reverse,List.reverse_reverse,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.singleton_append,List.map_map,Function.comp_def,last]

def binarySignedPairWord (x y : BinaryInteger) : List Column :=
  (x.negative,y.negative)::binaryPadColumns x.magnitude y.magnitude

/-- Signed addition uses two scans and emits the same sign and magnitude as
the binary arithmetic evaluator. -/
noncomputable def binarySignedAdd_polytime :
    TM2ComputableInPolyTime
      (fun p : BinaryInteger × BinaryInteger => binarySignedPairWord p.1 p.2)
      signedWord (fun p => (p.1.add p.2).1) := by
  let F := signedAdditionWord_polytime
  refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (binarySignedPairWord p.1 p.2)
  simpa only [binarySignedPairWord,signedAdditionWord_exact] using h

end QMA1D
