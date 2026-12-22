import QMA1D.BinaryPairedGCD
import QMA1D.BinaryCanonicalWord
import QMA1D.TuringMachineComposition

/-! Locally verified scans convert intermediate arithmetic results to canonical
least-significant-bit-first words. -/

namespace QMA1D

open Turing

private def filterWordLetter {α β : Type} (f : α → Option β) (_ : Unit) (b : α) : Unit × Option β :=
  ((),f b)

private theorem filterWordLetter_exact {α β : Type} (f : α → Option β) (xs : List α) :
    columnScan (filterWordLetter f) (fun _ => []) () xs=xs.filterMap f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : f a <;> simp [columnScan,filterWordLetter,ih,h]

/-- Reversing a word uses one linear stack scan. -/
noncomputable def wordReverse_polytime {α : Type} [Fintype α] (blank : α) :
    TM2ComputableInPolyTime (fun xs : List α => xs) (fun ys : List α => ys) List.reverse := by
  have he : (fun xs => (columnScan (filterWordLetter (some : α → Option α)) (fun _ => []) () xs).reverse) =
      List.reverse := by
    funext xs
    rw [filterWordLetter_exact]
    simp
  rw [← he]
  exact columnScanOptional_polytime () (filterWordLetter some) (fun _ => none) blank

/-- A word can filter and translate its letters in polynomial time. -/
noncomputable def wordFilterMap_polytime {α β : Type} [Fintype α] [Fintype β]
    (f : α → Option β) (blank : β) :
    TM2ComputableInPolyTime (fun xs : List α => xs) (fun ys : List β => ys) (List.filterMap f) := by
  let R := columnScanOptional_polytime () (filterWordLetter f) (fun _ => none) blank
  have he : List.reverse ∘ (fun xs => (columnScan (filterWordLetter f) (fun _ => []) () xs).reverse) =
      List.filterMap f := by
    funext xs
    simp only [Function.comp_apply,List.reverse_reverse,filterWordLetter_exact]
  rw [← he]
  exact machineComposition_polytime R (wordReverse_polytime blank) blank

noncomputable def binaryReverseWord_polytime :
    TM2ComputableInPolyTime (fun xs : List Bool => xs) (fun ys : List Bool => ys) List.reverse :=
  wordReverse_polytime false

private theorem copyWordWithLast_exact {α : Type} (last : α) (xs : List α) :
    columnScan (filterWordLetter some) (fun _ => [last]) () xs=xs++[last] := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [columnScan,filterWordLetter,Option.toList,List.nil_append,ih,List.cons_append]

noncomputable def wordAppendOne_polytime {α : Type} [Fintype α] (last : α) :
    TM2ComputableInPolyTime (fun xs : List α => xs) (fun ys : List α => ys) (fun xs => xs++[last]) := by
  let F := columnScan_polytime () (filterWordLetter some) (fun _ => last)
  let G := machineComposition_polytime F (wordReverse_polytime last) last
  have he : List.reverse ∘ (fun xs => (columnScan (filterWordLetter some) (fun _ => [last]) () xs).reverse) =
      (fun xs => xs++[last]) := by
    funext xs
    simp only [Function.comp_apply,List.reverse_reverse,copyWordWithLast_exact]
  exact he ▸ G

private def removeLeadingZeros (seen b : Bool) : Bool × Option Bool :=
  if seen || b then (true,some b) else (false,none)

private theorem removeLeadingZeros_exact (xs : List Bool) (seen : Bool) :
    columnScan removeLeadingZeros (fun _ => []) seen xs =
      if seen then xs else xs.dropWhile (!·) := by
  induction xs generalizing seen with
  | nil => cases seen <;> rfl
  | cons b xs ih =>
    cases seen <;> cases b <;> simp [columnScan,removeLeadingZeros,ih,List.dropWhile_cons]

private theorem canonical_reverse_drop (xs : List Bool) :
    (xs.reverse.dropWhile (!·)).reverse=binaryCanonicalWord xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.reverse_cons,List.dropWhile_append,binaryCanonicalWord]
    let r := xs.reverse.dropWhile (!·)
    have h : r.reverse=binaryCanonicalWord xs := ih
    change (if r.isEmpty then [a].dropWhile (!·) else r++[a]).reverse=_
    rw [← h]
    cases r with
    | nil => cases a <;> rfl
    | cons b rs => cases a <;> simp [List.reverse_append]

private noncomputable def trimMostSignificant_polytime :
    TM2ComputableInPolyTime (fun xs : List Bool => xs) (fun ys : List Bool => ys)
      (fun xs => (xs.dropWhile (!·)).reverse) := by
  rw [show (fun xs : List Bool => (xs.dropWhile (!·)).reverse) =
    (fun xs => (columnScan removeLeadingZeros (fun _ => []) false xs).reverse) from
    funext (fun xs => congrArg List.reverse (removeLeadingZeros_exact xs false).symm)]
  exact columnScanOptional_polytime false removeLeadingZeros (fun _ => none) false

/-- Canonicalization uses two linked scans and always emits the existing
`binaryCanonicalWord` representation. -/
noncomputable def binaryCanonicalWord_polytime :
    TM2ComputableInPolyTime (fun xs : List Bool => xs) (fun ys : List Bool => ys) binaryCanonicalWord := by
  rw [← funext canonical_reverse_drop]
  exact machineComposition_polytime binaryReverseWord_polytime trimMostSignificant_polytime false

private def prefixBits : List (Option Bool) → List Bool
  | some a::xs => a::prefixBits xs
  | _ => []

private def prefixBitsStep (active : Bool) (c : Option Bool) : Bool × Option Bool :=
  if active then (c.isSome,c) else (false,none)

private theorem prefixBitsScan_exact (xs : List (Option Bool)) (active : Bool) :
    columnScan prefixBitsStep (fun _ => []) active xs=if active then prefixBits xs else [] := by
  induction xs generalizing active with
  | nil => cases active <;> rfl
  | cons a xs ih =>
    cases active <;> cases a <;> simp [columnScan,prefixBitsStep,prefixBits,ih]

private noncomputable def prefixBitsReverse_polytime :
    TM2ComputableInPolyTime (fun xs : List (Option Bool) => xs) (fun ys : List Bool => ys)
      (fun xs => (prefixBits xs).reverse) := by
  rw [show (fun xs => (prefixBits xs).reverse)=
    (fun xs => (columnScan prefixBitsStep (fun _ => []) true xs).reverse) from
    funext (fun xs => congrArg List.reverse (prefixBitsScan_exact xs true).symm)]
  exact columnScanOptional_polytime true prefixBitsStep (fun _ => none) false

private theorem prefixBits_map_append (xs : List Bool) (rest : List (Option Bool)) :
    prefixBits (xs.map some++none::rest)=xs := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp only [List.map_cons,List.cons_append,prefixBits,ih]

/-- Read the least-significant-first quotient of a pair of binary words. -/
def binaryDivisionQuotientWord (xs : List (Bool × Bool)) : List Bool :=
  (binaryDivideColumns (xs.map Prod.snd) (xs.map Prod.fst)).quotient

noncomputable def binaryDivisionQuotientWord_polytime :
    TM2ComputableInPolyTime (fun xs : List (Bool × Bool) => xs) (fun ys : List Bool => ys)
      binaryDivisionQuotientWord := by
  have he : (fun xs => (prefixBits (binaryDivisionColumnsWord xs)).reverse)=binaryDivisionQuotientWord := by
    funext xs
    let r := binaryDivideColumns (xs.map Prod.snd) (xs.map Prod.fst)
    change (prefixBits ((r.quotient.map some).reverse++none::(r.remainder.map some).reverse)).reverse=r.quotient
    rw [← List.map_reverse,prefixBits_map_append,List.reverse_reverse]
  rw [← he]
  exact machineComposition_polytime binaryDivisionColumns_polytime prefixBitsReverse_polytime none

/-- Read the least-significant-first root of a word given in base-four columns. -/
def binarySquareRootDigits (xs : List (Bool × Bool)) : List Bool :=
  (binarySquareRoot xs).root

noncomputable def binarySquareRootDigits_polytime :
    TM2ComputableInPolyTime (fun xs : List (Bool × Bool) => xs) (fun ys : List Bool => ys)
      binarySquareRootDigits := by
  have he : (fun xs => (prefixBits (binarySquareRootWord xs)).reverse)=binarySquareRootDigits := by
    funext xs
    let r := binarySquareRoot xs
    change (prefixBits ((r.root.map some).reverse++none::(r.remainder.map some).reverse)).reverse=r.root
    rw [← List.map_reverse,prefixBits_map_append,List.reverse_reverse]
  rw [← he]
  exact machineComposition_polytime binarySquareRootWord_polytime prefixBitsReverse_polytime none

/-- GCD returns its canonical binary representation under the same time model. -/
noncomputable def binaryCanonicalGCDWord_polytime :
    TM2ComputableInPolyTime (fun xs : List (Bool × Bool) => xs) (fun ys : List Bool => ys)
      (fun xs => binaryCanonicalWord (binaryPairedGCDWord xs)) :=
  machineComposition_polytime binaryPairedGCDWord_polytime binaryCanonicalWord_polytime false

end QMA1D
