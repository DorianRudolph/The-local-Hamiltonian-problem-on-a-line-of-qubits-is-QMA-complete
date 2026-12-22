import QMA1D.BinaryRationalAddMachine
import QMA1D.BinaryRationalFloor

/-! A signed quotient and a nonzero-remainder flag determine the correction
used when flooring a negative rational. -/

namespace QMA1D

open Turing

private abbrev Column := Bool × Bool
abbrev RationalFloorLetter := Bool ⊕ Column
private abbrev FloorTraceLetter := RationalFloorLetter ⊕ Option Bool
private abbrev FloorDigit := Bool ⊕ (Bool × Bool)
private abbrev FloorState := Bool × Bool × Bool

def binaryRationalFloorInput (q : BinaryRational) : List RationalFloorLetter :=
  .inl q.numerator.negative::(binaryPadColumns q.numerator.magnitude q.denominator).map Sum.inr

private def floorColumn : RationalFloorLetter → Option Column
  | .inl _ => none
  | .inr c => some c

private def floorRead (s : FloorState) (c : FloorTraceLetter) : FloorState × Option FloorDigit :=
  match c with
  | .inl (.inl sign) => ((sign,s.2),none)
  | .inl (.inr _) => (s,none)
  | .inr none => ((s.1,false,s.2.2),none)
  | .inr (some b) =>
    if s.2.1 then (s,some (.inl b))
    else ((s.1,false,s.2.2 || b),none)

private def floorHeader (s : FloorState) : FloorDigit := .inr (s.1,s.1 && s.2.2)
private def floorScan (xs : List FloorTraceLetter) : List FloorDigit :=
  (columnScan floorRead (fun s => [floorHeader s]) (false,true,false) xs).reverse

private def quotientTrace (xs : List RationalFloorLetter) : List FloorTraceLetter :=
  xs.map Sum.inl++(binaryDivisionColumnsWord (xs.filterMap floorColumn)).map Sum.inr

private noncomputable def floorPrepare_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalFloorLetter => xs) (fun ys : List FloorDigit => ys)
      (floorScan ∘ quotientTrace) := by
  let A := machineComposition_polytime (wordFilterMap_polytime floorColumn (false,false))
    binaryDivisionColumns_polytime (false,false)
  let B := machineKeepInput_polytime A (.inl false) none
  let C := columnScan_polytime (false,true,false) floorRead floorHeader
  exact machineComposition_polytime B C (.inr none)

private def addOneBit (c : Bool) : List Bool → List Bool
  | [] => if c then [true] else []
  | b::bs => (b ^^ c)::addOneBit (b && c) bs

private theorem addOneBit_value (c : Bool) (xs : List Bool) :
    binaryValueLE (addOneBit c xs)=binaryValueLE xs+c.toNat := by
  induction xs generalizing c with
  | nil => cases c <;> decide
  | cons b xs ih =>
    rw [addOneBit,binaryValueLE,ih,binaryValueLE]
    cases c <;> cases b <;> simp <;> omega

private def floorCarry (c : Bool) (a : FloorDigit) : Bool × Option RationalWordLetter :=
  match a with
  | .inr (sign,inc) => (inc,some (.inr sign))
  | .inl b => (b && c,some (.inl (.inl (b ^^ c))))

private def floorCarryEnd (c : Bool) : Option RationalWordLetter :=
  if c then some (.inl (.inl true)) else none

private def floorCarryWord (xs : List FloorDigit) : List RationalWordLetter :=
  columnScan floorCarry (fun c => (floorCarryEnd c).toList) false xs

private noncomputable def floorCarryWord_polytime :
    TM2ComputableInPolyTime (fun xs : List FloorDigit => xs) (fun ys : List RationalWordLetter => ys)
      floorCarryWord := by
  let A := columnScanOptional_polytime false floorCarry floorCarryEnd (.inr false)
  let B := machineComposition_polytime A (wordReverse_polytime (.inr false : RationalWordLetter)) (.inr false)
  have he : List.reverse ∘ (fun xs => (floorCarryWord xs).reverse)=floorCarryWord := by
    funext xs
    exact List.reverse_reverse _
  exact he ▸ B

private theorem floorCarryDigits (xs : List Bool) (c : Bool) :
    columnScan floorCarry (fun c => (floorCarryEnd c).toList) c (xs.map Sum.inl)=
      (addOneBit c xs).map (fun b => .inl (.inl b)) := by
  induction xs generalizing c with
  | nil => cases c <;> rfl
  | cons b xs ih =>
    rw [List.map_cons,columnScan,floorCarry]
    rw [ih]
    rfl

private def floorWord (xs : List RationalFloorLetter) : List RationalWordLetter :=
  normalizeRationalWord (floorCarryWord (floorScan (quotientTrace xs))++[.inl (.inr true)])

private noncomputable def floorWord_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalFloorLetter => xs) (fun ys : List RationalWordLetter => ys) floorWord := by
  let A := machineComposition_polytime floorPrepare_polytime floorCarryWord_polytime (.inl false)
  let B := machineComposition_polytime A (wordAppendOne_polytime (.inl (.inr true) : RationalWordLetter)) (.inr false)
  exact machineComposition_polytime B normalizeRationalWord_polytime (.inr false)

private theorem floorScan_original (cols : List Column) (rest : List FloorTraceLetter) (s : FloorState) :
    columnScan floorRead (fun t => [floorHeader t]) s ((cols.map (fun x => .inl (.inr x)))++rest)=
      columnScan floorRead (fun t => [floorHeader t]) s rest := by
  induction cols with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,List.cons_append,columnScan,floorRead,Option.toList,List.nil_append,ih]

private theorem floorScan_remainder (rem : List Bool) (sign seen : Bool) :
    columnScan floorRead (fun t => [floorHeader t]) (sign,false,seen) (rem.map (fun b => .inr (some b))) =
      [Sum.inr (sign,sign && (seen || rem.any id))] := by
  induction rem generalizing seen with
  | nil => cases seen <;> rfl
  | cons a xs ih =>
    simp only [List.map_cons,columnScan,floorRead,Bool.false_eq_true,ite_false,Option.toList,
      List.nil_append,ih,List.any_cons,id,Bool.or_assoc]

private theorem floorScan_quotient (qs rem : List Bool) (sign : Bool) :
    columnScan floorRead (fun t => [floorHeader t]) (sign,true,false)
      (qs.map (fun b => .inr (some b))++Sum.inr none::rem.map (fun b => .inr (some b))) =
      qs.map Sum.inl++[Sum.inr (sign,sign && rem.any id)] := by
  induction qs with
  | nil =>
    simp only [List.map_nil,List.nil_append,columnScan,floorRead,Option.toList]
    simpa only [Bool.false_or] using floorScan_remainder rem sign false
  | cons a xs ih =>
    simp only [List.map_cons,List.cons_append,columnScan,floorRead,ite_true,Option.toList,List.nil_append,ih]

private theorem binaryZero_any (xs : List Bool) : xs.any id= !binaryZero xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a <;> simp only [binaryZero,List.any_cons,id,List.all_cons,Bool.not_false,Bool.not_true,
      Bool.true_and,Bool.false_and,Bool.false_or,Bool.true_or]
    exact ih

private theorem binaryZero_reverse (xs : List Bool) : binaryZero xs.reverse=binaryZero xs := by
  simp only [binaryZero,List.all_reverse]

private theorem floorPrepare_exact (q : BinaryRational) :
    let cs := binaryPadColumns q.numerator.magnitude q.denominator
    let d := binaryDivideColumns (cs.map Prod.snd) (cs.map Prod.fst)
    floorScan (quotientTrace (binaryRationalFloorInput q))=
      Sum.inr (q.numerator.negative,q.numerator.negative && !binaryZero d.remainder)::d.quotient.map Sum.inl := by
  intro cs d
  let sign := q.numerator.negative
  have hc : (binaryRationalFloorInput q).filterMap floorColumn=cs := by
    simp only [binaryRationalFloorInput,List.filterMap_cons,floorColumn,Option.elim,List.filterMap_map,Function.comp_def,cs]
    simp
  unfold floorScan quotientTrace
  rw [hc]
  have hd : binaryDivisionColumnsWord cs=d.quotient.reverse.map some++none::d.remainder.reverse.map some := by
    change (d.quotient.map some).reverse++none::(d.remainder.map some).reverse=_
    simp only [List.map_reverse]
  rw [hd]
  simp only [binaryRationalFloorInput,List.map_cons,List.map_map,Function.comp_def,List.cons_append,
    columnScan,floorRead,Option.toList,List.nil_append]
  rw [floorScan_original]
  simp only [List.map_append,List.map_map,List.map_cons,Function.comp_def]
  rw [floorScan_quotient]
  simp only [List.reverse_append,List.map_reverse,List.reverse_reverse,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.singleton_append,binaryZero_any,binaryZero_reverse]

private theorem floorWord_exact (q : BinaryRational) (hp : 0<binaryValueLE q.denominator) :
    floorWord (binaryRationalFloorInput q)=binaryRationalWord q.floorRational.1 := by
  let cs := binaryPadColumns q.numerator.magnitude q.denominator
  let d := binaryDivideColumns (cs.map Prod.snd) (cs.map Prod.fst)
  let d₀ := binaryDivideColumns q.denominator q.numerator.magnitude
  let c := q.numerator.negative && !binaryZero d.remainder
  let y : BinaryRational := ⟨⟨q.numerator.negative,addOneBit c d.quotient⟩,[true]⟩
  have he := floorPrepare_exact q
  change floorScan (quotientTrace (binaryRationalFloorInput q))=Sum.inr (q.numerator.negative,c)::d.quotient.map Sum.inl at he
  have hword : floorCarryWord (floorScan (quotientTrace (binaryRationalFloorInput q)))++[.inl (.inr true)]=
      binaryRationalWord y := by
    rw [he,floorCarryWord,columnScan,floorCarry,floorCarryDigits]
    rfl
  have hPos : 0<binaryValueLE (cs.map Prod.snd) := (binaryPadColumns_value ..).2.symm ▸ hp
  have he₁ : binaryValueLE d.quotient=binaryValueLE d₀.quotient := by
    change binaryValueLE (binaryDivideColumns (cs.map Prod.snd) (cs.map Prod.fst)).quotient=
      binaryValueLE (binaryDivideColumns q.denominator q.numerator.magnitude).quotient
    rw [binaryDivision_quotient _ _ hPos,binaryDivision_quotient _ _ hp,
      (binaryPadColumns_value ..).1,(binaryPadColumns_value ..).2]
  have he₂ : binaryValueLE d.remainder=binaryValueLE d₀.remainder := by
    change binaryValueLE (binaryDivideColumns (cs.map Prod.snd) (cs.map Prod.fst)).remainder=
      binaryValueLE (binaryDivideColumns q.denominator q.numerator.magnitude).remainder
    rw [binaryDivideColumns_remainder _ _ hPos,binaryDivideColumns_remainder _ _ hp,
      (binaryPadColumns_value ..).1,(binaryPadColumns_value ..).2]
  have hc : c=(q.numerator.negative && !binaryZero d₀.remainder) := by
    have hr : binaryZero d.remainder=binaryZero d₀.remainder := by
      exact Bool.eq_iff_iff.mpr (by rw [binaryZero_spec,binaryZero_spec,he₂])
    simp only [c,hr]
  have hy : 0<binaryValueLE y.denominator := by change 0<binaryValueLE [true]; decide
  have hN := binaryRationalNormalize_values y.numerator.magnitude y.denominator hy
  have hv : binaryValueLE (y.normalize.1.numerator.magnitude)=binaryValueLE y.numerator.magnitude := by
    rw [BinaryRational.normalize]
    simp only [binaryCanonicalWord_value]
    simpa only [y,binaryValueLE,Bool.toNat_true,Nat.mul_zero,Nat.add_zero,Nat.gcd_one_right,Nat.div_one] using hN.1
  have hd : binaryValueLE (y.normalize.1.denominator)=1 := by
    rw [BinaryRational.normalize]
    simp only [binaryCanonicalWord_value]
    simpa only [y,binaryValueLE,Bool.toNat_true,Nat.mul_zero,Nat.add_zero,Nat.gcd_one_right,Nat.div_one] using hN.2
  have hq : binaryValueLE y.numerator.magnitude=binaryValueLE q.floorRational.1.numerator.magnitude := by
    change binaryValueLE (addOneBit c d.quotient)=_
    rw [addOneBit_value,he₁,hc]
    unfold BinaryRational.floorRational BinaryRational.floor
    dsimp only
    rw [binaryCanonicalWord_value]
    change binaryValueLE d₀.quotient+(q.numerator.negative && !binaryZero d₀.remainder).toNat=
      binaryValueLE (if q.numerator.negative && !binaryZero d₀.remainder then
        binaryAddLE false (binaryPadColumns d₀.quotient [true]) else d₀.quotient)
    cases h : q.numerator.negative && !binaryZero d₀.remainder
    · simp [h]
    · simp only [h,ite_true,Bool.toNat_true,binaryAddLE_value,Bool.toNat_false,Nat.zero_add,
        (binaryPadColumns_value ..).1,(binaryPadColumns_value ..).2]
      rfl
  have hn : y.normalize.1.numerator.magnitude=q.floorRational.1.numerator.magnitude := by
    have h := binaryCanonicalWord_eq_of_value _ _ (hv.trans hq)
    rw [q.floorRational_canonical] at h
    simpa only [BinaryRational.normalize,binaryCanonicalWord_idempotent] using h
  have hden : y.normalize.1.denominator=q.floorRational.1.denominator := by
    change y.normalize.1.denominator=[true]
    have h := binaryCanonicalWord_eq_of_value _ [true] (hd.trans (show 1=binaryValueLE [true] by decide))
    simpa only [BinaryRational.normalize,binaryCanonicalWord_idempotent,show binaryCanonicalWord [true]=[true] by rfl] using h
  unfold floorWord
  rw [hword,normalizeRationalWord_exact _ hy]
  simp only [binaryRationalWord,hn,hden] <;> rfl

/-- The floor primitive emits the rational integer used by the register evaluator. -/
noncomputable def binaryRationalFloor_polytime :
    TM2ComputableInPolyTime
      (fun q : {q : BinaryRational // 0<binaryValueLE q.denominator} => binaryRationalFloorInput q.val)
      binaryRationalWord (fun q => q.val.floorRational.1) := by
  let F := floorWord_polytime
  refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
  intro q
  have h := F.outputsFun (binaryRationalFloorInput q.val)
  simpa only [floorWord_exact q.val q.property] using h

end QMA1D
