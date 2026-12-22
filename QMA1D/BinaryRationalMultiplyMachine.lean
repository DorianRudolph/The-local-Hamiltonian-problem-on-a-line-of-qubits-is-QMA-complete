import QMA1D.BinaryRationalArithmetic
import QMA1D.BinaryRationalNormalizeMachine
import QMA1D.TuringMachineTaggedMap

/-! A polynomial-time machine for multiplication of binary rationals with
positive denominators. -/

namespace QMA1D

open Turing

private abbrev Column := Bool × Bool
abbrev RationalProductLetter := (Column ⊕ Column) ⊕ Column
abbrev RationalWordLetter := (Bool ⊕ Bool) ⊕ Bool

def binaryRationalWord (x : BinaryRational) : List RationalWordLetter :=
  .inr x.numerator.negative ::
    (x.numerator.magnitude.map (Sum.inl ∘ Sum.inl)++x.denominator.map (Sum.inl ∘ Sum.inr))

def binaryRationalProductInput (x y : BinaryRational) : List RationalProductLetter :=
  .inr (x.numerator.negative,y.numerator.negative) ::
    ((binaryPadColumns x.numerator.magnitude y.numerator.magnitude).map (Sum.inl ∘ Sum.inl)++
      (binaryPadColumns x.denominator y.denominator).map (Sum.inl ∘ Sum.inr))

def multiplyMagnitudeWord (xs : List Column) : List Bool :=
  (binaryMultiplyColumns (xs.map Prod.fst) (xs.map Prod.snd)).1

private def magnitudeParts (xs : List RationalProductLetter) : List (Column ⊕ Column) :=
  xs.filterMap (Sum.elim some (fun _ => none))

private def magnitudeProducts (xs : List (Column ⊕ Column)) : List (Bool ⊕ Bool) :=
  (multiplyMagnitudeWord (taggedLeft xs)).map Sum.inl++(multiplyMagnitudeWord (taggedRight xs)).map Sum.inr

def trimRationalParts (xs : List (Bool ⊕ Bool)) : List (Bool ⊕ Bool) :=
  (binaryCanonicalWord (taggedLeft xs)).map Sum.inl++(binaryCanonicalWord (taggedRight xs)).map Sum.inr

private def partsProduct (xs : List RationalProductLetter) : List (Bool ⊕ Bool) :=
  trimRationalParts (binaryPairedNormalizeWord (taggedPadZip false false (magnitudeProducts (magnitudeParts xs))))

private noncomputable def partsProduct_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalProductLetter => xs) (fun ys : List (Bool ⊕ Bool) => ys) partsProduct := by
  let A := wordFilterMap_polytime (Sum.elim some (fun _ : Column => none)) (Sum.inl (false,false) : Column ⊕ Column)
  let B := machineTaggedMap_polytime binaryMultiplicationColumns_polytime binaryMultiplicationColumns_polytime
    (false,false) (false,false) false false
  let C := machineComposition_polytime A B (Sum.inl (false,false) : Column ⊕ Column)
  let D := machineComposition_polytime C (taggedPadZip_polytime false false) (Sum.inl false)
  let E := machineComposition_polytime D binaryPairedNormalizeWord_polytime (false,false)
  let F := machineTaggedMap_polytime binaryCanonicalWord_polytime binaryCanonicalWord_polytime false false false false
  exact machineComposition_polytime E F (Sum.inl false)

private def encodeProductResult : RationalProductLetter ⊕ (Bool ⊕ Bool) → Option RationalWordLetter
  | .inl (.inr s) => some (.inr (s.1 ^^ s.2))
  | .inl (.inl _) => none
  | .inr x => some (.inl x)

private def productWord (xs : List RationalProductLetter) : List RationalWordLetter :=
  (xs.map Sum.inl++(partsProduct xs).map Sum.inr).filterMap encodeProductResult

private noncomputable def productWord_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalProductLetter => xs) (fun ys : List RationalWordLetter => ys) productWord := by
  let F := machineKeepInput_polytime partsProduct_polytime (.inr (false,false)) (.inl false)
  let G := wordFilterMap_polytime encodeProductResult (.inr false)
  exact machineComposition_polytime F G (Sum.inr (.inl false))

theorem binaryCanonicalWord_eq_of_value (xs ys : List Bool) (h : binaryValueLE xs=binaryValueLE ys) :
    binaryCanonicalWord xs=binaryCanonicalWord ys := by
  have hva := binaryCanonicalWord_value xs
  have hvb := binaryCanonicalWord_value ys
  have he : binaryValueLE (binaryCanonicalWord xs)=binaryValueLE (binaryCanonicalWord ys) :=
    hva.trans (h.trans hvb.symm)
  have hl : (binaryCanonicalWord xs).length≤(binaryCanonicalWord ys).length :=
    binaryCanonicalWord_fits ((binaryCanonicalWord_value xs).symm ▸
      (he.symm ▸ binaryValueLE_lt_radix (binaryCanonicalWord ys)))
  have hr : (binaryCanonicalWord ys).length≤(binaryCanonicalWord xs).length :=
    binaryCanonicalWord_fits ((binaryCanonicalWord_value ys).symm ▸
      (he ▸ binaryValueLE_lt_radix (binaryCanonicalWord xs)))
  exact binaryValueLE_injective_width _ _ (Nat.le_antisymm hl hr) he

theorem productMagnitude_value (a b : List Bool) :
    binaryValueLE (multiplyMagnitudeWord (binaryPadColumns a b))=
      binaryValueLE (binaryMultiplyColumns a b).1 := by
  unfold multiplyMagnitudeWord
  rw [binaryMultiplyColumns_value,binaryMultiplyColumns_value,
    (binaryPadColumns_value a b).1,(binaryPadColumns_value a b).2]

theorem padZip_binary (as bs : List Bool) : zipWithDefaults false false as bs=binaryPadColumns as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> rfl
  | cons a as ih => cases bs <;> simp only [zipWithDefaults,binaryPadColumns,ih]

private theorem productWord_exact (x y : BinaryRational)
    (hx : 0<binaryValueLE x.denominator) (hy : 0<binaryValueLE y.denominator) :
    productWord (binaryRationalProductInput x y)=binaryRationalWord (x.multiply y).1 := by
  let nc := binaryPadColumns x.numerator.magnitude y.numerator.magnitude
  let dc := binaryPadColumns x.denominator y.denominator
  let n := multiplyMagnitudeWord nc
  let d := multiplyMagnitudeWord dc
  let n₀ := (binaryMultiplyColumns x.numerator.magnitude y.numerator.magnitude).1
  let d₀ := (binaryMultiplyColumns x.denominator y.denominator).1
  let p := binaryPadColumns n d
  let N := binaryRationalNormalize (p.map Prod.fst) (p.map Prod.snd)
  let R := binaryRationalNormalize n₀ d₀
  have hn : binaryValueLE n=binaryValueLE n₀ := productMagnitude_value .. 
  have hd : binaryValueLE d=binaryValueLE d₀ := productMagnitude_value ..
  have hd₀ : 0<binaryValueLE d₀ := by
    change 0<binaryValueLE (binaryMultiplyColumns x.denominator y.denominator).1
    rw [binaryMultiplyColumns_value]
    exact Nat.mul_pos hx hy
  have hp := binaryPadColumns_value n d
  have hpD : 0<binaryValueLE (p.map Prod.snd) := (hp.2.trans hd).symm ▸ hd₀
  have hP := binaryRationalNormalize_values (p.map Prod.fst) (p.map Prod.snd) hpD
  have hR := binaryRationalNormalize_values n₀ d₀ hd₀
  have hN : binaryValueLE (p.map Prod.fst)=binaryValueLE n₀ := hp.1.trans hn
  have hD : binaryValueLE (p.map Prod.snd)=binaryValueLE d₀ := hp.2.trans hd
  dsimp only at hP hR
  rw [hN,hD] at hP
  have hNum : binaryCanonicalWord N.numerator=binaryCanonicalWord R.numerator :=
    binaryCanonicalWord_eq_of_value _ _ (hP.1.trans hR.1.symm)
  have hDen : binaryCanonicalWord N.denominator=binaryCanonicalWord R.denominator :=
    binaryCanonicalWord_eq_of_value _ _ (hP.2.trans hR.2.symm)
  have hparts : magnitudeParts (binaryRationalProductInput x y)=nc.map Sum.inl++dc.map Sum.inr := by
    simp only [magnitudeParts,binaryRationalProductInput,List.filterMap_cons,Sum.elim_inr,Sum.elim_inl,
      List.filterMap_append,List.filterMap_map,Function.comp_def,List.filterMap_eq_map',nc,dc]
  have hproduct : magnitudeProducts (magnitudeParts (binaryRationalProductInput x y))=
      n.map Sum.inl++d.map Sum.inr := by
    rw [hparts,magnitudeProducts,taggedLeft_concat,taggedRight_concat]
  have hpad : taggedPadZip false false (n.map Sum.inl++d.map Sum.inr)=p := by
    rw [taggedPadZip,taggedLeft_concat,taggedRight_concat,padZip_binary]
  have hout : partsProduct (binaryRationalProductInput x y)=
      (binaryCanonicalWord R.numerator).map Sum.inl++(binaryCanonicalWord R.denominator).map Sum.inr := by
    rw [partsProduct,hproduct,hpad,binaryPairedNormalizeWord_exact _ hpD,trimRationalParts,
      taggedLeft_concat,taggedRight_concat,hNum,hDen]
  unfold productWord
  rw [hout]
  simp only [binaryRationalProductInput,List.map_cons,List.map_append,List.map_map,List.filterMap_cons,
    List.filterMap_append,List.filterMap_map,Function.comp_def,encodeProductResult,List.filterMap_none,
    List.filterMap_eq_map',List.nil_append]
  rfl

/-- Rational multiplication in the binary compiler's canonical representation.
The domain records that the two encoded denominators are positive. -/
noncomputable def binaryRationalMultiply_polytime :
    TM2ComputableInPolyTime
      (fun p : {p : BinaryRational × BinaryRational //
          0<binaryValueLE p.1.denominator ∧ 0<binaryValueLE p.2.denominator} =>
        binaryRationalProductInput p.val.1 p.val.2)
      binaryRationalWord (fun p => (p.val.1.multiply p.val.2).1) := by
  let F := productWord_polytime
  refine {
    tm:=F.tm
    inputAlphabet:=F.inputAlphabet
    outputAlphabet:=F.outputAlphabet
    time:=F.time
    outputsFun:=?_}
  intro p
  have h := F.outputsFun (binaryRationalProductInput p.val.1 p.val.2)
  simpa only [productWord_exact p.val.1 p.val.2 p.property.1 p.property.2] using h

end QMA1D
