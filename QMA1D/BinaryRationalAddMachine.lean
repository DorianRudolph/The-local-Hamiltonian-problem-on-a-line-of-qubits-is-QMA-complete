import QMA1D.BinaryRationalMultiplyMachine
import QMA1D.BinarySignedAddMachine

/-! Rational addition joins the two integer cross products, computes a signed
sum, and normalizes it against the common denominator. -/

namespace QMA1D

open Turing

private abbrev Column := Bool × Bool
abbrev RationalSumLetter := ((Column ⊕ Column) ⊕ Column) ⊕ Column

private def wordParts : RationalWordLetter → Option (Bool ⊕ Bool) :=
  Sum.elim some (fun _ => none)

private def normalizedParts (xs : List RationalWordLetter) : List (Bool ⊕ Bool) :=
  trimRationalParts (binaryPairedNormalizeWord (taggedPadZip false false (xs.filterMap wordParts)))

private def normalizedLetter : RationalWordLetter ⊕ (Bool ⊕ Bool) → Option RationalWordLetter
  | .inl (.inr s) => some (.inr s)
  | .inl (.inl _) => none
  | .inr p => some (.inl p)

def normalizeRationalWord (xs : List RationalWordLetter) : List RationalWordLetter :=
  (xs.map Sum.inl++(normalizedParts xs).map Sum.inr).filterMap normalizedLetter

noncomputable def normalizeRationalWord_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalWordLetter => xs) (fun ys : List RationalWordLetter => ys)
      normalizeRationalWord := by
  let A := wordFilterMap_polytime wordParts (Sum.inl false)
  let B := machineComposition_polytime A (taggedPadZip_polytime false false) (Sum.inl false)
  let C := machineComposition_polytime B binaryPairedNormalizeWord_polytime (false,false)
  let D := machineTaggedMap_polytime binaryCanonicalWord_polytime binaryCanonicalWord_polytime false false false false
  let E := machineComposition_polytime C D (Sum.inl false)
  let F := machineKeepInput_polytime E (.inr false) (.inl false)
  exact machineComposition_polytime F (wordFilterMap_polytime normalizedLetter (.inr false)) (.inr (.inl false))

theorem normalizeRationalWord_exact (x : BinaryRational) (hx : 0<binaryValueLE x.denominator) :
    normalizeRationalWord (binaryRationalWord x)=binaryRationalWord x.normalize.1 := by
  let a := x.numerator.magnitude
  let b := x.denominator
  let p := binaryPadColumns a b
  let R := binaryRationalNormalize a b
  let P := binaryRationalNormalize (p.map Prod.fst) (p.map Prod.snd)
  have he : (binaryRationalWord x).filterMap wordParts=a.map Sum.inl++b.map Sum.inr := by
    simp only [binaryRationalWord,List.filterMap_cons,List.filterMap_append,List.filterMap_map,Function.comp_def,
      wordParts,Sum.elim_inr,Sum.elim_inl,List.filterMap_eq_map',a,b]
  have hp : taggedPadZip false false (a.map Sum.inl++b.map Sum.inr)=p := by
    rw [taggedPadZip,taggedLeft_concat,taggedRight_concat,padZip_binary]
  have hv := binaryPadColumns_value a b
  have hD : 0<binaryValueLE (p.map Prod.snd) := hv.2.symm ▸ hx
  have h₀ := binaryRationalNormalize_values a b hx
  have h₁ := binaryRationalNormalize_values (p.map Prod.fst) (p.map Prod.snd) hD
  dsimp only at h₀ h₁
  rw [hv.1,hv.2] at h₁
  have hn : binaryCanonicalWord P.numerator=binaryCanonicalWord R.numerator :=
    binaryCanonicalWord_eq_of_value _ _ (h₁.1.trans h₀.1.symm)
  have hd : binaryCanonicalWord P.denominator=binaryCanonicalWord R.denominator :=
    binaryCanonicalWord_eq_of_value _ _ (h₁.2.trans h₀.2.symm)
  have hOut : normalizedParts (binaryRationalWord x)=
      (binaryCanonicalWord R.numerator).map Sum.inl++(binaryCanonicalWord R.denominator).map Sum.inr := by
    rw [normalizedParts,he,hp,binaryPairedNormalizeWord_exact _ hD,trimRationalParts,
      taggedLeft_concat,taggedRight_concat,hn,hd]
  rw [normalizeRationalWord,hOut]
  simp only [binaryRationalWord,List.map_cons,List.map_append,List.map_map,List.filterMap_cons,
    List.filterMap_append,List.filterMap_map,Function.comp_def,normalizedLetter,List.filterMap_none,
    List.filterMap_eq_map',List.nil_append]
  rfl

def binaryRationalSumInput (x y : BinaryRational) : List RationalSumLetter :=
  .inr (x.numerator.negative,y.numerator.negative) ::
    ((binaryPadColumns x.numerator.magnitude y.denominator).map (fun c => .inl (.inl (.inl c)))++
      (binaryPadColumns y.numerator.magnitude x.denominator).map (fun c => .inl (.inl (.inr c)))++
      (binaryPadColumns x.denominator y.denominator).map (fun c => .inl (.inr c)))

private def sumCrossPart : RationalSumLetter → Option (Column ⊕ Column)
  | .inl (.inl c) => some c
  | _ => none

private def sumCrossPair (xs : List RationalSumLetter) : List Column :=
  let p := xs.filterMap sumCrossPart
  taggedPadZip false false
    ((multiplyMagnitudeWord (taggedLeft p)).map Sum.inl++(multiplyMagnitudeWord (taggedRight p)).map Sum.inr)

private noncomputable def sumCrossPair_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalSumLetter => xs) (fun ys : List Column => ys) sumCrossPair := by
  let A := wordFilterMap_polytime sumCrossPart (Sum.inl (false,false))
  let B := machineTaggedMap_polytime binaryMultiplicationColumns_polytime binaryMultiplicationColumns_polytime
    (false,false) (false,false) false false
  let C := machineComposition_polytime A B (Sum.inl (false,false))
  exact machineComposition_polytime C (taggedPadZip_polytime false false) (Sum.inl false)

private def signedCrossLetter : RationalSumLetter ⊕ Column → Option Column
  | .inl (.inr s) => some s
  | .inl (.inl _) => none
  | .inr c => some c

private def signedCrossInput (xs : List RationalSumLetter) : List Column :=
  (xs.map Sum.inl++(sumCrossPair xs).map Sum.inr).filterMap signedCrossLetter

private def signedCrossSum (xs : List RationalSumLetter) : List (Bool ⊕ Bool) :=
  signedAdditionWord (signedCrossInput xs)

private noncomputable def signedCrossSum_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalSumLetter => xs) (fun ys : List (Bool ⊕ Bool) => ys) signedCrossSum := by
  let A := machineKeepInput_polytime sumCrossPair_polytime (.inr (false,false)) (false,false)
  let B := machineComposition_polytime A (wordFilterMap_polytime signedCrossLetter (false,false)) (.inr (false,false))
  exact machineComposition_polytime B signedAdditionWord_polytime (false,false)

private def sumDenominatorLetter : RationalSumLetter ⊕ (Bool ⊕ Bool) → Option Column
  | .inl (.inl (.inr c)) => some c
  | _ => none

private def sumDenominator (xs : List (RationalSumLetter ⊕ (Bool ⊕ Bool))) : List Bool :=
  multiplyMagnitudeWord (xs.filterMap sumDenominatorLetter)

private noncomputable def sumDenominator_polytime :
    TM2ComputableInPolyTime (fun xs : List (RationalSumLetter ⊕ (Bool ⊕ Bool)) => xs) (fun ys : List Bool => ys)
      sumDenominator :=
  machineComposition_polytime (wordFilterMap_polytime sumDenominatorLetter (false,false))
    binaryMultiplicationColumns_polytime (false,false)

private def sumResultLetter : (RationalSumLetter ⊕ (Bool ⊕ Bool)) ⊕ Bool → Option RationalWordLetter
  | .inl (.inr (.inr s)) => some (.inr s)
  | .inl (.inr (.inl b)) => some (.inl (.inl b))
  | .inr b => some (.inl (.inr b))
  | _ => none

private def unnormalizedSumWord (xs : List RationalSumLetter) : List RationalWordLetter :=
  let a := xs.map Sum.inl++(signedCrossSum xs).map Sum.inr
  (a.map Sum.inl++(sumDenominator a).map Sum.inr).filterMap sumResultLetter

private noncomputable def unnormalizedSumWord_polytime :
    TM2ComputableInPolyTime (fun xs : List RationalSumLetter => xs) (fun ys : List RationalWordLetter => ys)
      unnormalizedSumWord := by
  let A := machineKeepInput_polytime signedCrossSum_polytime (.inr (false,false)) (.inr false)
  let B := machineKeepInput_polytime sumDenominator_polytime (.inr (.inr false)) false
  let C := machineComposition_polytime A B (.inr (.inr false))
  exact machineComposition_polytime C (wordFilterMap_polytime sumResultLetter (.inr false)) (.inr false)

private theorem unnormalizedSumWord_exact (x y : BinaryRational) :
    let a : BinaryInteger := ⟨x.numerator.negative,multiplyMagnitudeWord
      (binaryPadColumns x.numerator.magnitude y.denominator)⟩
    let b : BinaryInteger := ⟨y.numerator.negative,multiplyMagnitudeWord
      (binaryPadColumns y.numerator.magnitude x.denominator)⟩
    let d := multiplyMagnitudeWord (binaryPadColumns x.denominator y.denominator)
    unnormalizedSumWord (binaryRationalSumInput x y)=binaryRationalWord ⟨(a.add b).1,d⟩ := by
  intro a b d
  let xs := binaryRationalSumInput x y
  let n₁ := binaryPadColumns x.numerator.magnitude y.denominator
  let n₂ := binaryPadColumns y.numerator.magnitude x.denominator
  let ds := binaryPadColumns x.denominator y.denominator
  have hParts : xs.filterMap sumCrossPart=n₁.map Sum.inl++n₂.map Sum.inr := by
    simp only [xs,binaryRationalSumInput,List.filterMap_cons,List.filterMap_append,List.filterMap_map,
      Function.comp_def,sumCrossPart,List.filterMap_none,List.filterMap_eq_map',List.append_nil,n₁,n₂]
  have hCross : sumCrossPair xs=binaryPadColumns a.magnitude b.magnitude := by
    rw [sumCrossPair,hParts,taggedPadZip,padZip_binary,taggedLeft_concat,taggedRight_concat]
    simp only [taggedLeft_concat,taggedRight_concat]
    rfl
  have hInput : signedCrossInput xs=(a.negative,b.negative)::binaryPadColumns a.magnitude b.magnitude := by
    rw [signedCrossInput,hCross]
    simp only [xs,binaryRationalSumInput,List.map_cons,List.map_append,List.map_map,List.filterMap_cons,
      List.filterMap_append,List.filterMap_map,Function.comp_def,signedCrossLetter,List.filterMap_none,List.nil_append]
    simp [a,b]
  have hNum : signedCrossSum xs=signedWord (a.add b).1 := by
    rw [signedCrossSum,hInput,signedAdditionWord_exact]
  have hDen : sumDenominator (xs.map Sum.inl++(signedCrossSum xs).map Sum.inr)=d := by
    simp only [sumDenominator,xs,binaryRationalSumInput,List.map_cons,List.map_append,List.map_map,
      List.filterMap_cons,List.filterMap_append,List.filterMap_map,Function.comp_def,sumDenominatorLetter,
      List.filterMap_none,List.nil_append,List.append_nil]
    have he : ds.filterMap (fun x => some x)=ds := by simp
    rw [show (binaryPadColumns x.denominator y.denominator)=ds by rfl,he]
  dsimp only [unnormalizedSumWord]
  change (( (xs.map Sum.inl++(signedCrossSum xs).map Sum.inr).map Sum.inl++
    (sumDenominator (xs.map Sum.inl++(signedCrossSum xs).map Sum.inr)).map Sum.inr).filterMap sumResultLetter)=_
  rw [hDen,hNum]
  simp only [List.map_append,List.map_map,List.filterMap_append,List.filterMap_map,Function.comp_def,sumResultLetter,
    List.filterMap_none,List.nil_append,signedWord,List.filterMap_cons,List.filterMap_eq_map',binaryRationalWord,
    List.cons_append]

private theorem signedAdd_value_congr (a b a₀ b₀ : BinaryInteger)
    (ha : a.negative=a₀.negative) (hb : b.negative=b₀.negative)
    (hma : binaryValueLE a.magnitude=binaryValueLE a₀.magnitude)
    (hmb : binaryValueLE b.magnitude=binaryValueLE b₀.magnitude) :
    let z := (a.add b).1
    let z₀ := (a₀.add b₀).1
    z.negative=z₀.negative ∧ binaryValueLE z.magnitude=binaryValueLE z₀.magnitude := by
  intro z z₀
  have hc : (binarySubtractColumns false (binaryPadColumns a.magnitude b.magnitude)).2 =
      (binarySubtractColumns false (binaryPadColumns a₀.magnitude b₀.magnitude)).2 := by
    apply Bool.eq_iff_iff.mpr
    rw [binarySubtractColumns_underflow,binarySubtractColumns_underflow,hma,hmb]
  constructor
  · simp only [z,z₀,BinaryInteger.add,ha,hb,hc]
    split <;> (try split) <;> rfl
  · have hA : a.value=a₀.value := by simp only [BinaryInteger.value,ha,hma]
    have hB : b.value=b₀.value := by simp only [BinaryInteger.value,hb,hmb]
    have hv : z.value=z₀.value := (BinaryInteger.add_exact a b).trans
      ((congrArg₂ (·+·) hA hB).trans (BinaryInteger.add_exact a₀ b₀).symm)
    have hNat (x : BinaryInteger) : x.value.natAbs=binaryValueLE x.magnitude := by
      cases h : x.negative <;> simp [BinaryInteger.value,h]
    have h := congrArg Int.natAbs hv
    rwa [hNat,hNat] at h

private theorem normalizedWord_congr (x y : BinaryRational) (hs : x.numerator.negative=y.numerator.negative)
    (hn : binaryValueLE x.numerator.magnitude=binaryValueLE y.numerator.magnitude)
    (hd : binaryValueLE x.denominator=binaryValueLE y.denominator) (hy : 0<binaryValueLE y.denominator) :
    binaryRationalWord x.normalize.1=binaryRationalWord y.normalize.1 := by
  let X := binaryRationalNormalize x.numerator.magnitude x.denominator
  let Y := binaryRationalNormalize y.numerator.magnitude y.denominator
  have hx : 0<binaryValueLE x.denominator := hd.symm ▸ hy
  have hX := binaryRationalNormalize_values x.numerator.magnitude x.denominator hx
  have hY := binaryRationalNormalize_values y.numerator.magnitude y.denominator hy
  dsimp only at hX hY
  rw [hn,hd] at hX
  have hN : binaryCanonicalWord X.numerator=binaryCanonicalWord Y.numerator :=
    binaryCanonicalWord_eq_of_value _ _ (hX.1.trans hY.1.symm)
  have hD : binaryCanonicalWord X.denominator=binaryCanonicalWord Y.denominator :=
    binaryCanonicalWord_eq_of_value _ _ (hX.2.trans hY.2.symm)
  change Sum.inr x.numerator.negative::((binaryCanonicalWord X.numerator).map _++(binaryCanonicalWord X.denominator).map _) =
    Sum.inr y.numerator.negative::((binaryCanonicalWord Y.numerator).map _++(binaryCanonicalWord Y.denominator).map _)
  rw [hs,hN,hD]

private theorem rationalSumWord_exact (x y : BinaryRational)
    (hx : 0<binaryValueLE x.denominator) (hy : 0<binaryValueLE y.denominator) :
    normalizeRationalWord (unnormalizedSumWord (binaryRationalSumInput x y))=binaryRationalWord (x.add y).1 := by
  let a : BinaryInteger := ⟨x.numerator.negative,multiplyMagnitudeWord
    (binaryPadColumns x.numerator.magnitude y.denominator)⟩
  let b : BinaryInteger := ⟨y.numerator.negative,multiplyMagnitudeWord
    (binaryPadColumns y.numerator.magnitude x.denominator)⟩
  let d := multiplyMagnitudeWord (binaryPadColumns x.denominator y.denominator)
  let a₀ := (x.numerator.multiply ⟨false,y.denominator⟩).1
  let b₀ := (y.numerator.multiply ⟨false,x.denominator⟩).1
  let d₀ := (binaryMultiplyColumns x.denominator y.denominator).1
  have ha : a.negative=a₀.negative := by simp [a,a₀,BinaryInteger.multiply]
  have hb : b.negative=b₀.negative := by simp [b,b₀,BinaryInteger.multiply]
  have hma : binaryValueLE a.magnitude=binaryValueLE a₀.magnitude := productMagnitude_value ..
  have hmb : binaryValueLE b.magnitude=binaryValueLE b₀.magnitude := productMagnitude_value ..
  have hd : binaryValueLE d=binaryValueLE d₀ := productMagnitude_value ..
  have hD : 0<binaryValueLE d₀ := by
    change 0<binaryValueLE (binaryMultiplyColumns x.denominator y.denominator).1
    rw [binaryMultiplyColumns_value]
    exact Nat.mul_pos hx hy
  have h := signedAdd_value_congr a b a₀ b₀ ha hb hma hmb
  have he := unnormalizedSumWord_exact x y
  change unnormalizedSumWord (binaryRationalSumInput x y)=binaryRationalWord ⟨(a.add b).1,d⟩ at he
  rw [he,normalizeRationalWord_exact _ (hd.symm ▸ hD)]
  exact normalizedWord_congr ⟨(a.add b).1,d⟩ ⟨(a₀.add b₀).1,d₀⟩ h.1 h.2 hd hD

/-- Rational addition has a polynomial-time machine on the same canonical
output encoding as multiplication. -/
noncomputable def binaryRationalAdd_polytime :
    TM2ComputableInPolyTime
      (fun p : {p : BinaryRational × BinaryRational //
          0<binaryValueLE p.1.denominator ∧ 0<binaryValueLE p.2.denominator} =>
        binaryRationalSumInput p.val.1 p.val.2)
      binaryRationalWord (fun p => (p.val.1.add p.val.2).1) := by
  let F := machineComposition_polytime unnormalizedSumWord_polytime normalizeRationalWord_polytime (.inr false)
  refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (binaryRationalSumInput p.val.1 p.val.2)
  simpa only [Function.comp_apply,rationalSumWord_exact p.val.1 p.val.2 p.property.1 p.property.2] using h

end QMA1D
