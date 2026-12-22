import QMA1D.PartIXYZDecomposition
import QMA1D.RawPartIEmissionHeader
import QMA1D.RawPartIMediatorFieldsMachine
import QMA1D.IndexPayloadMachine

/-! Emit the rounded data and bond chunks from the generated setup and readout rows. -/

namespace QMA1D

open Turing PartIXYZAddress RationalTapeArithmetic IndexedRationalTable

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev PartIReadoutRow := CanonicalTable (medD+1)

abbrev PartINumberedReadout := PartIReadoutRow × ℕ
abbrev PartIChunkFrame := PartIEmissionHeader × PartINumberedReadout
abbrev PartIChunkLetter := (Unit ⊕ Option RationalWordLetter) ⊕ Option RationalWordLetter

def partINumberedWord (a : PartINumberedReadout) : List (Unit ⊕ Option RationalWordLetter) :=
  framedRow (tableWord a.1) (unaryRationalWord a.2)

def partIChunkWord (a : PartIChunkFrame) : List PartIChunkLetter :=
  framedRow (tableWord a.1) (partINumberedWord a.2)

noncomputable def rawPartIChunkFrames (params : PartIRationalParameters) (p : RawHNNHardnessInput) : List PartIChunkFrame :=
  (rawPartIMediatorFields params p).zipIdx |>.map (fun r => (rawPartIEmissionHeader params p,r))

private noncomputable def rawPartINumbered_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows partINumberedWord)
      (fun p => (rawPartIMediatorFields params p).zipIdx) := by
  let R := rawPartIMediatorFields_polytime params
  let F : TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows (id : List (Option RationalWordLetter) → _))
      (fun p => (rawPartIMediatorFields params p).map tableWord) := by
    refine {toTM2ComputableAux := R.toTM2ComputableAux,time := R.time,outputsFun := ?_}
    intro p
    simpa only [encodedRows,List.flatMap_map,id] using R.outputsFun p
  let G := machineComposition_polytime F (machineIndexPayloads_polytime (none : Option RationalWordLetter)) none
  refine {toTM2ComputableAux := G.toTM2ComputableAux,time := G.time,outputsFun := ?_}
  intro p
  have h : encodedRows id
      (((rawPartIMediatorFields params p).map tableWord).zipIdx.map
        (fun r => framedRow r.1 (unaryRationalWord r.2))) =
      encodedRows partINumberedWord (rawPartIMediatorFields params p).zipIdx := by
    rw [List.zipIdx_map,List.map_map]
    simp only [encodedRows,List.flatMap_map,Function.comp_def,partINumberedWord,Prod.map,id]
  simpa only [Function.comp_def,h] using G.outputsFun p

noncomputable def rawPartIChunkFrames_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows partIChunkWord) (rawPartIChunkFrames params) :=
  machineGeneratedFrames_polytime (rawPartIEmissionHeader_polytime params) (rawPartINumbered_polytime params) (.inl ()) none

private noncomputable def frameHeader_polytime :
    TM2ComputableInPolyTime partIChunkWord tableWord Prod.fst := by
  let F := wordFilterMap_polytime (fun a : PartIChunkLetter => a.elim (fun _ => none) some) none
  refine {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := ?_}
  intro p
  simpa only [partIChunkWord,framedRow,List.filterMap_append,List.filterMap_map,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr,List.filterMap_some,List.filterMap_none,List.nil_append]
    using F.outputsFun (partIChunkWord p)

private def readoutCell : PartIChunkLetter → Option (Option RationalWordLetter)
  | .inl (.inr a) => some a
  | _ => none

private noncomputable def frameReadout_polytime :
    TM2ComputableInPolyTime partIChunkWord tableWord (fun a => a.2.1) := by
  let F := wordFilterMap_polytime readoutCell none
  refine {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := ?_}
  intro p
  simpa only [partIChunkWord,partINumberedWord,framedRow,List.map_append,List.map_map,List.filterMap_append,
    List.filterMap_map,Function.comp_def,readoutCell,List.filterMap_some,List.filterMap_none,List.nil_append,List.append_nil]
    using F.outputsFun (partIChunkWord p)

private def indexCell : PartIChunkLetter → Option Unit
  | .inl (.inl a) => some a
  | _ => none

private noncomputable def frameIndex_polytime :
    TM2ComputableInPolyTime partIChunkWord unaryRationalWord (fun a => a.2.2) :=
  (UnaryTapeRoutine.ofFilter _ indexCell (fun p => by
    simp only [partIChunkWord,partINumberedWord,framedRow,List.map_append,List.map_map,List.filterMap_append,
      List.filterMap_map,Function.comp_def,indexCell,List.filterMap_some,List.filterMap_none,List.nil_append,List.append_nil])).machine

-- A negative unit represents a true flag, for the existing rational tape selector.
private def edgeFlag (odd : Bool) (k : ℕ) : Bool :=
  if odd then decide (k%2=0) else decide (0<k)

private theorem edgeFlag_succ (odd : Bool) (k : ℕ) :
    edgeFlag odd (k+1) = ((if odd then !edgeFlag odd k else true) : Bool) := by
  cases odd
  · simp [edgeFlag]
  · simp only [edgeFlag,ite_true]
    by_cases h : k%2=0
    · have h' : (k+1)%2≠0 := by omega
      simp only [h,h',decide_true,decide_false,Bool.not_true]
    · have h' : (k+1)%2=0 := by omega
      simp only [h,h',decide_true,decide_false,Bool.not_false]

private noncomputable def flagUnary (odd : Bool) : RationalTapeArithmetic unaryRationalWord where
  value := fun k => binaryEncodeRational (if edgeFlag odd k then -1 else 1)
  canonical := fun _ => binaryEncodeRational_canonical _
  machine := by
    let step := fun (s : Bool) (_ : Unit) => ((if odd then !s else true), (none : Option RationalWordLetter))
    let finish := fun s : Bool => some (.inr s : RationalWordLetter)
    let F := columnScanOptional_polytime (edgeFlag odd 0) step finish (.inr false)
    let G := machineComposition_polytime F
      (RationalTapeArithmetic.appendWord (.inr false) [.inl (.inl true),.inl (.inr true)]) (.inr false)
    refine {toTM2ComputableAux := G.toTM2ComputableAux,time := G.time,outputsFun := ?_}
    intro k
    have H (i j : ℕ) :
        columnScan step (fun s => (finish s).toList) (edgeFlag odd i) (unaryRationalWord j) =
          [.inr (edgeFlag odd (i+j))] := by
      induction j generalizing i with
      | zero => simp only [unaryRationalWord,List.replicate_zero,columnScan,finish,Option.toList_some,Nat.add_zero]
      | succ j ih =>
        rw [unaryRationalWord,List.replicate_succ,columnScan]
        change columnScan step _ (if odd then !edgeFlag odd i else true) (unaryRationalWord j) = _
        rw [← edgeFlag_succ, ih, Nat.add_right_comm, Nat.add_assoc]
    have h := H 0 k
    simp only [Nat.zero_add] at h
    have he : [.inr (edgeFlag odd k), .inl (.inl true), .inl (.inr true)] =
        binaryRationalWord (binaryEncodeRational (if edgeFlag odd k then -1 else 1)) := by
      cases h' : edgeFlag odd k <;> rfl
    simpa only [Function.comp_def,h,List.reverse_singleton,List.singleton_append,he,id]
      using G.outputsFun (unaryRationalWord k)

private noncomputable def frameFlag (odd : Bool) : RationalTapeArithmetic partIChunkWord :=
  through frameIndex_polytime (flagUnary odd) ()

private theorem frameFlag_sign (odd : Bool) (a : PartIChunkFrame) :
    ((frameFlag odd).value a).isNegative = edgeFlag odd a.2.2 := by
  change (binaryEncodeRational (if edgeFlag odd a.2.2 then (-1 : ℚ) else 1)).isNegative = _
  cases h : edgeFlag odd a.2.2 <;> simp only [h,Bool.false_eq_true,ite_true,ite_false] <;> rfl

private noncomputable def framedHeader (i : PartIEmissionIndex) : RationalTapeArithmetic partIChunkWord :=
  fromTable frameHeader_polytime (read i)

private noncomputable def framedReadout (i : Fin (medD+1)) : RationalTapeArithmetic partIChunkWord :=
  through frameReadout_polytime (tableRead i) none

private noncomputable def framedReadoutAt : PartIXYZAddress → RationalTapeArithmetic partIChunkWord
  | .scalar => framedReadout (Fin.last medD)
  | .exchange _ _ => constant 0
  | .field j a => if hj : 70≤j ∧ j-70<medD then
      if a=.Z then framedReadout (⟨j-70,hj.2⟩ : Fin medD).castSucc else constant 0
    else constant 0

noncomputable def headerScales (β : ℚ) (a : PartIEmissionHeader) : PartIXYZScales :=
  ⟨(a.entry (.inl 3)).value, (a.entry (.inl 0)).value, (a.entry (.inl 1)).value,
    (a.entry (.inl 2)).value, β⟩

@[simp] theorem headerScales_axis (β : ℚ) (a : PartIEmissionHeader) :
    (headerScales β a).mediatorAxis=β := rfl

def rowReadout (q : PartIReadoutRow) : PartIXYZAddress → ℚ :=
  mediatorReadout (q.val (Fin.last medD)).value (fun j => (q.val j.castSucc).value)

private theorem framedReadout_at (a : PartIChunkFrame) (k : PartIXYZAddress) :
    ((framedReadoutAt k).value a).value = rowReadout a.2.1 k := by
  cases k with
  | scalar => rfl
  | exchange j b => exact binaryEncodeRational_exact _
  | field j b =>
    by_cases hj : 70≤j ∧ j-70<medD
    · by_cases hb : b=.Z
      · simp only [framedReadoutAt, rowReadout, mediatorReadout, hj.1, hj.2, true_and, dite_true, hb, ite_true,
          framedReadout,through_value,tableRead_value]
      · simp only [framedReadoutAt, rowReadout, mediatorReadout, hj.1, hj.2, true_and, dite_true, hb, ite_false, constant_rat]
    · simp only [framedReadoutAt,rowReadout,mediatorReadout,hj,dite_false,constant_rat]

section TemplateTape

variable {X A : Type} [Fintype A] {enc : X → List A}

private noncomputable def weightTape (blank : A) (β : ℚ) (get : PartIEmissionIndex → RationalTapeArithmetic enc) :
    PartIXYZWeight → RationalTapeArithmetic enc :=
  let τ := get (.inl 2)
  let c := (constant 1).div blank (τ.pow blank 8191)
  let site := fun o : Bool => get (.inl (if o then 0 else 1))
  let p := fun o => (constant 1).div blank ((site o).pow blank 127)
  fun w => match w with
  | .parent => get (.inl 3)
  | .mediatorConstant => c
  | .mediatorQuadratic => c.mul blank (τ.pow blank 2)
  | .mediatorLeft => c.mul blank τ
  | .mediatorRight => c.mul blank (τ.mul blank (constant β))
  | .siteConstant o => p o
  | .siteLinear o => (p o).mul blank (site o)
  | .siteQuadratic o => (p o).mul blank ((site o).pow blank 2)

private theorem weightTape_value (blank : A) (β : ℚ) (get : PartIEmissionIndex → RationalTapeArithmetic enc)
    (x : X) (s : PartIEmissionHeader) (h : ∀ i, (get i).value x = s.entry i) (w : PartIXYZWeight) :
    ((weightTape blank β get w).value x).value = (headerScales β s).weight w := by
  cases w <;> simp only [weightTape,div_rat,mul_rat,pow_value,constant_rat,h,
    PartIXYZScales.weight,PartIXYZScales.drive,headerScales]
  all_goals rename_i o; cases o <;> rfl

private noncomputable def templateTape (blank : A) (β : ℚ) (get : PartIEmissionIndex → RationalTapeArithmetic enc)
    (ts : WeightedTemplates) (k : PartIXYZAddress) : RationalTapeArithmetic enc :=
  sumList blank (ts.map (fun x => (weightTape blank β get x.1).mul blank (constant (x.2 k))))

private theorem templateTape_value (blank : A) (β : ℚ) (get : PartIEmissionIndex → RationalTapeArithmetic enc)
    (x : X) (s : PartIEmissionHeader) (h : ∀ i, (get i).value x = s.entry i) (ts : WeightedTemplates) (k : PartIXYZAddress) :
    ((templateTape blank β get ts k).value x).value = combine (headerScales β s).weight ts k := by
  simp only [templateTape,sumList_value,List.map_map,Function.comp_def,mul_rat,constant_rat,weightTape_value blank β get x s h,combine]

end TemplateTape

private def chunkBlank : PartIChunkLetter := .inl (.inl ())

noncomputable def edgeChunkTape (β : ℚ) (k : PartIXYZAddress) : RationalTapeArithmetic partIChunkWord :=
  let run := fun (odd prev : Bool) => templateTape chunkBlank β framedHeader (chunkTerms β odd prev true) k
  let inner := (frameFlag true).selectNegative chunkBlank (run true true) (run false true)
  let base := (frameFlag false).selectNegative chunkBlank inner (run true false)
  base.add chunkBlank (framedReadoutAt k)

theorem edgeChunkTape_value (β : ℚ) (a : PartIChunkFrame) (k : PartIXYZAddress) :
    ((edgeChunkTape β k).value a).value =
      physicalChunk (headerScales β a.1) (decide (a.2.2%2=0)) (decide (0<a.2.2)) true (rowReadout a.2.1) k := by
  have E (o p : Bool) := templateTape_value chunkBlank β framedHeader a a.1 (fun _ => rfl) (chunkTerms β o p true) k
  simp only [edgeChunkTape,add_rat,framedReadout_at,selectNegative,frameFlag_sign,edgeFlag,Bool.false_eq_true,
    ite_true,ite_false,physicalChunk,headerScales_axis]
  by_cases h : 0<a.2.2
  · by_cases h' : a.2.2%2=0 <;> simp only [h,h',decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,E]
  · have hh : a.2.2=0 := by omega
    simp only [hh,Nat.lt_irrefl,decide_false,Bool.false_eq_true,ite_false,Nat.zero_mod,decide_true,E]

noncomputable def lastChunkTape (β : ℚ) (k : PartIXYZAddress) :
    RationalTapeArithmetic (tableWord (n := Fintype.card PartIEmissionIndex)) :=
  templateTape none β read (chunkTerms β false true false) k

theorem lastChunkTape_value (β : ℚ) (a : PartIEmissionHeader) (k : PartIXYZAddress) :
    ((lastChunkTape β k).value a).value = physicalChunk (headerScales β a) false true false (fun _ => 0) k := by
  simpa only [lastChunkTape,physicalChunk,Bool.false_eq_true,ite_false,add_zero,headerScales_axis] using
    templateTape_value none β read a a (fun _ => rfl) (chunkTerms β false true false) k

noncomputable def edgeRoundedTape (β : ℚ) (k : PartIXYZAddress) : RationalTapeArithmetic partIChunkWord :=
  roundWithPower chunkBlank (framedHeader (.inr (.inr ()))) (edgeChunkTape β k)

noncomputable def lastRoundedTape (β : ℚ) (k : PartIXYZAddress) :
    RationalTapeArithmetic (tableWord (n := Fintype.card PartIEmissionIndex)) :=
  roundWithPower none (read (.inr (.inr ()) : PartIEmissionIndex)) (lastChunkTape β k)

theorem edgeRoundedTape_value (β : ℚ) (a : PartIChunkFrame) (k : PartIXYZAddress) (p : ℕ)
    (h : (a.1.entry (.inr (.inr ()))).value = (2 : ℚ)^p) :
    ((edgeRoundedTape β k).value a).value =
      roundDyadicRat p (physicalChunk (headerScales β a.1) (decide (a.2.2%2=0)) (decide (0<a.2.2)) true (rowReadout a.2.1) k) :=
  (roundWithPower_value _ _ _ a p h).trans (congrArg (roundDyadicRat p) (edgeChunkTape_value β a k))

theorem lastRoundedTape_value (β : ℚ) (a : PartIEmissionHeader) (k : PartIXYZAddress) (p : ℕ)
    (h : (a.entry (.inr (.inr ()))).value = (2 : ℚ)^p) :
    ((lastRoundedTape β k).value a).value =
      roundDyadicRat p (physicalChunk (headerScales β a) false true false (fun _ => 0) k) :=
  (roundWithPower_value _ _ _ a p h).trans (congrArg (roundDyadicRat p) (lastChunkTape_value β a k))

noncomputable def edgeOutputTape (β : ℚ) (normalized : Bool) (k : PartIXYZAddress) :
    RationalTapeArithmetic partIChunkWord :=
  if normalized then (edgeRoundedTape β k).div chunkBlank (framedHeader (.inl 4))
  else edgeRoundedTape β k

noncomputable def lastOutputTape (β : ℚ) (normalized : Bool) (k : PartIXYZAddress) :
    RationalTapeArithmetic (tableWord (n := Fintype.card PartIEmissionIndex)) :=
  if normalized then (lastRoundedTape β k).div none (read (.inl 4 : PartIEmissionIndex))
  else lastRoundedTape β k

theorem edgeOutputTape_value (β : ℚ) (normalized : Bool) (k : PartIXYZAddress) (x : PartIChunkFrame) :
    ((edgeOutputTape β normalized k).value x).value =
      if normalized then ((edgeRoundedTape β k).value x).value / (x.1.entry (.inl 4)).value
      else ((edgeRoundedTape β k).value x).value := by
  cases normalized <;> simp only [edgeOutputTape,Bool.false_eq_true,ite_true,ite_false,div_rat,
    framedHeader,fromTable,Function.comp_apply,read_value]

theorem lastOutputTape_value (β : ℚ) (normalized : Bool) (k : PartIXYZAddress) (x : PartIEmissionHeader) :
    ((lastOutputTape β normalized k).value x).value =
      if normalized then ((lastRoundedTape β k).value x).value / (x.entry (.inl 4)).value
      else ((lastRoundedTape β k).value x).value := by
  cases normalized <;> simp only [lastOutputTape,Bool.false_eq_true,ite_true,ite_false,div_rat,read_value]

end QMA1D
