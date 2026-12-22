import QMA1D.RawPartIXYZChunksMachine
import QMA1D.RawPartIReductionHandoff

/-! Connect the generated chunks, round the scalar, and emit the XYZ and threshold records. -/

namespace QMA1D

open Turing PartIXYZAddress RationalTapeArithmetic IndexedRationalTable

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem pathLength_ge (p : RawHNNHardnessInput) : 2≤rawHNNPhysicalLength p :=
  (rawHNNPartISetupInput p).lengthValid

private theorem pathLength_even (p : RawHNNHardnessInput) : rawHNNPhysicalLength p%2=0 := by
  unfold rawHNNPhysicalLength
  rw [mul_assoc]
  simp

private theorem lastSite_even (p : RawHNNHardnessInput) :
    pathSiteIsOdd (Fin.last (rawHNNPhysicalLength p-1)) = false := by
  unfold pathSiteIsOdd
  have hL := pathLength_ge p
  have hE := pathLength_even p
  simp only [Fin.val_last]
  exact decide_eq_false (by omega)

private theorem readoutRows_length (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    (rawPartIMediatorFields params p).length = rawHNNPhysicalLength p-1 := by
  have h := congrArg List.length (rawPartIMediatorFields_exact params p)
  simpa only [List.length_map,List.length_ofFn] using h

private noncomputable def readoutAt (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) : PartIReadoutRow :=
  (rawPartIMediatorFields params p)[e.val]'((readoutRows_length params p).symm ▸ e.isLt)

private noncomputable def chunkAt (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) : PartIChunkFrame :=
  (rawPartIEmissionHeader params p,(readoutAt params p e,e.val))

private theorem chunkFrames_eq (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    rawPartIChunkFrames params p = List.ofFn (chunkAt params p) := by
  apply List.ext_getElem
  · simp only [rawPartIChunkFrames,List.length_map,List.length_zipIdx,List.length_ofFn,readoutRows_length]
  · intro j hj hk
    simp only [rawPartIChunkFrames,List.getElem_map,List.getElem_zipIdx,List.getElem_ofFn,chunkAt,readoutAt,Nat.zero_add]

noncomputable def partIOutputScales (params : PartIRationalParameters) (p : RawHNNHardnessInput) : PartIXYZScales :=
  let s := rawPartISetup params p
  ⟨s.parentPenalty.value,s.oddDrive.value,s.evenDrive.value,s.mediatorDrive.value,params.mediatorAxis⟩

private theorem header_scales (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    headerScales params.mediatorAxis (rawPartIEmissionHeader params p) = partIOutputScales params p := by
  simp only [headerScales,rawPartIEmissionHeader_setup]
  rfl

private theorem penalty_exact (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    (rawPartISetup params p).parentPenalty.value =
      ((rawPartISetup params p).parentPenalty.value.num.toNat : ℚ) := by
  obtain ⟨n,h⟩ := partIParentPenalty_nat params (rawHNNPartISetupInput p)
  change (rawPartISetup params p).parentPenalty.value = (n : ℚ) at h
  rw [h]
  simp only [Rat.num_natCast,Int.toNat_natCast]

private theorem readoutAt_value (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) :
    rowReadout (readoutAt params p e) =
      edgeReadout (rawPartISetup params p).mediatorDrive.value (rawPartIMediatorValues params p e) := by
  let L := rawPartIMediatorFields params p
  have hL : e.val < (L.map (fun r : PartIReadoutRow => ((r.val (Fin.last medD)).value,fun j : Fin medD => (r.val j.castSucc).value))).length := by
    simpa only [L,List.length_map,readoutRows_length] using e.isLt
  have h := congrArg (fun xs : List (ℚ × (Fin medD → ℚ)) => xs[e.val]?) (rawPartIMediatorFields_exact params p)
  rw [List.getElem?_eq_getElem hL,List.getElem_map,
    List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using e.isLt),List.getElem_ofFn] at h
  have h' := congrArg (fun d : ℚ × (Fin medD → ℚ) => mediatorReadout d.1 d.2) (Option.some.inj h)
  simpa only [L,rowReadout,readoutAt,edgeReadout,rawPartIMediatorValues_exact] using h'

noncomputable def rawPartIUnroundedXYZ (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    RationalXYZChain (nPath (rawHNNPhysicalLength p)) :=
  let S := rawPartISetup params p
  rationalPathXYZ ((by decide : 1≤2).trans (pathLength_ge p)) S.parentPenalty.value.num.toNat
    S.oddDrive.value S.evenDrive.value S.mediatorDrive.value params.mediatorAxis (rawPartIMediatorValues params p)

theorem rawPartIUnroundedXYZ_round (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    (rawPartIUnroundedXYZ params p).roundDown (rawPartISetup params p).outputPrecision =
      (rawPartIPhysicalAssembly params p).1 := rfl

private theorem headerPower_value (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    ((rawPartIEmissionHeader params p).entry (.inr (.inr ()))).value =
      (2 : ℚ)^(rawPartISetup params p).outputPrecision := by
  rw [rawPartIEmissionHeader_power,binaryTwoPower_exact]

private theorem edgeCoefficient (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) (k : Fin 4229) (b : Bool) (a : PauliAxis) :
    ((edgeRoundedTape params.mediatorAxis (slot b k.val a)).value (chunkAt params p e)).value =
      roundDyadicRat (rawPartISetup params p).outputPrecision
        (coeff (rawPartIUnroundedXYZ params p) (slot b (4229*e.val+k.val) a)) := by
  have h := pathChunk_slot ((by decide : 1≤2).trans (pathLength_ge p))
    (rawPartISetup params p).parentPenalty.value.num.toNat (partIOutputScales params p) (penalty_exact params p)
    (rawPartIMediatorValues params p) (bondLeft e) k b a
  change coeff (rawPartIUnroundedXYZ params p) (slot b (4229*e.val+k.val) a) =
    physicalChunk (partIOutputScales params p) (pathSiteIsOdd (bondLeft e))
      (decide (0<e.val)) (decide (e.val<rawHNNPhysicalLength p-1))
      (if he : e.val<rawHNNPhysicalLength p-1 then
        edgeReadout (partIOutputScales params p).mediatorDrive (rawPartIMediatorValues params p ⟨e.val,he⟩)
      else fun _ => 0) (slot b k.val a) at h
  rw [dite_eq_left e.isLt,decide_eq_true e.isLt] at h
  have h' := congrArg (roundDyadicRat (rawPartISetup params p).outputPrecision) h.symm
  rw [edgeRoundedTape_value _ _ _ _ (headerPower_value params p)]
  simpa only [chunkAt,header_scales,readoutAt_value,pathSiteIsOdd,bondLeft,Fin.val_mk,
    partIOutputScales] using! h'

private theorem lastCoefficient (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (k : Fin 4229) (b : Bool) (a : PauliAxis) :
    ((lastRoundedTape params.mediatorAxis (slot b k.val a)).value (rawPartIEmissionHeader params p)).value =
      roundDyadicRat (rawPartISetup params p).outputPrecision
        (coeff (rawPartIUnroundedXYZ params p) (slot b (4229*(rawHNNPhysicalLength p-1)+k.val) a)) := by
  let n := rawHNNPhysicalLength p
  let j : Fin n := ⟨n-1,by have := pathLength_ge p; omega⟩
  have h := pathChunk_slot ((by decide : 1≤2).trans (pathLength_ge p))
    (rawPartISetup params p).parentPenalty.value.num.toNat (partIOutputScales params p) (penalty_exact params p)
    (rawPartIMediatorValues params p) j k b a
  change coeff (rawPartIUnroundedXYZ params p) _ = _ at h
  rw [lastRoundedTape_value _ _ _ _ (headerPower_value params p), h]
  have hj : pathSiteIsOdd j = false := lastSite_even p
  have hp : 0<j.val := by change 0<n-1; have := pathLength_ge p; omega
  have hq : ¬ j.val<rawHNNPhysicalLength p-1 := Nat.lt_irrefl _
  simp only [header_scales,hp,hq,hj,dite_false,decide_true,decide_false]

private theorem rawChunkScalar (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    (∑ e : Fin (rawHNNPhysicalLength p-1),
      ((edgeChunkTape params.mediatorAxis .scalar).value (chunkAt params p e)).value) +
      ((lastChunkTape params.mediatorAxis .scalar).value (rawPartIEmissionHeader params p)).value =
        (rawPartIUnroundedXYZ params p).scalar := by
  symm
  have h := pathChunk_scalar ((by decide : 1≤2).trans (pathLength_ge p))
    (rawPartISetup params p).parentPenalty.value.num.toNat (partIOutputScales params p) (penalty_exact params p)
    (rawPartIMediatorValues params p)
  change (rawPartIUnroundedXYZ params p).scalar = _ at h
  rw [h]
  simp only [edgeChunkTape_value,lastChunkTape_value,chunkAt,header_scales,readoutAt_value,lastSite_even]
  rfl

private abbrev RationalRecord := Option RationalWordLetter
private def coefficientTargets (field : Bool) (n : ℕ) : List PartIXYZAddress :=
  (List.ofFn fun i : Fin n => List.ofFn fun a : Fin 3 => slot field i.val (responseAxisEquiv.symm a)).flatten

private def lastWidth (field : Bool) : ℕ := if field then 7 else 6

private noncomputable def chunkCoefficients (β : ℚ) (normalized field : Bool) (a : PartIChunkFrame) : List BinaryRational :=
  (coefficientTargets field 4229).map (fun k => (edgeOutputTape β normalized k).value a)

private noncomputable def lastCoefficients (β : ℚ) (normalized field : Bool) (a : PartIEmissionHeader) : List BinaryRational :=
  (coefficientTargets field (lastWidth field)).map (fun k => (lastOutputTape β normalized k).value a)

-- Outer row boundaries are removed while retaining each rational delimiter.
private noncomputable def concatenateRationalRows_polytime :
    TM2ComputableInPolyTime (encodedRows (encodedRows binaryRationalWord)) (encodedRows binaryRationalWord)
      (fun xs : List (List BinaryRational) => xs.flatten) := by
  let F := wordFilterMap_polytime (id : Option RationalRecord → Option RationalRecord) none
  refine {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := ?_}
  intro xs
  have h (xs : List (List BinaryRational)) :
      (encodedRows (encodedRows binaryRationalWord) xs).filterMap id =
        encodedRows binaryRationalWord xs.flatten := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simpa only [encodedRows,List.flatMap_cons,List.flatten_cons,List.flatMap_append,List.filterMap_append,
        List.filterMap_map,Function.comp_def,id,List.filterMap_some,List.filterMap_cons,List.filterMap_nil,List.append_nil]
        using congrArg (encodedRows binaryRationalWord a ++ ·) ih
  have G := F.outputsFun (encodedRows (encodedRows binaryRationalWord) xs)
  change TM2OutputsInTime F.tm _ (some (((encodedRows (encodedRows binaryRationalWord) xs).filterMap id).map _)) _ at G
  rw [h xs] at G
  exact G

noncomputable def rawPartIPrimaryCoefficients (params : PartIRationalParameters) (normalized field : Bool) (p : RawHNNHardnessInput) :
    List BinaryRational :=
  ((rawPartIChunkFrames params p).map (chunkCoefficients params.mediatorAxis normalized field)).flatten ++
    lastCoefficients params.mediatorAxis normalized field (rawPartIEmissionHeader params p)

private theorem rawPartIPrimaryCoefficients_canonical (params : PartIRationalParameters)
    (normalized field : Bool) (p : RawHNNHardnessInput) (q : BinaryRational)
    (hq : q ∈ rawPartIPrimaryCoefficients params normalized field p) : q.Canonical := by
  rw [rawPartIPrimaryCoefficients, List.mem_append] at hq
  rcases hq with hq | hq
  · obtain ⟨row,hr,hq⟩ := List.mem_flatten.mp hq
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hq
    exact (edgeOutputTape params.mediatorAxis normalized k).canonical r
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hq
    exact (lastOutputTape params.mediatorAxis normalized k).canonical _

private noncomputable def coefficientBatch {X A : Type} [Fintype A] {enc : X → List A}
    (blank : A) (ks : List PartIXYZAddress) (r : PartIXYZAddress → RationalTapeArithmetic enc) :
    TM2ComputableInPolyTime enc (encodedRows binaryRationalWord) (fun x => ks.map (fun k => (r k).value x)) := by
  let F := batch_polytime blank (ks.map r)
  refine {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := ?_}
  intro p
  simpa only [List.map_map,Function.comp_def] using F.outputsFun p

private noncomputable def emitCoefficientBatches {X Y A B : Type} [Fintype A] [Fintype B]
    {enc : X → List A} {row : Y → List B} {rows : X → List Y} {f : Y → List BinaryRational}
    {tail : X → List BinaryRational} (blankA : A) (blankB : B)
    (F : TM2ComputableInPolyTime enc (encodedRows row) rows)
    (G : TM2ComputableInPolyTime row (encodedRows binaryRationalWord) f)
    (H : TM2ComputableInPolyTime enc (encodedRows binaryRationalWord) tail) :
    TM2ComputableInPolyTime enc (encodedRows binaryRationalWord) (fun x => ((rows x).map f).flatten ++ tail x) := by
  let C := machineComposition_polytime F (machineMapRows_polytime G blankB) none
  let J := machineComposition_polytime C concatenateRationalRows_polytime none
  let Q := machineCollect_polytime J H blankA none
  refine {toTM2ComputableAux := Q.toTM2ComputableAux,time := Q.time,outputsFun := ?_}
  intro p
  simpa only [Function.comp_def,id,encodedRows,List.flatMap_append] using Q.outputsFun p

attribute [local irreducible] coefficientTargets rawPartIChunkFrames_polytime rawPartIEmissionHeader_polytime

private noncomputable def chunkCoefficients_polytime (β : ℚ) (normalized field : Bool) :
    TM2ComputableInPolyTime partIChunkWord (encodedRows binaryRationalWord) (chunkCoefficients β normalized field) :=
  coefficientBatch (.inl (.inl ())) (coefficientTargets field 4229) (edgeOutputTape β normalized)

private noncomputable def lastCoefficients_polytime (β : ℚ) (normalized field : Bool) :
    TM2ComputableInPolyTime tableWord (encodedRows binaryRationalWord) (lastCoefficients β normalized field) :=
  coefficientBatch none (coefficientTargets field (lastWidth field)) (lastOutputTape β normalized)

noncomputable def rawPartIPrimaryCoefficients_polytime (params : PartIRationalParameters) (normalized field : Bool) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows binaryRationalWord)
      (rawPartIPrimaryCoefficients params normalized field) := by
  let H := machineComposition_polytime (rawPartIEmissionHeader_polytime params)
    (lastCoefficients_polytime params.mediatorAxis normalized field) none
  exact emitCoefficientBatches (.inl ()) (.inl (.inl ())) (rawPartIChunkFrames_polytime params)
    (chunkCoefficients_polytime params.mediatorAxis normalized field) H

private noncomputable def rawScalars (params : PartIRationalParameters) (p : RawHNNHardnessInput) : List BinaryRational :=
  (rawPartIChunkFrames params p).map (fun a => (edgeChunkTape params.mediatorAxis .scalar).value a) ++
    [(lastChunkTape params.mediatorAxis .scalar).value (rawPartIEmissionHeader params p)]

private theorem rawScalars_canonical (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (r : BinaryRational) (hr : r∈rawScalars params p) : r.Canonical := by
  simp only [rawScalars,List.mem_append,List.mem_map,List.mem_singleton] at hr
  rcases hr with ⟨a,_,rfl⟩|rfl
  · exact (edgeChunkTape params.mediatorAxis .scalar).canonical a
  · exact (lastChunkTape params.mediatorAxis .scalar).canonical (rawPartIEmissionHeader params p)

private noncomputable def rawScalars_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows binaryRationalWord) (rawScalars params) := by
  let E := machineMapRows_polytime (edgeChunkTape params.mediatorAxis .scalar).machine (.inl (.inl ()))
  let C := machineComposition_polytime (rawPartIChunkFrames_polytime params) E none
  let S := batch_polytime none [lastChunkTape params.mediatorAxis .scalar]
  let R := machineComposition_polytime (rawPartIEmissionHeader_polytime params) S none
  let F := machineCollect_polytime C R (.inl ()) none
  refine {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := ?_}
  intro p
  simpa only [Function.comp_def,rawScalars,encodedRows,List.flatMap_append,List.map_cons,List.map_nil,id] using F.outputsFun p

private noncomputable def scalarSum (params : PartIRationalParameters) : RationalTapeArithmetic rawHNNHardnessTape where
  value := fun p => (binaryRationalFold .sum (rawScalars params p).reverse).1
  canonical := fun p => (binaryRationalFold_exact .sum _ fun r h =>
    rawScalars_canonical params p r (List.mem_reverse.mp h)).1
  machine := by
    let A := rawScalars_polytime params
    let S : TM2ComputableInPolyTime rawHNNHardnessTape
        (fun a : RationalFoldMachineInput => encodedRows binaryRationalWord a.operands)
        (fun p => ⟨rawScalars params p,rawScalars_canonical params p⟩) :=
      {toTM2ComputableAux := A.toTM2ComputableAux,time := A.time,outputsFun := A.outputsFun}
    let F := machineComposition_polytime S (binaryRationalFoldRows_polytime .sum) none
    exact F

private theorem sumFold (xs : List ℚ) : xs.foldr BinaryRationalFoldOp.sum.apply BinaryRationalFoldOp.sum.base = xs.sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.foldr_cons,List.sum_cons,BinaryRationalFoldOp.apply,ih]

private theorem scalarFold_value (xs : List BinaryRational) (hc : ∀ r∈xs, r.Canonical) :
    (binaryRationalFold .sum xs.reverse).1.value = (xs.map BinaryRational.value).sum := by
  have H := (binaryRationalFold_exact .sum xs.reverse (fun r h => hc r (List.mem_reverse.mp h))).2
  rw [H,sumFold,List.map_reverse,List.sum_reverse]

private theorem scalarSum_value (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    ((scalarSum params).value p).value = (rawPartIUnroundedXYZ params p).scalar := by
  have H := scalarFold_value (rawScalars params p) (rawScalars_canonical params p)
  unfold scalarSum
  rw [H]
  simp only [rawScalars,chunkFrames_eq,List.map_append,List.map_ofFn,Function.comp_def,
    List.map_cons,List.map_nil,List.sum_append,List.sum_ofFn,List.sum_cons,List.sum_nil,add_zero]
  exact rawChunkScalar params p

private noncomputable def rawHeaderRead (params : PartIRationalParameters) (i : PartIEmissionIndex) :
    RationalTapeArithmetic rawHNNHardnessTape :=
  fromTable (rawPartIEmissionHeader_polytime params) (read i)

private theorem rawHeaderRead_at (params : PartIRationalParameters) (i : PartIEmissionIndex) (p : RawHNNHardnessInput) :
    (rawHeaderRead params i).value p = (rawPartIEmissionHeader params p).entry i := rfl

noncomputable def rawPartIRoundedScalar (params : PartIRationalParameters) : RationalTapeArithmetic rawHNNHardnessTape :=
  roundWithPower (.inl ()) (rawHeaderRead params (.inr (.inr ()))) (scalarSum params)

theorem rawPartIRoundedScalar_value (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    ((rawPartIRoundedScalar params).value p).value = (rawPartIPhysicalAssembly params p).1.scalar := by
  have hp : ((rawHeaderRead params (.inr (.inr ()))).value p).value =
      (2 : ℚ)^(rawPartISetup params p).outputPrecision := by
    rw [rawHeaderRead_at,headerPower_value]
  have H := roundWithPower_value (.inl ()) (rawHeaderRead params (.inr (.inr ()))) (scalarSum params)
    p (rawPartISetup params p).outputPrecision hp
  exact H.trans (congrArg (roundDyadicRat (rawPartISetup params p).outputPrecision) (scalarSum_value params p))

private theorem rawHeaderRead_lower (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    (rawHeaderRead params (.inr (.inl 0))).value p = (hnnPairSetupRecord p.circuit).lower := by
  rw [rawHeaderRead_at]
  exact rawPartIEmissionHeader_threshold params p 0

private theorem rawHeaderRead_upper (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    (rawHeaderRead params (.inr (.inl 1))).value p = (hnnPairSetupRecord p.circuit).upper := by
  rw [rawHeaderRead_at]
  exact rawPartIEmissionHeader_threshold params p 1

private theorem rawHeaderRead_gap (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    (rawHeaderRead params (.inr (.inl 2))).value p = (hnnPairSetupRecord p.circuit).gap := by
  rw [rawHeaderRead_at]
  exact rawPartIEmissionHeader_threshold params p 2

private theorem rawHeaderRead_normalizer (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    (rawHeaderRead params (.inl 4)).value p = (rawPartISetup params p).normalizer := by
  rw [rawHeaderRead_at]
  exact rawPartIEmissionHeader_setup params p 4

noncomputable def rawPartIThreshold (params : PartIRationalParameters) (upper : Bool) :
    RationalTapeArithmetic rawHNNHardnessTape :=
  let blank : Unit ⊕ (Unit ⊕ Option CircuitPairLetter) := .inl ()
  let D := rawHeaderRead params (.inr (.inl 2))
  let slack := D.div blank (constant 4)
  let A := rawHeaderRead params (.inr (.inl 0))
  let B := rawHeaderRead params (.inr (.inl 1))
  let shift := if upper then B.sub blank slack else A.add blank slack
  (shift.sub blank (rawPartIRoundedScalar params)).div blank (rawHeaderRead params (.inl 4))

theorem rawPartIThreshold_value (params : PartIRationalParameters) (p : RawHNNHardnessInput) (upper : Bool) :
    ((rawPartIThreshold params upper).value p).value =
      let S := hnnPairSetupRecord p.circuit
      let T := partIRationalThresholds (rawPartIPhysicalAssembly params p).1 (rawPartIPhysicalAssembly params p).2
        S.lower.value S.upper.value
      if upper then T.2 else T.1 := by
  obtain ⟨ha,hb,hg⟩ := rawHNNInstance_thresholds_exact p
  have h : (hnnPairSetupRecord p.circuit).gap.value =
      (hnnPairSetupRecord p.circuit).upper.value-(hnnPairSetupRecord p.circuit).lower.value :=
    hg.trans (congrArg₂ Sub.sub hb ha).symm
  have H : (rawPartIPhysicalAssembly params p).2 = (rawPartISetup params p).normalizer.value := rfl
  cases upper <;> simp only [rawPartIThreshold,Bool.false_eq_true,ite_true,ite_false,div_rat,sub_rat,add_rat,
    constant_rat,rawPartIRoundedScalar_value,rawHeaderRead_lower,rawHeaderRead_upper,rawHeaderRead_gap,
    rawHeaderRead_normalizer,partIRationalThresholds,h,H]

private def axisValues {m : ℕ} (f : Fin m → PauliAxis → ℚ) : List ℚ :=
  (List.ofFn fun i : Fin m => List.ofFn fun a : Fin 3 => f i (responseAxisEquiv.symm a)).flatten

private theorem axisValues_blocks {N r c t : ℕ} (h : N=r*c+t) (f : Fin N → PauliAxis → ℚ) :
    axisValues f =
      (List.ofFn (fun e : Fin r => axisValues (fun k : Fin c => f ⟨e.val*c+k.val, by
        have h₀ := Nat.mul_le_mul_right c (Nat.succ_le_of_lt e.isLt)
        rw [Nat.succ_mul] at h₀
        have := k.isLt
        omega⟩))).flatten ++
      axisValues (fun k : Fin t => f ⟨r*c+k.val, by have := k.isLt; omega⟩) := by
  subst N
  unfold axisValues
  rw [List.ofFn_add]
  rw [List.flatten_append]
  congr 1
  rw [List.ofFn_mul,List.flatten_flatten]
  simp only [List.map_ofFn,Function.comp_def]
  rfl

/-- All coefficients use the established scalar, exchange, field order. -/
def rationalPartIXYZRecords {n : ℕ} (H : RationalXYZChain n) : List ℚ :=
  H.scalar :: (axisValues H.exchange ++ axisValues H.field)

theorem rationalPartIXYZRecords_forall {n : ℕ} (H : RationalXYZChain n) (P : ℚ → Prop)
    (hs : P H.scalar) (he : ∀ i a, P (H.exchange i a)) (hf : ∀ i a, P (H.field i a)) :
    ∀ q ∈ rationalPartIXYZRecords H, P q := by
  have hAxis {m : ℕ} (f : Fin m → PauliAxis → ℚ) (h : ∀ i a, P (f i a)) :
      ∀ q ∈ axisValues f, P q := by
    intro q hq
    unfold axisValues at hq
    obtain ⟨row,hrow,hq⟩ := List.mem_flatten.mp hq
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hrow
    rw [← hi] at hq
    obtain ⟨a,ha⟩ := List.mem_ofFn.mp hq
    exact ha ▸ h i (responseAxisEquiv.symm a)
  intro q hq
  simp only [rationalPartIXYZRecords,List.mem_cons,List.mem_append] at hq
  rcases hq with rfl | hq | hq
  · exact hs
  · exact hAxis H.exchange he q hq
  · exact hAxis H.field hf q hq

noncomputable def rawPartIOutputXYZ (params : PartIRationalParameters) (normalized : Bool) (p : RawHNNHardnessInput) :
    RationalXYZChain (nPath (rawHNNPhysicalLength p)) :=
  let G := rawPartIPhysicalAssembly params p
  if normalized then partIRationalNormalize G.1 G.2 else G.1

private def positionCount (field : Bool) (n : ℕ) : ℕ :=
  if field then nPath n else nPath n-1

private theorem positionCount_eq (field : Bool) {n : ℕ} (hn : 1≤n) :
    positionCount field n = (n-1)*4229+lastWidth field := by
  have h := nPath_eq n hn
  cases field <;> simp only [positionCount,lastWidth,Bool.false_eq_true,ite_true,ite_false] <;> omega

private theorem slot_round (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (normalized field : Bool) (j : ℕ) (hj : j<positionCount field (rawHNNPhysicalLength p)) (a : PauliAxis) :
    let r := roundDyadicRat (rawPartISetup params p).outputPrecision
      (coeff (rawPartIUnroundedXYZ params p) (slot field j a))
    (if normalized then r / (rawPartISetup params p).normalizer.value else r) =
      coeff (rawPartIOutputXYZ params normalized p) (slot field j a) := by
  cases field <;> cases normalized <;>
    simp only [positionCount,Bool.false_eq_true,ite_true,ite_false,slot] at hj ⊢ <;>
    simp only [coeff,hj,dite_true,rawPartIOutputXYZ,rawPartIPhysicalAssembly,rawPartIUnroundedXYZ,
      Bool.false_eq_true,ite_true,ite_false,partIRationalNormalize,RationalXYZChain.scale,RationalXYZChain.roundDown,
      RationalXYZChain.scalarless,div_eq_mul_inv,one_mul,mul_comm]

attribute [local irreducible] rawPartIOutputXYZ rawPartIUnroundedXYZ

private theorem rawPartIPrimaryCoefficients_value (params : PartIRationalParameters) (normalized field : Bool)
    (p : RawHNNHardnessInput) :
    (rawPartIPrimaryCoefficients params normalized field p).map BinaryRational.value =
      axisValues (fun i : Fin (positionCount field (rawHNNPhysicalLength p)) => fun a =>
        coeff (rawPartIOutputXYZ params normalized p) (slot field i.val a)) := by
  have hn := (by decide : 1≤2).trans (pathLength_ge p)
  let f (i : Fin (positionCount field (rawHNNPhysicalLength p))) (a : PauliAxis) :=
    coeff (rawPartIOutputXYZ params normalized p) (slot field i.val a)
  have he := axisValues_blocks (positionCount_eq field hn) f
  change _ = axisValues f
  rw [he]
  dsimp only [f]
  simp only [rawPartIPrimaryCoefficients,chunkFrames_eq,List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def]
  have hNorm : ((rawPartIEmissionHeader params p).entry (.inl 4)).value =
      (rawPartISetup params p).normalizer.value :=
    congrArg BinaryRational.value (rawPartIEmissionHeader_setup params p 4)
  apply congrArg₂ List.append
  · apply congrArg List.flatten
    apply congrArg List.ofFn
    funext e
    unfold chunkCoefficients coefficientTargets axisValues
    simp only [List.map_flatten,List.map_ofFn,Function.comp_def]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext k
    apply congrArg List.ofFn
    funext a
    rw [edgeOutputTape_value,edgeCoefficient]
    have hn' := positionCount_eq field hn
    have H := Nat.mul_le_mul_right 4229 (Nat.succ_le_of_lt e.isLt)
    rw [Nat.succ_mul] at H
    have hk := k.isLt
    have hb : 4229*e.val+k.val < positionCount field (rawHNNPhysicalLength p) := by omega
    simpa only [chunkAt,hNorm,Nat.mul_comm] using
      slot_round params p normalized field (4229*e.val+k.val) hb (responseAxisEquiv.symm a)
  · unfold lastCoefficients coefficientTargets axisValues
    simp only [List.map_flatten,List.map_ofFn,Function.comp_def]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext k
    apply congrArg List.ofFn
    funext a
    have hk : k.val<4229 := k.isLt.trans_le (by cases field <;> decide)
    have h := lastCoefficient params p ⟨k.val,hk⟩ field (responseAxisEquiv.symm a)
    change ((lastRoundedTape params.mediatorAxis (slot field k.val (responseAxisEquiv.symm a))).value
      (rawPartIEmissionHeader params p)).value = _ at h
    rw [lastOutputTape_value,h]
    have hn' := positionCount_eq field hn
    have hb : 4229*(rawHNNPhysicalLength p-1)+k.val < positionCount field (rawHNNPhysicalLength p) := by
      have := k.isLt
      omega
    simpa only [hNorm,Nat.mul_comm] using
      slot_round params p normalized field (4229*(rawHNNPhysicalLength p-1)+k.val) hb (responseAxisEquiv.symm a)

private noncomputable def scalarOutput (params : PartIRationalParameters) (normalized : Bool) :
    RationalTapeArithmetic rawHNNHardnessTape :=
  if normalized then constant 0 else rawPartIRoundedScalar params

private theorem scalarOutput_value (params : PartIRationalParameters) (normalized : Bool) (p : RawHNNHardnessInput) :
    ((scalarOutput params normalized).value p).value = (rawPartIOutputXYZ params normalized p).scalar := by
  cases normalized <;> simp only [scalarOutput,Bool.false_eq_true,ite_true,ite_false,rawPartIOutputXYZ,rawPartIRoundedScalar_value,
    constant_rat,partIRationalNormalize,RationalXYZChain.scale,RationalXYZChain.scalarless,mul_zero]

/-- The ordered coefficients followed by the supplied decision threshold routines. -/
noncomputable def rawPartIXYZRecordsWithThresholds (params : PartIRationalParameters) (normalized : Bool)
    (lower upper : RationalTapeArithmetic rawHNNHardnessTape) (p : RawHNNHardnessInput) : List BinaryRational :=
  (scalarOutput params normalized).value p ::
    (rawPartIPrimaryCoefficients params normalized false p ++ rawPartIPrimaryCoefficients params normalized true p ++
      [lower.value p,upper.value p])

theorem rawPartIXYZRecordsWithThresholds_canonical (params : PartIRationalParameters) (normalized : Bool)
    (lower upper : RationalTapeArithmetic rawHNNHardnessTape) (p : RawHNNHardnessInput)
    (q : BinaryRational) (hq : q ∈ rawPartIXYZRecordsWithThresholds params normalized lower upper p) :
    q.Canonical := by
  simp only [rawPartIXYZRecordsWithThresholds, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | (h | h) | rfl | rfl
  · exact (scalarOutput params normalized).canonical p
  · exact rawPartIPrimaryCoefficients_canonical params normalized false p q h
  · exact rawPartIPrimaryCoefficients_canonical params normalized true p q h
  · exact lower.canonical p
  · exact upper.canonical p

noncomputable def rawPartIXYZOutputRecords (params : PartIRationalParameters) (normalized : Bool) :
    RawHNNHardnessInput → List BinaryRational :=
  rawPartIXYZRecordsWithThresholds params normalized (rawPartIThreshold params false) (rawPartIThreshold params true)

noncomputable def rawPartIXYZWithThresholds_polytime (params : PartIRationalParameters) (normalized : Bool)
    (lower upper : RationalTapeArithmetic rawHNNHardnessTape) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows binaryRationalWord)
      (rawPartIXYZRecordsWithThresholds params normalized lower upper) := by
  let S := batch_polytime (.inl ()) [scalarOutput params normalized]
  let E := rawPartIPrimaryCoefficients_polytime params normalized false
  let F := rawPartIPrimaryCoefficients_polytime params normalized true
  let T := batch_polytime (.inl ()) [lower,upper]
  let first := machineCollect_polytime S E (.inl ()) none
  let last := machineCollect_polytime F T (.inl ()) none
  let M := machineCollect_polytime first last (.inl ()) none
  refine {toTM2ComputableAux := M.toTM2ComputableAux,time := M.time,outputsFun := ?_}
  intro p
  simpa only [rawPartIXYZRecordsWithThresholds,Function.comp_def,id,encodedRows,List.map_cons,List.map_nil,
    List.flatMap_cons,List.flatMap_nil,List.flatMap_append,List.append_nil,List.append_assoc] using M.outputsFun p

/-- Generate the full rounded XYZ coefficients and final thresholds from the original circuit.
The normalized mode writes the scalarless XYZ decision instance. -/
noncomputable def rawPartIXYZOutput_polytime (params : PartIRationalParameters) (normalized : Bool) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows binaryRationalWord)
      (rawPartIXYZOutputRecords params normalized) :=
  rawPartIXYZWithThresholds_polytime params normalized (rawPartIThreshold params false) (rawPartIThreshold params true)

private theorem axisValues_exchange {n : ℕ} (H : RationalXYZChain n) :
    axisValues (fun i : Fin (n-1) => fun a => coeff H (.exchange i.val a)) = axisValues H.exchange := by
  congr 1
  funext i a
  exact dite_eq_left i.isLt

private theorem axisValues_field {n : ℕ} (H : RationalXYZChain n) :
    axisValues (fun i : Fin n => fun a => coeff H (.field i.val a)) = axisValues H.field := by
  congr 1
  funext i a
  exact dite_eq_left i.isLt

theorem rawPartIXYZWithThresholds_exact (params : PartIRationalParameters) (normalized : Bool)
    (lower upper : RationalTapeArithmetic rawHNNHardnessTape) (p : RawHNNHardnessInput) :
    (rawPartIXYZRecordsWithThresholds params normalized lower upper p).map BinaryRational.value =
      rationalPartIXYZRecords (rawPartIOutputXYZ params normalized p) ++ [(lower.value p).value,(upper.value p).value] := by
  simp only [rawPartIXYZRecordsWithThresholds,List.map_cons,List.map_nil,List.map_append,scalarOutput_value,
    rawPartIPrimaryCoefficients_value,Bool.false_eq_true,ite_true,ite_false,
    rationalPartIXYZRecords,List.cons_append,List.append_assoc,positionCount,slot,axisValues_field]
  apply congrArg (List.cons _)
  apply congrArg (· ++ _)
  exact axisValues_exchange (rawPartIOutputXYZ params normalized p)

/-- Each output record has the exact value of the corresponding physical coefficient or final threshold. -/
theorem rawPartIXYZOutput_exact (params : PartIRationalParameters) (normalized : Bool) (p : RawHNNHardnessInput) :
    (rawPartIXYZOutputRecords params normalized p).map BinaryRational.value =
      let S := hnnPairSetupRecord p.circuit
      let F := rawPartIPhysicalAssembly params p
      let T := partIRationalThresholds F.1 F.2 S.lower.value S.upper.value
      rationalPartIXYZRecords (rawPartIOutputXYZ params normalized p) ++ [T.1,T.2] := by
  simp only [rawPartIXYZOutputRecords,rawPartIXYZWithThresholds_exact,rawPartIThreshold_value,
    Bool.false_eq_true,ite_true,ite_false]

private theorem axisValues_length {n : ℕ} (f : Fin n → PauliAxis → ℚ) :
    (axisValues f).length=3*n := by
  simp [axisValues,List.length_flatten,List.map_ofFn,List.sum_ofFn,Nat.mul_comm]

/-- Every exchange, field, scalar and threshold record is present in the emitted list. -/
theorem rawPartIXYZOutput_length (params : PartIRationalParameters) (normalized : Bool) (p : RawHNNHardnessInput) :
    (rawPartIXYZOutputRecords params normalized p).length = xyzCoefficientCount (nPath (rawHNNPhysicalLength p))+2 := by
  have H := congrArg List.length (rawPartIXYZOutput_exact params normalized p)
  simp only [List.length_map,rationalPartIXYZRecords,List.length_cons,List.length_append,
    List.length_nil,axisValues_length,xyzCoefficientCount] at H ⊢
  omega

end QMA1D
