import QMA1D.RawHNNGateTableMachine

/-! Record the endpoint projectors and ancilla initialization region directly
from the original ancilla count and generated HNN schedule. -/

namespace QMA1D

open Turing

structure RawHNNHardnessInput where
  circuit : HNNPairScheduleInput
  ancillas : ℕ
  ancillasValid : ancillas ≤ circuit.width

def rawHNNHardnessTape (p : RawHNNHardnessInput) : List (Unit ⊕ (Unit ⊕ Option CircuitPairLetter)) :=
  (unaryRationalWord p.ancillas).map Sum.inl++(hnnPairScheduleEncoding p.circuit).map Sum.inr

abbrev HNNPhysicalGateTag := HNNBondPosition × Option CircuitAdjacentGate
abbrev HNNAncillaGateTag := HNNPhysicalGateTag × Bool

private def markAncillaZone {A : Type} : ℕ → List A → List (A × Bool)
  | _, [] => []
  | 0, x::xs => (x,false)::markAncillaZone 0 xs
  | n+1, x::xs => (x,true)::markAncillaZone n xs

private theorem zippedAncillaZone {A : Type} (n : ℕ) (xs : List A) :
    (zipWithDefaults none false (xs.map some) (List.replicate n true)).filterMap
      (fun x => x.1.map (fun y => (y,x.2)))=markAncillaZone n xs := by
  induction xs generalizing n with
  | nil =>
    cases n <;> simp only [List.map_nil,zipWithDefaults,List.filterMap_map,Function.comp_def,Option.map_none,
      List.filterMap_none,markAncillaZone]
  | cons x xs ih =>
    cases n with
    | zero =>
      have he : markAncillaZone 0 (x::xs)=(x::xs).map (fun y => (y,false)) := by
        have h₀ (ys : List A) : markAncillaZone 0 ys=ys.map (fun y => (y,false)) := by
          induction ys with
          | nil => rfl
          | cons z zs hz => exact congrArg ((z,false)::·) hz
        exact h₀ _
      rw [he]
      simp only [List.replicate_zero,List.map_cons,zipWithDefaults,List.filterMap_cons,List.filterMap_map,
        Function.comp_def,Option.map_some,List.filterMap_eq_map']
    | succ n =>
      exact congrArg ((x,true)::·) (ih n)

private def ancillaPositionLabel (_ : Unit) : Option (Option HNNPhysicalGateTag ⊕ Bool) ×
    Option (Option HNNPhysicalGateTag ⊕ Bool) := (some (.inr true),some (.inr true))

private noncomputable def hnnAncillaPositionCount_polytime :
    TM2ComputableInPolyTime unaryRationalWord id
      (fun n => (List.replicate (2*n) true).map (Sum.inr : Bool → Option HNNPhysicalGateTag ⊕ Bool)) := by
  let F := wordExpandTwo_polytime ancillaPositionLabel (.inr false)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : (unaryRationalWord p).flatMap
      (fun x => (ancillaPositionLabel x).1.toList++(ancillaPositionLabel x).2.toList)=
        List.replicate (2*p) (.inr true : Option HNNPhysicalGateTag ⊕ Bool) := by
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [show 2*(p+1)=2+2*p by omega,List.replicate_add]
      exact congrArg (fun ys => (Sum.inr true : Option HNNPhysicalGateTag ⊕ Bool)::Sum.inr true::ys) ih
  simpa only [he,List.map_replicate,id] using F.outputsFun (unaryRationalWord p)

private def hnnAncillaZone (p : RawHNNHardnessInput) : List HNNAncillaGateTag :=
  markAncillaZone (2*p.ancillas) (hnnPairPositionGateRows p.circuit)

private noncomputable def hnnAncillaZone_polytime :
    TM2ComputableInPolyTime rawHNNHardnessTape id hnnAncillaZone := by
  let A : TM2ComputableInPolyTime (fun p : RawHNNHardnessInput => unaryRationalWord p.ancillas) id
      (fun p => (List.replicate (2*p.ancillas) true).map (Sum.inr : Bool → Option HNNPhysicalGateTag ⊕ Bool)) :=
    {toTM2ComputableAux:=hnnAncillaPositionCount_polytime.toTM2ComputableAux,
      time:=hnnAncillaPositionCount_polytime.time,
      outputsFun:=fun p => hnnAncillaPositionCount_polytime.outputsFun p.ancillas}
  let R := machineMapOutputLetters_polytime hnnPairPositionGateRows_polytime
    (fun x => (.inl (some x) : Option HNNPhysicalGateTag ⊕ Bool)) (.firstPair,none) (.inr false)
  let B : TM2ComputableInPolyTime (fun p : RawHNNHardnessInput => hnnPairScheduleEncoding p.circuit) id
      (fun p => ((hnnPairPositionGateRows p.circuit).map some).map (Sum.inl : Option HNNPhysicalGateTag → _)) :=
    {toTM2ComputableAux:=R.toTM2ComputableAux,time:=R.time,outputsFun:=fun p => by
      simpa only [List.map_map,Function.comp_def,id] using R.outputsFun p.circuit}
  let F := machineEncodedAppend_polytime A B () (.inl ()) (.inr false)
  let Z := machineComposition_polytime F (taggedPadZip_polytime (none : Option HNNPhysicalGateTag) false) (.inr false)
  let G := machineComposition_polytime Z
    (wordFilterMap_polytime (fun x : Option HNNPhysicalGateTag × Bool => x.1.map (fun y => (y,x.2)))
      ((.firstPair,none),false)) (none,false)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have he : taggedPadZip none false ((List.replicate (2*p.ancillas) true).map Sum.inr++
      ((hnnPairPositionGateRows p.circuit).map some).map Sum.inl)=
      zipWithDefaults none false ((hnnPairPositionGateRows p.circuit).map some) (List.replicate (2*p.ancillas) true) := by
    unfold taggedPadZip taggedLeft taggedRight
    simp only [List.filterMap_append,List.filterMap_map,Function.comp_def,Sum.elim_inl,Sum.elim_inr,
      List.filterMap_none,List.filterMap_some,List.nil_append,List.append_nil,List.filterMap_eq_map']
  have h := G.outputsFun p
  simp only [Function.comp_def,id] at h
  rw [he,zippedAncillaZone] at h
  exact h

structure HNNBondGeometryTag where
  position : HNNBondPosition
  gate : Option CircuitAdjacentGate
  first : Bool
  last : Bool
  sourceAncilla : Bool

instance : Fintype HNNBondGeometryTag :=
  Fintype.ofEquiv (HNNPhysicalGateTag × Bool × Bool × Bool)
    { toFun := fun x => ⟨x.1.1,x.1.2,x.2.1,x.2.2.1,x.2.2.2⟩
      invFun := fun x => ((x.position,x.gate),x.first,x.last,x.sourceAncilla)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private def hnnGeometryTag (x : HNNAncillaGateTag) (first last : Bool) : HNNBondGeometryTag :=
  ⟨x.1.1,x.1.2,first,last,
    x.2 && hnnRuleAtPosition .moveOnly x.1.1⟩

private abbrev GeometryState := Bool × Option HNNAncillaGateTag

private def geometryScan (s : GeometryState) (x : HNNAncillaGateTag) :
    GeometryState × Option HNNBondGeometryTag :=
  match s.2 with
  | none => ((true,some x),none)
  | some prev => ((false,some x),some (hnnGeometryTag prev s.1 false))

private def geometryEnd (s : GeometryState) : Option HNNBondGeometryTag :=
  s.2.map (fun x => hnnGeometryTag x s.1 true)

private def bondGeometryWord : Bool → List HNNAncillaGateTag → List HNNBondGeometryTag
  | _, [] => []
  | first, x::xs => hnnGeometryTag x first xs.isEmpty::bondGeometryWord false xs

private theorem bondGeometryScan_exact (xs : List HNNAncillaGateTag) (first : Bool) (x : HNNAncillaGateTag) :
    columnScan geometryScan (fun s => (geometryEnd s).toList) (first,some x) xs=bondGeometryWord first (x::xs) := by
  induction xs generalizing first x with
  | nil => rfl
  | cons y ys ih => exact congrArg (hnnGeometryTag x first false::·) (ih false y)

private noncomputable def bondGeometryWord_polytime :
    TM2ComputableInPolyTime (id : List HNNAncillaGateTag → _) id (bondGeometryWord true) := by
  let z := hnnGeometryTag ((.firstPair,none),false) true true
  let A := columnScanOptional_polytime (true,none) geometryScan geometryEnd z
  let F := machineComposition_polytime A (wordReverse_polytime z) z
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have he : columnScan geometryScan (fun s => (geometryEnd s).toList) (true,none) p=bondGeometryWord true p := by
    cases p with
    | nil => rfl
    | cons x xs => exact bondGeometryScan_exact xs true x
  simpa only [Function.comp_def,List.reverse_reverse,he,id] using F.outputsFun p

def rawHNNBondGeometry (p : RawHNNHardnessInput) : List HNNBondGeometryTag :=
  bondGeometryWord true (hnnAncillaZone p)

/-- Generate the onsite boundary and ancilla flags for each HNN bond. -/
noncomputable def rawHNNBondGeometry_polytime :
    TM2ComputableInPolyTime rawHNNHardnessTape id rawHNNBondGeometry :=
  machineComposition_polytime hnnAncillaZone_polytime bondGeometryWord_polytime ((.firstPair,none),false)

private theorem markAncillaZone_length {A : Type} (n : ℕ) (xs : List A) :
    (markAncillaZone n xs).length=xs.length := by
  induction xs generalizing n with
  | nil => cases n <;> rfl
  | cons x xs ih => cases n <;> simp only [markAncillaZone,List.length_cons,ih]

private theorem markAncillaZone_get {A : Type} (n : ℕ) (xs : List A) (i : ℕ)
    (hi : i < (markAncillaZone n xs).length) :
    (markAncillaZone n xs)[i]=(xs[i]'(markAncillaZone_length n xs ▸ hi),decide (i<n)) := by
  induction xs generalizing n i with
  | nil => cases n <;> simp [markAncillaZone] at hi
  | cons x xs ih =>
    cases n <;> cases i <;> simp only [markAncillaZone,List.getElem_cons_zero,List.getElem_cons_succ,
      Nat.not_lt_zero,decide_false,Nat.zero_lt_succ,decide_true,Nat.succ_lt_succ_iff] <;> first | rfl | apply ih

private theorem bondGeometryWord_length (first : Bool) (xs : List HNNAncillaGateTag) :
    (bondGeometryWord first xs).length=xs.length := by
  induction xs generalizing first with
  | nil => rfl
  | cons x xs ih => simp only [bondGeometryWord,List.length_cons,ih]

private theorem bondGeometryWord_get (first : Bool) (xs : List HNNAncillaGateTag) (i : ℕ)
    (hi : i < (bondGeometryWord first xs).length) :
    (bondGeometryWord first xs)[i]=hnnGeometryTag
      (xs[i]'(bondGeometryWord_length first xs ▸ hi))
      (first && decide (i=0)) (decide (i+1=xs.length)) := by
  induction xs generalizing first i with
  | nil => simp [bondGeometryWord] at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      cases xs with
      | nil => simp [bondGeometryWord]
      | cons y ys =>
        have hn : 1 ≠ (x::y::ys).length := by simp only [List.length_cons]; omega
        simpa only [bondGeometryWord,List.getElem_cons_zero,Bool.and_true,decide_true,List.isEmpty_cons,
          Nat.zero_add,hn,decide_false]
    | succ i =>
      simpa only [bondGeometryWord,List.getElem_cons_succ,Nat.succ_ne_zero,decide_false,Bool.and_false,
        Bool.false_and,List.length_cons,Nat.add_left_inj] using ih false i (by exact Nat.le_of_succ_le_succ hi)

theorem rawHNNBondGeometry_exact (p : RawHNNHardnessInput) :
    let g := (routeCircuitWithWork p.circuit.gates).1
    let L := 2*p.circuit.width*(g.length+1)
    rawHNNBondGeometry p=(List.range (L-1)).map (fun i =>
      ⟨hnnBondPosition p.circuit.width i,hnnWireGateSlot p.circuit.width g i,
        decide (i=0),decide (i+1=L-1),decide (i%2=0 ∧ i/2<p.ancillas)⟩) := by
  intro g L
  unfold rawHNNBondGeometry hnnAncillaZone
  rw [hnnPairPositionGateRows_exact]
  apply List.ext_getElem
  · simp only [bondGeometryWord_length,markAncillaZone_length,List.length_map,List.length_range,g,L]
  · intro j hj hk
    simp only [bondGeometryWord_get,markAncillaZone_get,hnnGeometryTag,List.getElem_map,List.getElem_range,
      Bool.true_and,markAncillaZone_length,List.length_map,List.length_range,hnnRule_atPosition,HNNRule.atBond,g,L]
    congr 1
    have hc : j<2*p.ancillas ↔ j/2<p.ancillas := by omega
    by_cases h : j%2=0 <;> simp [h,hc]

end QMA1D
