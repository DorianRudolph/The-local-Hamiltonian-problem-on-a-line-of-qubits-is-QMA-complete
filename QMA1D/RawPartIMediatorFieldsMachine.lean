import QMA1D.RawPartIBondTablesMachine
import QMA1D.RationalPathMediatorPhysical

/-! Lower the generated mediator tables to the central readout's Pauli fields and scalar. -/

namespace QMA1D

open Turing RationalTapeArithmetic

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private abbrev Drive := {t : BinaryRational // t.Canonical}
private abbrev MediatorFrame := Drive × CanonicalTable medD
private abbrev MediatorFieldLetter := Option RationalWordLetter ⊕ RationalWordLetter

private def fieldFrameWord (t : MediatorFrame) : List MediatorFieldLetter :=
  framedRow (binaryRationalWord t.1.val) (tableWord t.2)

private noncomputable def readDrive : RationalTapeArithmetic fieldFrameWord :=
  .ofFilter (fun a => a.1.val) (fun a => a.1.property)
    (Sum.elim (fun _ => none) some) (fun a => by
      simp only [fieldFrameWord, framedRow, List.filterMap_append, List.filterMap_map, Function.comp_def,
        Sum.elim_inl, Sum.elim_inr, List.filterMap_some, List.filterMap_none, List.nil_append])

private noncomputable def readTable_polytime :
    TM2ComputableInPolyTime fieldFrameWord tableWord Prod.snd := by
  let F := wordFilterMap_polytime (fun a : MediatorFieldLetter => a.elim some (fun _ => none)) none
  refine {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := ?_}
  intro a
  simpa only [fieldFrameWord, framedRow, List.filterMap_append, List.filterMap_map, Function.comp_def,
    Sum.elim_inl, Sum.elim_inr, List.filterMap_some, List.filterMap_none, List.append_nil] using F.outputsFun (fieldFrameWord a)

private noncomputable def controlOutput (r : Fin medD) : RationalTapeArithmetic fieldFrameWord :=
  let blank : MediatorFieldLetter := .inl none
  let u := through readTable_polytime (tableRead r) none
  let c := constant (centralProductRat medD r.val)
  (c.div blank ((readDrive.pow blank 2).pow blank r.val)).mul blank u

private theorem controlOutput_value (a : MediatorFrame) (r : Fin medD) :
    ((controlOutput r).value a).value = mediatorControlCoefficientRat a.1.val.value (fun k => (a.2.val k).value) r := by
  simp only [controlOutput, mul_rat, div_rat, pow_value, constant_rat, through_value, tableRead_value,
    mediatorControlCoefficientRat, readDrive, ofFilter]

private def readoutColumn (i : Fin (medD+1)) (r : Fin medD) : ℚ :=
  Fin.lastCases ((mediatorBasisFieldsRat r).1 + ∑ j, (mediatorBasisFieldsRat r).2 j / 2)
    (fun j => -((mediatorBasisFieldsRat r).2 j / 2)) i

private noncomputable def weightedRecord {n : ℕ} (c : Fin n → ℚ) :
    RationalTapeArithmetic (tableWord (n := n)) :=
  sumFin none (fun r : Fin n => (tableRead r).mul none (constant (c r)))

private noncomputable def weightedRecords {n m : ℕ} (c : Fin m → Fin n → ℚ) (a : CanonicalTable n) :
    CanonicalTable m :=
  tableResult (fun i => weightedRecord (c i)) a

private theorem weightedRecords_value {n m : ℕ} (a : CanonicalTable n) (c : Fin m → Fin n → ℚ) (i : Fin m) :
    ((weightedRecords c a).val i).value = ∑ r, (a.val r).value * c i r := by
  simp only [weightedRecords, tableResult, weightedRecord, sumFin_value, mul_rat, tableRead_value, constant_rat]

/-- The first records are the physical Z fields. The final record is the scalar shift. -/
noncomputable def mediatorFieldTable (a : MediatorFrame) : CanonicalTable (medD+1) :=
  weightedRecords readoutColumn (tableResult controlOutput a)

noncomputable def mediatorFieldTable_polytime :
    TM2ComputableInPolyTime fieldFrameWord tableWord mediatorFieldTable :=
  @machineComposition_polytime MediatorFrame (CanonicalTable medD) (CanonicalTable (medD+1))
    MediatorFieldLetter (Option RationalWordLetter) (Option RationalWordLetter)
    fieldFrameWord tableWord tableWord (tableResult controlOutput) (weightedRecords readoutColumn)
    (tableWrite (.inl none) controlOutput) (tableWrite none (fun i => weightedRecord (readoutColumn i))) none

private theorem mediatorFieldTable_value (a : MediatorFrame) (i : Fin (medD+1)) :
    ((mediatorFieldTable a).val i).value =
      ∑ r, mediatorControlCoefficientRat a.1.val.value (fun k => (a.2.val k).value) r * readoutColumn i r := by
  rw [mediatorFieldTable, weightedRecords_value]
  apply Finset.sum_congr rfl
  intro r _
  exact congrArg (· * readoutColumn i r) (controlOutput_value a r)

theorem mediatorFieldTable_Z (a : MediatorFrame) (j : Fin medD) :
    ((mediatorFieldTable a).val j.castSucc).value =
      -((mediatorPhysicalFieldsRat a.1.val.value (fun k => (a.2.val k).value)).2 j / 2) := by
  simp only [mediatorFieldTable_value, readoutColumn, Fin.lastCases_castSucc, mediatorPhysicalFieldsRat, mul_neg]
  rw [Finset.sum_neg_distrib, Finset.sum_div]
  simp only [mul_div_assoc]

theorem mediatorFieldTable_scalar (a : MediatorFrame) :
    ((mediatorFieldTable a).val (Fin.last medD)).value =
      let f := mediatorPhysicalFieldsRat a.1.val.value (fun k => (a.2.val k).value)
      f.1 + ∑ j, f.2 j / 2 := by
  simp only [mediatorFieldTable_value, readoutColumn, Fin.lastCases_last, mediatorPhysicalFieldsRat, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum, mul_div_assoc, Finset.sum_div]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin medD))) (t := (Finset.univ : Finset (Fin medD)))]

private noncomputable def generatedDrive (params : PartIRationalParameters) (p : RawHNNHardnessInput) : Drive :=
  ⟨(rawPartIMediatorDrive params).value p,(rawPartIMediatorDrive params).canonical p⟩

private noncomputable def canonicalDrive_polytime {X A : Type} {word : X → List A}
    (D : RationalTapeArithmetic word) :
    TM2ComputableInPolyTime word (fun a : Drive => binaryRationalWord a.val)
      (fun p => ⟨D.value p,D.canonical p⟩) :=
  {toTM2ComputableAux := D.machine.toTM2ComputableAux,time := D.machine.time,outputsFun := D.machine.outputsFun}

private noncomputable def generatedDrive_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (fun a : Drive => binaryRationalWord a.val) (generatedDrive params) :=
  canonicalDrive_polytime (rawPartIMediatorDrive params)

/-- Lower every mediator row emitted by the original circuit. -/
noncomputable def rawPartIMediatorFields (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    List (CanonicalTable (medD+1)) :=
  (rawPartIMediatorTables params p).map (fun r => mediatorFieldTable (generatedDrive params p,r))

/-- The circuit-to-mediator machine also supplies the physical readout field and scalar records. -/
noncomputable def rawPartIMediatorFields_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows tableWord) (rawPartIMediatorFields params) := by
  let F := machineGeneratedFrames_polytime (generatedDrive_polytime params) (rawPartIMediatorTables_polytime params)
    (.inl ()) (.inr false)
  let G := machineComposition_polytime F (machineMapRows_polytime mediatorFieldTable_polytime (.inl none)) none
  refine {toTM2ComputableAux := G.toTM2ComputableAux,time := G.time,outputsFun := ?_}
  intro p
  simpa only [rawPartIMediatorFields, Function.comp_def, List.map_map] using G.outputsFun p

/-- The generated readout records implement the exact longitudinal fields and offset for each mediator. -/
theorem rawPartIMediatorFields_exact (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    (rawPartIMediatorFields params p).map (fun r => ((r.val (Fin.last medD)).value,fun j : Fin medD => (r.val j.castSucc).value)) =
      List.ofFn (fun e : Fin (rawHNNPhysicalLength p-1) =>
        let f := mediatorPhysicalFieldsRat (rawPartISetup params p).mediatorDrive.value
          (rationalPathMediatorSolution params.mediatorAxis (rawPartISetup params p).mediatorDrive.value
            (rationalPathSiteTables (rawPartIHNNMatrix p) (rawPartISetup params p).oddDrive.value
              (rawPartISetup params p).evenDrive.value params.siteGram params.siteStride params.siteExtra params.contactExtra
              (handoffSitePrecision params p)) e)
        (f.1+∑ j, f.2 j/2,fun j => -(f.2 j/2))) := by
  let pack := fun u : Fin medD → ℚ =>
    let f := mediatorPhysicalFieldsRat (rawPartISetup params p).mediatorDrive.value u
    (f.1+∑ j, f.2 j/2,fun j => -(f.2 j/2))
  have h : (rawPartIMediatorFields params p).map (fun r => ((r.val (Fin.last medD)).value,fun j : Fin medD => (r.val j.castSucc).value)) =
      (rawPartIMediatorTables params p).map (pack ∘ fun r : CanonicalTable medD => fun j => (r.val j).value) := by
    rw [rawPartIMediatorFields, List.map_map]
    apply List.map_congr_left
    intro r _
    apply Prod.ext
    · simpa only [pack, Function.comp_apply, generatedDrive, rawPartIMediatorDrive_exact] using
        mediatorFieldTable_scalar (generatedDrive params p,r)
    · funext j
      simpa only [pack, Function.comp_apply, generatedDrive, rawPartIMediatorDrive_exact] using
        mediatorFieldTable_Z (generatedDrive params p,r) j
  rw [h, ← List.map_map, rawPartIMediatorTables_exact, List.map_ofFn]
  rfl

end QMA1D
