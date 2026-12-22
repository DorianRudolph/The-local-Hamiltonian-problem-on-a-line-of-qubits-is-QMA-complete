import QMA1D.RawPartISiteBasisMachine
import QMA1D.PartIMediatorTableMachine
import QMA1D.BinaryPartITables

/-! Generate every Part I site and mediator table from the circuit and ancilla count. -/

namespace QMA1D

open Turing Matrix RationalTapeArithmetic IndexedRationalTable GaussianMatrixProgram SiteMatrixIteration

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

private def positionOddLeft : HNNBondPosition → Bool
  | .interiorDivider | .blockDivider => false
  | _ => true

private theorem positionOddLeft_eq (w j : ℕ) :
    positionOddLeft (hnnBondPosition w j) = decide (j%2=0) := by
  unfold hnnBondPosition
  split_ifs <;> simp only [positionOddLeft, decide_true, decide_false, *]

/-- Row fields for a reordered bond and its orientation and boundary flags. -/
private abbrev BondIndex := Indices 64 64 ⊕ Fin 3

private def sourceEntry (oddLeft : Bool) (i j : Fin 64) : Fin 64 × Fin 64 :=
  let a := siteMatrixEntryIndex.symm i
  let b := siteMatrixEntryIndex.symm j
  if oddLeft then (finProdFinEquiv (a.1,b.1),finProdFinEquiv (a.2,b.2))
  else (finProdFinEquiv (b.1,a.1),finProdFinEquiv (b.2,a.2))

private noncomputable def bondOutput (k : BondIndex) : RationalTapeArithmetic localHNNTape :=
  let orient := localHNNGeometryCondition (fun t => positionOddLeft t.position)
  match k with
  | .inl (i,j,b) =>
    let ij := sourceEntry true i j
    let ji := sourceEntry false i j
    orient.selectNegative localHNNBlank (localHNNRationalEntry ij.1 ij.2 (b=1))
      (localHNNRationalEntry ji.1 ji.2 (b=1))
  | .inr c =>
    if c = 0 then orient
    else if c = 1 then localHNNGeometryCondition HNNBondGeometryTag.first
    else localHNNGeometryCondition HNNBondGeometryTag.last

private noncomputable def bondRows (p : RawHNNHardnessInput) : List (IndexedRationalTable BondIndex) :=
  (rawLocalHNNRows p).map (result bondOutput)

private noncomputable def bondRows_polytime :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows tableWord) bondRows :=
  machineComposition_polytime rawLocalHNNRows_polytime
    (machineMapRows_polytime (write localHNNBlank bondOutput) localHNNBlank) none

private theorem bondRows_exact (p : RawHNNHardnessInput) :
    bondRows p = List.ofFn (fun e => result bondOutput (rawLocalHNNAt p e)) := by
  simp only [bondRows, rawLocalHNNRows_exact, List.map_ofFn, Function.comp_def]

private abbrev SharedIndex := (Bool × Bool × Indices 64 64) ⊕ ((Bool × Fin 64) ⊕ Unit)

private def kindPort (single : Bool) : SitePort := if single then .single else .first

private noncomputable def sharedOutput (params : PartIRationalParameters) (k : SharedIndex) :
    RationalTapeArithmetic rawHNNHardnessTape :=
  match k with
  | .inl (odd,single,ij) => fromTable (rawPartISiteInverse_polytime params odd (kindPort single))
      (read ((2 : Fin 3),ij))
  | .inr (.inl (odd,j)) => rawPartIWeight params odd j
  | .inr (.inr _) => rawPartIMediatorDrive params

private noncomputable def sharedTable (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    IndexedRationalTable SharedIndex :=
  result (sharedOutput params) p

private noncomputable def sharedTable_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape tableWord (sharedTable params) :=
  write (.inl ()) (sharedOutput params)

private abbrev LocalFrame := IndexedRationalTable SharedIndex × IndexedRationalTable BondIndex
private abbrev FrameLetter := Option RationalWordLetter ⊕ Option RationalWordLetter

private def frameWord (a : LocalFrame) : List FrameLetter :=
  framedRow (tableWord a.1) (tableWord a.2)

private noncomputable def localFrames (params : PartIRationalParameters) (p : RawHNNHardnessInput) : List LocalFrame :=
  (bondRows p).map (fun b => (sharedTable params p,b))

private noncomputable def localFrames_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows frameWord) (localFrames params) :=
  machineGeneratedFrames_polytime (sharedTable_polytime params) bondRows_polytime (.inl ()) none

private noncomputable def frameShared_polytime :
    TM2ComputableInPolyTime frameWord tableWord Prod.fst := by
  let F := wordFilterMap_polytime (fun a : FrameLetter => a.elim (fun _ => none) some) none
  refine {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := ?_}
  intro a
  simpa only [frameWord, framedRow, List.filterMap_append, List.filterMap_map, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr, List.filterMap_some, List.filterMap_none, List.nil_append] using F.outputsFun (frameWord a)

private noncomputable def frameBond_polytime :
    TM2ComputableInPolyTime frameWord tableWord Prod.snd := by
  let F := wordFilterMap_polytime (fun a : FrameLetter => a.elim some (fun _ => none)) none
  refine {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := ?_}
  intro a
  simpa only [frameWord, framedRow, List.filterMap_append, List.filterMap_map, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr, List.filterMap_some, List.filterMap_none, List.append_nil] using F.outputsFun (frameWord a)

private noncomputable def shared (k : SharedIndex) : RationalTapeArithmetic frameWord :=
  fromTable frameShared_polytime (read k)

private noncomputable def bond (k : BondIndex) : RationalTapeArithmetic frameWord :=
  fromTable frameBond_polytime (read k)

private noncomputable def activeInverse (odd : Bool) : GaussianMatrixProgram frameWord 64 64 :=
  fun i j =>
  let choose (b : Fin 2) := (bond (.inr (if odd then 1 else 2))).selectNegative (.inl none)
    (shared (.inl (odd,true,i,j,b))) (shared (.inl (odd,false,i,j,b)))
  ⟨choose 0, choose 1⟩

private noncomputable def targetMatrix : GaussianMatrixProgram frameWord 64 64 :=
  fun i j => ⟨bond (.inl (i,j,0)),bond (.inl (i,j,1))⟩

private noncomputable def siteMatrix : GaussianMatrixProgram frameWord 64 64 :=
  let left : GaussianMatrixProgram frameWord 64 64 := activeInverse true
  let right : GaussianMatrixProgram frameWord 64 64 := activeInverse false
  (left.mul (.inl none) targetMatrix).mul (.inl none) (fun i j => right j i)

private noncomputable def siteOutput (k : Fin 64 × Fin 64) : RationalTapeArithmetic frameWord :=
  (((siteMatrix k.1 k.2).re).div (.inl none) (shared (.inr (.inl (true,k.1))))).div
    (.inl none) (shared (.inr (.inl (false,k.2))))

/-- Keep the site's orientation and drive for the subsequent mediator stage. -/
abbrev RawPartISiteIndex := (Fin 64 × Fin 64) ⊕ Bool

private noncomputable def siteRowOutput (k : RawPartISiteIndex) : RationalTapeArithmetic frameWord :=
  match k with
  | .inl j => siteOutput j
  | .inr true => bond (.inr 0)
  | .inr false => shared (.inr (.inr ()))

/-- Ordered site rows. Each row has all coefficients, the orientation, and the mediator drive. -/
noncomputable def rawPartISiteTables (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    List (IndexedRationalTable RawPartISiteIndex) :=
  (localFrames params p).map (result siteRowOutput)

/-- Site tables from the original circuit and ancilla count. -/
noncomputable def rawPartISiteTables_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows tableWord) (rawPartISiteTables params) :=
  machineComposition_polytime (localFrames_polytime params)
    (machineMapRows_polytime (write (.inl none) siteRowOutput) (.inl none)) none

private noncomputable def mediatorInputOutput (k : Fin (medD+1)) :
    RationalTapeArithmetic (tableWord (n := Fintype.card RawPartISiteIndex)) :=
  Fin.lastCases (read (.inr false : RawPartISiteIndex)) (fun j =>
    let ij := (finProdFinEquiv : Fin 64 × Fin 64 ≃ Fin medD).symm j
    (read (.inr true : RawPartISiteIndex)).selectNegative none
      (read (.inl ij : RawPartISiteIndex)) (read (.inl ij.swap : RawPartISiteIndex))) k

private noncomputable def mediatorInput : IndexedRationalTable RawPartISiteIndex → CanonicalTable (medD+1) :=
  tableResult mediatorInputOutput

private noncomputable def mediatorRow_polytime (β : ℚ) :
    TM2ComputableInPolyTime tableWord tableWord (mediatorTableProgram β ∘ mediatorInput) :=
  @machineComposition_polytime (IndexedRationalTable RawPartISiteIndex) (CanonicalTable (medD+1))
    (CanonicalTable medD) (Option RationalWordLetter) (Option RationalWordLetter) (Option RationalWordLetter)
    tableWord tableWord tableWord (tableResult mediatorInputOutput) (mediatorTableProgram β)
    (tableWrite none mediatorInputOutput) (mediatorTableProgram_polytime β) none

/-- Ordered mediator rows, computed entirely from the generated site rows. -/
noncomputable def rawPartIMediatorTables (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    List (CanonicalTable medD) :=
  (rawPartISiteTables params p).map (fun a => mediatorTableProgram params.mediatorAxis (mediatorInput a))

/-- The original circuit supplies every mediator coefficient via the site-table tape. -/
noncomputable def rawPartIMediatorTables_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows tableWord) (rawPartIMediatorTables params) :=
  machineComposition_polytime (rawPartISiteTables_polytime params)
    (machineMapRows_polytime (mediatorRow_polytime params.mediatorAxis) none) none

/-- The two delimited table tapes, with a tag identifying each family of rows. -/
noncomputable def rawPartITableTape (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    List (Option (Option RationalWordLetter) ⊕ Option (Option RationalWordLetter)) :=
  ((encodedRows tableWord (rawPartISiteTables params p)).map Sum.inl) ++
    ((encodedRows tableWord (rawPartIMediatorTables params p)).map Sum.inr)

/-- Generate both Part I tables from the original circuit on a single output tape. -/
noncomputable def rawPartITableTape_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (rawPartITableTape params) id := by
  let F := machineEncodedFanout_polytime (rawPartISiteTables_polytime params)
    (rawPartIMediatorTables_polytime params) (.inl ()) none none
  exact {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := F.outputsFun}

private theorem rawLength_ge (p : RawHNNHardnessInput) : 2 ≤ rawHNNPhysicalLength p :=
  (rawHNNPartISetupInput p).lengthValid

private theorem rawLength_even (p : RawHNNHardnessInput) : rawHNNPhysicalLength p % 2 = 0 := by
  unfold rawHNNPhysicalLength
  rw [mul_assoc]
  simp

/-- Identify the original bond index with the finite index used by the HNN matrix tape. -/
def rawPartIBondEquiv (p : RawHNNHardnessInput) :
    Fin (rawHNNPhysicalLength p-1) ≃ Fin ((rawHNNPhysicalLength p-2)+1) :=
  Fin.castOrderIso (by have := rawLength_ge p; omega) |>.toEquiv

/-- The rational grouped Hamiltonian of the original circuit. -/
noncomputable def rawPartIHNNMatrix (p : RawHNNHardnessInput) :
    Fin (rawHNNPhysicalLength p-1) → Matrix (Fin 64) (Fin 64) GaussianRat :=
  fun e => (rawHNNGroupedMatrix p (rawPartIBondEquiv p e)).map BinaryGaussianRat.value

theorem rawPartIHNNMatrix_at (p : RawHNNHardnessInput) (e : Fin (rawHNNPhysicalLength p-1)) :
    rawPartIHNNMatrix p e =
      hnnCompileDyadicBond p.circuit.widthValid p.ancillas (routeCircuitWithWork p.circuit.gates).1 (rawPartIBondEquiv p e) :=
  rawHNNGroupedMatrix_value p (rawPartIBondEquiv p e)

private theorem rawTag_at (p : RawHNNHardnessInput) (e : Fin (rawHNNPhysicalLength p-1)) :
    let t := localHNNTag (rawLocalHNNAt p (rawPartIBondEquiv p e))
    positionOddLeft t.position = pathSiteIsOdd (bondLeft e) ∧
      t.first = decide (e.val=0) ∧ t.last = decide (e.val+1=rawHNNPhysicalLength p-1) := by
  dsimp only
  rw [rawLocalHNNTag_exact]
  refine ⟨?_,rfl,rfl⟩
  change positionOddLeft (hnnBondPosition p.circuit.width e.val) = _
  rw [positionOddLeft_eq]
  rfl

private def sitePortIsSingle : SitePort → Bool
  | .single => true
  | .first | .second => false

private theorem pathSidePort_isSingle {n : ℕ} (i : Fin n) (side : Bool) :
    sitePortIsSingle (pathSidePort i side) = decide (i.val = 0 ∨ i.val+1=n) := by
  unfold pathSidePort
  generalize decide (i.val=0 ∨ i.val+1=n) = b
  cases b <;> cases side <;> rfl

private theorem kindPort_effect (u : SitePort) (A : Matrix (Fin 8) (Fin 8) GaussianRat)
    (t : ℚ) (bits : ℕ) (k : Fin 64) :
    siteRationalScaledEffect (kindPort (sitePortIsSingle u)) A t bits k =
      siteRationalScaledEffect u A t bits k := by
  cases u <;> simp only [siteRationalScaledEffect, siteRationalGram, kindPort, sitePortIsSingle, Bool.false_eq_true,
    ite_true, ite_false]

private theorem sitePort_at (p : RawHNNHardnessInput) (e : Fin (rawHNNPhysicalLength p-1)) (odd : Bool) :
    let t := localHNNTag (rawLocalHNNAt p (rawPartIBondEquiv p e))
    let u := if odd then pathOddPort e else pathEvenPort e
    ∀ A : Matrix (Fin 8) (Fin 8) GaussianRat, ∀ drive bits k,
      siteRationalScaledEffect (kindPort (if odd then t.first else t.last)) A drive bits k =
      siteRationalScaledEffect u A drive bits k := by
  dsimp only
  suffices H : (if odd then (localHNNTag (rawLocalHNNAt p (rawPartIBondEquiv p e))).first
      else (localHNNTag (rawLocalHNNAt p (rawPartIBondEquiv p e))).last) =
        sitePortIsSingle (if odd then pathOddPort e else pathEvenPort e) by
    intro A drive bits k
    rw [H, kindPort_effect]
  rw [(rawTag_at p e).2.1, (rawTag_at p e).2.2]
  have hL := rawLength_ge p
  have hE := rawLength_even p
  have he := e.isLt
  have hParity : pathSiteIsOdd (bondLeft e) = decide (e.val%2=0) := rfl
  by_cases hp : e.val%2=0
  · have hb : pathSiteIsOdd (bondLeft e) = true := by simp [hParity,hp]
    have hLeft : e.val+1 ≠ rawHNNPhysicalLength p := by omega
    have hRight : e.val+1 ≠ 0 := by omega
    have hEnd : (e.val + 1 + 1 = rawHNNPhysicalLength p) ↔ e.val+1 = rawHNNPhysicalLength p-1 := by omega
    cases odd <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, pathOddPort, pathEvenPort, pathBondOdd, pathBondEven, hb,
        pathSidePort_isSingle] <;>
      simp only [bondLeft, bondRight, Fin.val_mk, hRight, hLeft, or_false, false_or, hEnd]
  · have hb : pathSiteIsOdd (bondLeft e) = false := by simp [hParity,hp]
    have hFirst : e.val ≠ 0 := by omega
    have hLast : e.val+1 ≠ rawHNNPhysicalLength p-1 := by omega
    have hLeft : e.val+1 ≠ rawHNNPhysicalLength p := by omega
    have hRight : e.val+1+1 ≠ rawHNNPhysicalLength p := by omega
    have hNonzero : e.val+1 ≠ 0 := by omega
    cases odd <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, pathOddPort, pathEvenPort, pathBondOdd, pathBondEven, hb,
        pathSidePort_isSingle] <;>
      simp only [bondLeft, bondRight, Fin.val_mk, hFirst, hLast, hLeft, hRight, hNonzero,
        or_false, false_or, decide_false]

private noncomputable def localFrameAt (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) : LocalFrame :=
  (sharedTable params p,result bondOutput (rawLocalHNNAt p (rawPartIBondEquiv p e)))

private theorem targetMatrix_at (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) :
    targetMatrix.value (localFrameAt params p e) = siteBondEntryReshape (rationalPathBondTarget (rawPartIHNNMatrix p) e) := by
  ext i j : 1
  apply QuadraticAlgebra.ext <;>
    simp only [targetMatrix, GaussianMatrixProgram.value, GaussianTapeArithmetic.value, Matrix.of_apply, bond, fromTable,
      Function.comp_apply, read_value, localFrameAt, result_entry, bondOutput, selectNegative,
      localHNNGeometryCondition_sign, (rawTag_at p e).1, siteBondEntryReshape, rationalPathBondTarget]
  all_goals
    cases h : pathSiteIsOdd (bondLeft e) <;>
      simp only [h, Bool.false_eq_true, ite_false, ite_true, localHNNRationalEntry_exact, sourceEntry, rawPartIHNNMatrix,
        Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, Equiv.apply_symm_apply, Matrix.map_apply,
        Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap, BinaryGaussianRat.value, show (0 : Fin 2) ≠ 1 by decide, decide_false, decide_true]

private theorem bondEndpoint_at (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) (odd : Bool) :
    ((bond (.inr (if odd then 1 else 2))).value (localFrameAt params p e)).isNegative =
      if odd then (localHNNTag (rawLocalHNNAt p (rawPartIBondEquiv p e))).first
      else (localHNNTag (rawLocalHNNAt p (rawPartIBondEquiv p e))).last := by
  cases odd <;>
    simp only [bond, fromTable, Function.comp_apply, read_value, localFrameAt, result_entry, bondOutput,
      Bool.false_eq_true, ite_true, ite_false, localHNNGeometryCondition_sign, show (1 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]

private theorem sharedInverse_at (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) (odd single : Bool) (i j : Fin 64) (b : Fin 2) :
    (shared (.inl (odd,single,i,j,b))).value (localFrameAt params p e) =
      (rawPartISiteInverse params odd (kindPort single) p).entry ((2 : Fin 3),i,j,b) := by
  simp only [shared, fromTable, Function.comp_apply, read_value, localFrameAt, sharedTable, result_entry, sharedOutput]

private theorem inverse_at (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) (odd : Bool) :
    (activeInverse odd).value (localFrameAt params p e) =
      let u := if odd then pathOddPort e else pathEvenPort e
      finiteLeastSquaresInverse
        (siteMomentBasisMatrix (siteRationalMoments u (siteDriveValue params odd p)
          (partISiteBits params (handoffSitePrecision params p)) (rawPartIContactBits params p)))
        params.siteGram (partISiteSteps params (handoffSitePrecision params p)) := by
  let single := if odd then (localHNNTag (rawLocalHNNAt p (rawPartIBondEquiv p e))).first
    else (localHNNTag (rawLocalHNNAt p (rawPartIBondEquiv p e))).last
  have hs : (if odd then (localHNNTag (rawLocalHNNAt p (rawPartIBondEquiv p e))).first
      else (localHNNTag (rawLocalHNNAt p (rawPartIBondEquiv p e))).last) = single := rfl
  have h : (activeInverse odd).value (localFrameAt params p e) =
      mat (rawPartISiteInverse params odd (kindPort single) p) 2 := by
    ext i j : 1
    apply QuadraticAlgebra.ext <;>
      simp only [activeInverse, GaussianMatrixProgram.value, GaussianTapeArithmetic.value, Matrix.of_apply,
        selectNegative, bondEndpoint_at, hs, sharedInverse_at, mat, inValue]
    all_goals cases hS : single <;> simp only [hS, Bool.false_eq_true, ite_false, ite_true]
  rw [h, rawPartISiteInverse_at]
  have hM : siteRationalMoments (kindPort single) (siteDriveValue params odd p)
      (partISiteBits params (handoffSitePrecision params p)) (rawPartIContactBits params p) =
      siteRationalMoments (if odd then pathOddPort e else pathEvenPort e) (siteDriveValue params odd p)
        (partISiteBits params (handoffSitePrecision params p)) (rawPartIContactBits params p) :=
    funext (sitePort_at p e odd _ _ _)
  rw [hM]

private theorem siteMatrix_at (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) :
    siteMatrix.value (localFrameAt params p e) =
      siteRationalScaledTable (pathOddPort e) (pathEvenPort e) (siteDriveValue params true p) (siteDriveValue params false p)
        params.siteGram (partISiteBits params (handoffSitePrecision params p))
        (rawPartIContactBits params p) (partISiteSteps params (handoffSitePrecision params p))
        (rationalPathBondTarget (rawPartIHNNMatrix p) e) := by
  have hT : GaussianMatrixProgram.value (fun i j => activeInverse false j i : GaussianMatrixProgram frameWord 64 64)
      (localFrameAt params p e) = ((activeInverse false).value (localFrameAt params p e))ᵀ := rfl
  simp only [siteMatrix, GaussianMatrixProgram.mul_at, targetMatrix_at, inverse_at params p e true,
    Bool.false_eq_true, ite_true, hT, inverse_at params p e false, ite_false, siteRationalScaledTable]

private theorem sharedWeight_at (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) (odd : Bool) (k : Fin 64) :
    ((shared (.inr (.inl (odd,k)))).value (localFrameAt params p e)).value =
      auxSiteOccupationWeightRat (siteDriveValue params odd p) k := by
  simp only [shared, fromTable, Function.comp_apply, read_value, localFrameAt, sharedTable, result_entry, sharedOutput,
    rawPartIWeight_value, siteDriveValue]

private theorem siteOutput_at (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) (k : Fin 64 × Fin 64) :
    ((siteOutput k).value (localFrameAt params p e)).value =
      rationalPathSiteTables (rawPartIHNNMatrix p) (rawPartISetup params p).oddDrive.value (rawPartISetup params p).evenDrive.value
        params.siteGram params.siteStride params.siteExtra params.contactExtra (handoffSitePrecision params p) e k := by
  have h : ((siteMatrix k.1 k.2).re.value (localFrameAt params p e)).value =
      (siteMatrix.value (localFrameAt params p e) k.1 k.2).re := rfl
  rw [siteOutput, div_rat, div_rat, h, siteMatrix_at, sharedWeight_at, sharedWeight_at]
  simp only [rationalPathSiteTables, siteScheduledLookup, siteRationalBondTable, rawPartIContactBits, partISiteBits,
    partISiteSteps, siteDriveValue, ite_true, Bool.false_eq_true, ite_false, div_eq_mul_inv]

private noncomputable def siteRowAt (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) : IndexedRationalTable RawPartISiteIndex :=
  result siteRowOutput (localFrameAt params p e)

private theorem siteRowAt_at (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) (k : Fin 64 × Fin 64) :
    ((siteRowAt params p e).entry (.inl k)).value =
      rationalPathSiteTables (rawPartIHNNMatrix p) (rawPartISetup params p).oddDrive.value (rawPartISetup params p).evenDrive.value
        params.siteGram params.siteStride params.siteExtra params.contactExtra (handoffSitePrecision params p) e k := by
  simp only [siteRowAt, result_entry, siteRowOutput, siteOutput_at]

private theorem siteRowAt_odd (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) :
    ((siteRowAt params p e).entry (.inr true)).isNegative = pathSiteIsOdd (bondLeft e) := by
  simp only [siteRowAt, result_entry, siteRowOutput, bond, fromTable, Function.comp_apply, read_value,
    localFrameAt, bondOutput, ite_true, localHNNGeometryCondition_sign, (rawTag_at p e).1]

private theorem siteRowAt_drive (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) :
    (siteRowAt params p e).entry (.inr false) = (rawPartISetup params p).mediatorDrive := by
  simp only [siteRowAt, result_entry, siteRowOutput, shared, fromTable, Function.comp_apply, read_value, localFrameAt,
    sharedTable, sharedOutput, rawPartIMediatorDrive_exact]

private theorem rawSiteRows_eq (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    rawPartISiteTables params p = List.ofFn (siteRowAt params p) := by
  apply List.ext_getElem
  · simp only [rawPartISiteTables, localFrames, bondRows_exact, List.map_ofFn, List.length_ofFn]
    have := rawLength_ge p
    omega
  · intro j hj hk
    simp only [rawPartISiteTables, localFrames, bondRows_exact, List.map_ofFn, List.getElem_ofFn, Function.comp_def,
      siteRowAt, localFrameAt]
    rfl

/-- Every generated site row has the corresponding exact Part I site coefficients. -/
theorem rawPartISiteTables_exact (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    (rawPartISiteTables params p).map (fun a k => (a.entry (.inl k)).value) =
      List.ofFn (rationalPathSiteTables (rawPartIHNNMatrix p) (rawPartISetup params p).oddDrive.value
        (rawPartISetup params p).evenDrive.value params.siteGram params.siteStride params.siteExtra params.contactExtra
        (handoffSitePrecision params p)) := by
  rw [rawSiteRows_eq, List.map_ofFn]
  congr 1
  funext e k
  exact siteRowAt_at params p e k

private theorem mediatorInput_at (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) (k : Fin medD) :
    ((mediatorInput (siteRowAt params p e)).val k.castSucc).value =
      rationalPathMediatorTarget
        (rationalPathSiteTables (rawPartIHNNMatrix p) (rawPartISetup params p).oddDrive.value (rawPartISetup params p).evenDrive.value
          params.siteGram params.siteStride params.siteExtra params.contactExtra (handoffSitePrecision params p)) e k := by
  simp only [mediatorInput, tableResult, mediatorInputOutput, Fin.lastCases_castSucc, selectNegative, read_value,
    siteRowAt_odd, rationalPathMediatorTarget]
  split <;> exact siteRowAt_at _ _ _ _

private theorem mediatorInput_drive (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (e : Fin (rawHNNPhysicalLength p-1)) :
    (mediatorInput (siteRowAt params p e)).val (Fin.last medD) = (rawPartISetup params p).mediatorDrive := by
  simp only [mediatorInput, tableResult, mediatorInputOutput, Fin.lastCases_last, read_value, siteRowAt_drive]

/-- Every mediator coefficient is the paper's rational solution for its generated site row. -/
theorem rawPartIMediatorTables_exact (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    (rawPartIMediatorTables params p).map (fun a k => (a.val k).value) =
      List.ofFn (rationalPathMediatorSolution params.mediatorAxis (rawPartISetup params p).mediatorDrive.value
        (rationalPathSiteTables (rawPartIHNNMatrix p) (rawPartISetup params p).oddDrive.value (rawPartISetup params p).evenDrive.value
          params.siteGram params.siteStride params.siteExtra params.contactExtra (handoffSitePrecision params p))) := by
  rw [rawPartIMediatorTables, rawSiteRows_eq, List.map_ofFn, List.map_ofFn]
  congr 1
  funext e k
  simp only [Function.comp_def, mediatorTableProgram_value, mediatorInput_drive, rationalPathMediatorSolution]
  exact congrArg (fun t => mediatorTableRat params.mediatorAxis (rawPartISetup params p).mediatorDrive.value t k)
    (funext (mediatorInput_at params p e))

end QMA1D
