import QMA1D.RawPartISitePrecisionMachine
import QMA1D.SiteMatrixIterationMachine
import QMA1D.SiteRationalBondSolve

/-! Generate each site's inverse occupation basis from the original circuit. -/

namespace QMA1D

open Turing Matrix RationalTapeArithmetic IndexedRationalTable GaussianMatrixProgram SiteMatrixIteration

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

abbrev RawPartISiteLetter := Unit ⊕ (Unit ⊕ Option CircuitPairLetter)

private def rawBlank : RawPartISiteLetter := .inl ()

noncomputable def rawPartISetup (params : PartIRationalParameters) (p : RawHNNHardnessInput) : BinaryPartISetup :=
  let q := rawHNNPartISetupInput p
  (binaryPartISetup params q.length q.gap).1

def partISiteBits (params : PartIRationalParameters) (p : ℕ) : ℕ := p + params.siteExtra

noncomputable def rawPartIContactBits (params : PartIRationalParameters) (p : RawHNNHardnessInput) : ℕ :=
  siteContactPrecision (partISiteBits params (handoffSitePrecision params p)) params.contactExtra

def partISiteSteps (params : PartIRationalParameters) (p : ℕ) : ℕ := params.siteStride*p

private noncomputable def precisionLane_polytime (params : PartIRationalParameters) (i : Fin 3) :
    TM2ComputableInPolyTime (partISitePrecisionWord params) unaryRationalWord
      (fun p => if i=0 then partISiteBits params p else if i=1 then
        siteContactPrecision (partISiteBits params p) params.contactExtra else partISiteSteps params p) := by
  let F := wordFilterMap_polytime (fun x : Fin 3 => if x=i then some () else none) ()
  refine {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := ?_}
  intro p
  have he : (partISitePrecisionWord params p).filterMap (fun x => if x=i then some () else none) =
      unaryRationalWord (if i=0 then partISiteBits params p else if i=1 then
        siteContactPrecision (partISiteBits params p) params.contactExtra else partISiteSteps params p) := by
    fin_cases i <;>
      simp [partISitePrecisionWord, partISiteBits, partISiteSteps, unaryRationalWord,
        List.filterMap_append, List.filterMap_replicate]
  simpa only [he,id] using F.outputsFun (partISitePrecisionWord params p)

noncomputable def rawPartIWeight (params : PartIRationalParameters) (odd : Bool) (k : Fin 64) :
    RationalTapeArithmetic rawHNNHardnessTape :=
  through rawHNNPartISetupInput_polytime (partISetupWeight params odd k) (.inl ())

theorem rawPartIWeight_value (params : PartIRationalParameters) (odd : Bool) (k : Fin 64) (p : RawHNNHardnessInput) :
    ((rawPartIWeight params odd k).value p).value =
      auxSiteOccupationWeightRat (if odd then (rawPartISetup params p).oddDrive.value else (rawPartISetup params p).evenDrive.value) k :=
  partISetupWeight_rat params odd k (rawHNNPartISetupInput p)

noncomputable def rawPartIMediatorDrive (params : PartIRationalParameters) :
    RationalTapeArithmetic rawHNNHardnessTape :=
  through rawHNNPartISetupInput_polytime (partISetupMediatorDrive params) (.inl ())

theorem rawPartIMediatorDrive_exact (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    (rawPartIMediatorDrive params).value p = (rawPartISetup params p).mediatorDrive := by
  rw [rawPartIMediatorDrive, through_value, partISetupMediatorDrive_exact]
  rfl

private noncomputable def rawSiteContact (params : PartIRationalParameters) :
    GaussianMatrixProgram rawHNNHardnessTape 8 8 :=
  let F := machineComposition_polytime (rawPartISitePrecisions_polytime params) (contactPrecision_polytime params) 0
  fun i j => ⟨through F (contactEntryRoutine (i,j,false)) (), through F (contactEntryRoutine (i,j,true)) ()⟩

private theorem rawSiteContact_at (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    (rawSiteContact params).value p = dataRationalContact (rawPartIContactBits params p) := by
  obtain ⟨_,h⟩ := binaryDataContact_spec
  rw [← (h (rawPartIContactBits params p)).1]
  ext i j : 1
  apply QuadraticAlgebra.ext <;>
    simp only [GaussianMatrixProgram.value, GaussianTapeArithmetic.value, Matrix.of_apply, rawSiteContact,
      through_value, Function.comp_def, contactEntryRoutine_exact, Matrix.map_apply, BinaryGaussianRat.value,
      Bool.false_eq_true, ite_false, ite_true, rawPartIContactBits, partISiteBits]

private noncomputable def matrixPower {X A : Type} [Fintype A] {enc : X → List A} {n : ℕ}
    (blank : A) (M : GaussianMatrixProgram enc n n) : ℕ → GaussianMatrixProgram enc n n
  | 0 => GaussianMatrixProgram.constant 1
  | k+1 => M.mul blank (matrixPower blank M k)

private theorem matrixPower_at {X A : Type} [Fintype A] {enc : X → List A} {n : ℕ}
    (blank : A) (M : GaussianMatrixProgram enc n n) (k : ℕ) (x : X) :
    (matrixPower blank M k).value x = (M.value x)^k := by
  induction k with
  | zero => simp only [matrixPower, GaussianMatrixProgram.constant_at, pow_zero]
  | succ k ih => rw [matrixPower, GaussianMatrixProgram.mul_at, ih, pow_succ']

private abbrev OneMomentIndex := (Fin 127 × Indices 8 8) ⊕ Fin 64

private noncomputable def oneMomentOutput (params : PartIRationalParameters) (odd : Bool) (i : OneMomentIndex) :
    RationalTapeArithmetic rawHNNHardnessTape :=
  match i with
  | .inl (k,ij) =>
    let P := matrixPower rawBlank (rawSiteContact params) k.val
    component (P.adjoint.mul rawBlank P) ij
  | .inr k => rawPartIWeight params odd k

private noncomputable def oneMomentTable (params : PartIRationalParameters) (odd : Bool) (p : RawHNNHardnessInput) :
    IndexedRationalTable OneMomentIndex :=
  result (oneMomentOutput params odd) p

private noncomputable def oneMomentTable_polytime (params : PartIRationalParameters) (odd : Bool) :
    TM2ComputableInPolyTime rawHNNHardnessTape tableWord (oneMomentTable params odd) :=
  write rawBlank (oneMomentOutput params odd)

private noncomputable def oneMomentReader (k : Fin 127) :
    GaussianMatrixProgram (tableWord (n := Fintype.card OneMomentIndex)) 8 8 :=
  inTable (fun ij => Sum.inl (k,ij))

private theorem oneMomentReader_at (params : PartIRationalParameters) (odd : Bool) (p : RawHNNHardnessInput) (k : Fin 127) :
    (oneMomentReader k).value (oneMomentTable params odd p) =
      siteRationalOneMoment (dataRationalContact (rawPartIContactBits params p)) k.val := by
  let P := matrixPower rawBlank (rawSiteContact params) k.val
  have h : (oneMomentReader k).value (oneMomentTable params odd p) = (P.adjoint.mul rawBlank P).value p := by
    ext i j : 1
    apply QuadraticAlgebra.ext <;>
      simp only [oneMomentReader, inTable_at, inValue, Matrix.of_apply, oneMomentTable,
        result_entry, oneMomentOutput, P, component_re, component_im]
  rw [h, GaussianMatrixProgram.mul_at, GaussianMatrixProgram.adjoint_at, matrixPower_at, rawSiteContact_at,
    siteRationalOneMoment, eagerMatrixPowerAction_exact, Matrix.mul_one]

private noncomputable def portMoment (port : SitePort) (k : Fin 64) :
    GaussianMatrixProgram (tableWord (n := Fintype.card OneMomentIndex)) 8 8 :=
  match port with
  | .single => oneMomentReader ⟨k.val, by have := k.isLt; omega⟩
  | .first | .second => weightedSum none (fun r : Fin 64 => read (.inr r : OneMomentIndex))
      (fun r => oneMomentReader ⟨k.val + r.val, by have := k.isLt; have := r.isLt; omega⟩)

/-- The port effect before Gram normalization. -/
def sitePortRationalMoment (port : SitePort) (A : Matrix (Fin 8) (Fin 8) GaussianRat)
    (t : ℚ) (k : Fin 64) : Matrix (Fin 8) (Fin 8) GaussianRat :=
  match port with
  | .single => siteRationalOneMoment A k.val
  | .first | .second => siteRationalTwoMoment A t k

noncomputable def siteDriveValue (params : PartIRationalParameters) (odd : Bool) (p : RawHNNHardnessInput) : ℚ :=
  if odd then (rawPartISetup params p).oddDrive.value else (rawPartISetup params p).evenDrive.value

private theorem portMoment_at (params : PartIRationalParameters) (odd : Bool) (p : RawHNNHardnessInput)
    (port : SitePort) (k : Fin 64) :
    (portMoment port k).value (oneMomentTable params odd p) =
      sitePortRationalMoment port (dataRationalContact (rawPartIContactBits params p)) (siteDriveValue params odd p) k := by
  cases port <;>
    simp only [portMoment, sitePortRationalMoment, weightedSum_at, siteRationalTwoMoment]
  all_goals first
    | exact oneMomentReader_at params odd p _
    | apply Finset.sum_congr rfl
      intro r _
      rw [oneMomentReader_at]
      simp only [read_value, oneMomentTable, result_entry, oneMomentOutput, rawPartIWeight_value, siteDriveValue]

private abbrev PortMomentIndex := (Fin 64 × Indices 8 8) ⊕ Fin 64

private noncomputable def portMomentOutput (port : SitePort) (i : PortMomentIndex) :
    RationalTapeArithmetic (tableWord (n := Fintype.card OneMomentIndex)) :=
  match i with
  | .inl (k,ij) => component (portMoment port k) ij
  | .inr k => read (.inr k : OneMomentIndex)

private noncomputable def portMomentTable (params : PartIRationalParameters) (odd : Bool) (port : SitePort)
    (p : RawHNNHardnessInput) : IndexedRationalTable PortMomentIndex :=
  result (portMomentOutput port) (oneMomentTable params odd p)

private noncomputable def portMomentTable_polytime (params : PartIRationalParameters) (odd : Bool) (port : SitePort) :
    TM2ComputableInPolyTime rawHNNHardnessTape tableWord (portMomentTable params odd port) := by
  let F := machineComposition_polytime (oneMomentTable_polytime params odd) (write none (portMomentOutput port)) none
  exact F

private noncomputable def portMomentReader (k : Fin 64) :
    GaussianMatrixProgram (tableWord (n := Fintype.card PortMomentIndex)) 8 8 :=
  inTable (fun ij => Sum.inl (k,ij))

private theorem portMomentReader_at (params : PartIRationalParameters) (odd : Bool) (port : SitePort)
    (p : RawHNNHardnessInput) (k : Fin 64) :
    (portMomentReader k).value (portMomentTable params odd port p) =
      sitePortRationalMoment port (dataRationalContact (rawPartIContactBits params p)) (siteDriveValue params odd p) k := by
  rw [← portMoment_at params odd p port k]
  ext i j : 1
  apply QuadraticAlgebra.ext <;>
    simp only [portMomentReader, inTable_at, inValue, Matrix.of_apply, portMomentTable,
      result_entry, portMomentOutput, component_re, component_im]

private noncomputable def gramSeedProgram (k : Fin 2) :
    GaussianMatrixProgram (tableWord (n := Fintype.card PortMomentIndex)) 8 8 :=
  if k = 0 then weightedSum none (fun r : Fin 64 => read (.inr r : PortMomentIndex)) portMomentReader
  else GaussianMatrixProgram.constant 1

private noncomputable def gramSeed (params : PartIRationalParameters) (odd : Bool) (port : SitePort)
    (p : RawHNNHardnessInput) : State 8 2 :=
  matrixResult gramSeedProgram (portMomentTable params odd port p)

private theorem gramSeed_zero (params : PartIRationalParameters) (odd : Bool) (port : SitePort)
    (p : RawHNNHardnessInput) :
    mat (gramSeed params odd port p) 0 =
      siteRationalGram port (dataRationalContact (rawPartIContactBits params p)) (siteDriveValue params odd p) := by
  rw [gramSeed, matrixResult_at]
  simp only [gramSeedProgram, ite_true, weightedSum_at, portMomentReader_at]
  unfold siteRationalGram
  apply Finset.sum_congr rfl
  intro i _
  simp only [read_value, portMomentTable, result_entry, portMomentOutput, oneMomentTable, oneMomentOutput,
    rawPartIWeight_value, siteDriveValue]
  cases port <;> rfl

private theorem gramSeed_one (params : PartIRationalParameters) (odd : Bool) (port : SitePort)
    (p : RawHNNHardnessInput) :
    mat (gramSeed params odd port p) 1 = 1 := by
  rw [gramSeed, matrixResult_at]
  simp only [gramSeedProgram, show (1 : Fin 2) ≠ 0 by decide, ite_false, GaussianMatrixProgram.constant_at]

private noncomputable def gramSeed_polytime (params : PartIRationalParameters) (odd : Bool) (port : SitePort) :
    TM2ComputableInPolyTime rawHNNHardnessTape tableWord (gramSeed params odd port) := by
  let S := write none (fun i : Matrices 8 2 => component (gramSeedProgram i.1) i.2)
  let F := machineComposition_polytime (portMomentTable_polytime params odd port) S none
  exact F

private noncomputable def rawGramPrecision (params : PartIRationalParameters) (p : RawHNNHardnessInput) : ℕ :=
  partISiteBits params (handoffSitePrecision params p)+1

private noncomputable def rawGramPrecision_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape unaryRationalWord (rawGramPrecision params) := by
  let F := machineComposition_polytime (rawPartISitePrecisions_polytime params) (precisionLane_polytime params 0) 0
  let S := wordAppendOne_polytime ()
  let G : TM2ComputableInPolyTime unaryRationalWord unaryRationalWord Nat.succ := by
    refine {toTM2ComputableAux := S.toTM2ComputableAux,time := S.time,outputsFun := ?_}
    intro n
    simpa only [unaryRationalWord,id,List.replicate_succ',Nat.succ_eq_add_one] using S.outputsFun (unaryRationalWord n)
  let H := machineComposition_polytime F G ()
  refine {toTM2ComputableAux := H.toTM2ComputableAux,time := H.time,outputsFun := ?_}
  intro p
  simpa only [rawGramPrecision, Function.comp_def, ite_true, Nat.succ_eq_add_one] using H.outputsFun p

private noncomputable def rawGramInput (params : PartIRationalParameters) (odd : Bool) (port : SitePort)
    (p : RawHNNHardnessInput) : GramInput 8 :=
  ⟨(rawGramPrecision params p, gramSeed params odd port p), Nat.succ_pos _, gramSeed_one params odd port p⟩

private noncomputable def rawGramInput_polytime (params : PartIRationalParameters) (odd : Bool) (port : SitePort) :
    TM2ComputableInPolyTime rawHNNHardnessTape gramFuelTape (rawGramInput params odd port) := by
  let P := rawGramPrecision_polytime params
  let G := gramSeed_polytime params odd port
  let L : TM2ComputableInPolyTime rawHNNHardnessTape (fun n : ℕ+ => unaryRationalWord n.val)
      (fun p => ⟨rawGramPrecision params p, Nat.succ_pos _⟩) :=
    {toTM2ComputableAux := P.toTM2ComputableAux,time := P.time,outputsFun := P.outputsFun}
  let C := machineComposition_polytime L unaryLog2Succ_polytime ()
  let H := machineEncodedFanout_polytime P G rawBlank () none
  let W : TM2ComputableInPolyTime rawHNNHardnessTape (gramWord (n := 8))
      (fun p => (rawGramPrecision params p, gramSeed params odd port p)) :=
    {toTM2ComputableAux := H.toTM2ComputableAux,time := H.time,outputsFun := H.outputsFun}
  let F := machineUnaryPrefix_polytime C W rawBlank (.inl ())
  exact {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := F.outputsFun}

private noncomputable def gramRoot_polytime (params : PartIRationalParameters) (odd : Bool) (port : SitePort) :
    TM2ComputableInPolyTime rawHNNHardnessTape tableWord
      (fun p => (gramIterateResult (rawGramInput params odd port p)).2) := by
  let F := machineComposition_polytime (rawGramInput_polytime params odd port) gramIterate_polytime none
  let G := machineComposition_polytime F gramKeepTable_polytime (.inl ())
  exact G

private noncomputable def pullbackBasis (params : PartIRationalParameters) (odd : Bool) (port : SitePort) :
    GaussianMatrixProgram rawHNNHardnessTape 64 64 :=
  let G := gramRoot_polytime params odd port
  let M := portMomentTable_polytime params odd port
  let X : GaussianMatrixProgram rawHNNHardnessTape 8 8 := fun i j =>
    ⟨fromTable G (read ((1 : Fin 2),i,j,(0 : Fin 2))),
     fromTable G (read ((1 : Fin 2),i,j,(1 : Fin 2)))⟩
  let P (k : Fin 64) : GaussianMatrixProgram rawHNNHardnessTape 8 8 := fun i j =>
    ⟨fromTable M (read (.inl (k,i,j,0) : PortMomentIndex)),
     fromTable M (read (.inl (k,i,j,1) : PortMomentIndex))⟩
  fun r k =>
    let i := siteMatrixEntryIndex.symm r
    ((X.adjoint.mul rawBlank (P k)).mul rawBlank X) i.1 i.2

private theorem pullbackBasis_at (params : PartIRationalParameters) (odd : Bool) (port : SitePort)
    (p : RawHNNHardnessInput) :
    (pullbackBasis params odd port).value p =
      siteMomentBasisMatrix (siteRationalMoments port (siteDriveValue params odd p)
        (partISiteBits params (handoffSitePrecision params p)) (rawPartIContactBits params p)) := by
  let R := (gramIterateResult (rawGramInput params odd port p)).2
  let M := portMomentTable params odd port p
  let X : GaussianMatrixProgram rawHNNHardnessTape 8 8 := fun i j =>
    ⟨fromTable (gramRoot_polytime params odd port) (read ((1 : Fin 2),i,j,(0 : Fin 2))),
     fromTable (gramRoot_polytime params odd port) (read ((1 : Fin 2),i,j,(1 : Fin 2)))⟩
  let P (k : Fin 64) : GaussianMatrixProgram rawHNNHardnessTape 8 8 := fun i j =>
    ⟨fromTable (portMomentTable_polytime params odd port) (read (.inl (k,i,j,0) : PortMomentIndex)),
     fromTable (portMomentTable_polytime params odd port) (read (.inl (k,i,j,1) : PortMomentIndex))⟩
  have hX : X.value p = mat R 1 := rfl
  have hP (k : Fin 64) : (P k).value p = (portMomentReader k).value M := rfl
  ext r k : 1
  let i := siteMatrixEntryIndex.symm r
  change (((X.adjoint.mul rawBlank (P k)).mul rawBlank X).value p) i.1 i.2 = _
  rw [GaussianMatrixProgram.mul_at, GaussianMatrixProgram.mul_at, GaussianMatrixProgram.adjoint_at,
    hX, hP, portMomentReader_at, show mat R 1 = _ from gramIterateResult_at (rawGramInput params odd port p)]
  simp only [rawGramInput, rawGramPrecision, gramSeed_zero, siteMomentBasisMatrix, Matrix.of_apply,
    siteRationalMoments, siteRationalScaledEffect, eagerFiniteMatrix_eq]
  cases port <;> rfl

private noncomputable def basisTable_polytime (params : PartIRationalParameters) (odd : Bool) (port : SitePort) :
    TM2ComputableInPolyTime rawHNNHardnessTape tableWord
      (result (component (pullbackBasis params odd port))) :=
  write rawBlank (component (pullbackBasis params odd port))

private noncomputable def lsSeedProgram (params : PartIRationalParameters) (s : Fin 3) :
    GaussianMatrixProgram (tableWord (n := Fintype.card (Indices 64 64))) 64 64 :=
  let A := inTable (id : Indices 64 64 → Indices 64 64)
  let B := A.adjoint.scale none (RationalTapeArithmetic.constant params.siteGram)
  if s = 0 then (GaussianMatrixProgram.constant 1).sub none (B.mul none A)
  else if s = 1 then B else GaussianMatrixProgram.constant 0

private noncomputable def lsSeed (params : PartIRationalParameters) (odd : Bool) (port : SitePort)
    (p : RawHNNHardnessInput) : State 64 3 :=
  matrixResult (lsSeedProgram params) (result (component (pullbackBasis params odd port)) p)

private theorem lsSeed_at (params : PartIRationalParameters) (odd : Bool) (port : SitePort)
    (p : RawHNNHardnessInput) (s : Fin 3) :
    let A := (pullbackBasis params odd port).value p
    let B := gaussianRatScale params.siteGram 1 • Aᴴ
    mat (lsSeed params odd port p) s = if s=0 then 1-B*A else if s=1 then B else 0 := by
  dsimp only
  rw [lsSeed, matrixResult_at]
  have h : inValue (id : Indices 64 64 → Indices 64 64)
      (result (component (pullbackBasis params odd port)) p) = (pullbackBasis params odd port).value p := by
    ext i j : 1
    apply QuadraticAlgebra.ext <;> simp only [inValue, Matrix.of_apply, result_entry, id, component_re, component_im]
  simp only [lsSeedProgram]
  split <;> rename_i hs
  · simp only [GaussianMatrixProgram.sub_at, GaussianMatrixProgram.constant_at, GaussianMatrixProgram.mul_at,
      GaussianMatrixProgram.scale_at, GaussianMatrixProgram.adjoint_at, constant_rat, inTable_at, h, hs, ite_true]
  · split <;> rename_i hs'
    · simp only [GaussianMatrixProgram.scale_at, GaussianMatrixProgram.adjoint_at,
        constant_rat, inTable_at, h, hs, hs', ite_false, ite_true]
    · simp only [GaussianMatrixProgram.constant_at, hs, hs', ite_false]

private noncomputable def lsSeed_polytime (params : PartIRationalParameters) (odd : Bool) (port : SitePort) :
    TM2ComputableInPolyTime rawHNNHardnessTape tableWord (lsSeed params odd port) := by
  let F := machineComposition_polytime (basisTable_polytime params odd port)
    (write none (fun i : Matrices 64 3 => component (lsSeedProgram params i.1) i.2)) none
  exact F

private abbrev SiteLSInput := {a : ℕ × State 64 3 // mat a.2 2 = 0}

private noncomputable def rawLSInput (params : PartIRationalParameters) (odd : Bool) (port : SitePort)
    (p : RawHNNHardnessInput) : SiteLSInput :=
  ⟨(partISiteSteps params (handoffSitePrecision params p), lsSeed params odd port p), by
    simpa only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false]
      using lsSeed_at params odd port p 2⟩

private noncomputable def rawSiteSteps_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape unaryRationalWord
      (fun p => partISiteSteps params (handoffSitePrecision params p)) := by
  let F := machineComposition_polytime (rawPartISitePrecisions_polytime params) (precisionLane_polytime params 2) 0
  refine {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := ?_}
  intro p
  simpa only [Function.comp_def, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ite_false]
    using F.outputsFun p

private noncomputable def rawLSInput_polytime (params : PartIRationalParameters) (odd : Bool) (port : SitePort) :
    TM2ComputableInPolyTime rawHNNHardnessTape (fun a : SiteLSInput => lsTape (n := 64) a.val) (rawLSInput params odd port) := by
  let F := machineUnaryPrefix_polytime (rawSiteSteps_polytime params) (lsSeed_polytime params odd port) rawBlank none
  exact {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := F.outputsFun}

/-- The inverse occupation basis is generated from the original circuit and its unary controls. -/
noncomputable def rawPartISiteInverse (params : PartIRationalParameters) (odd : Bool) (port : SitePort)
    (p : RawHNNHardnessInput) : State 64 3 :=
  lsIterateResult (n := 64) (rawLSInput params odd port p)

/-- The original circuit supplies every entry of the inverse-basis tape. -/
noncomputable def rawPartISiteInverse_polytime (params : PartIRationalParameters) (odd : Bool) (port : SitePort) :
    TM2ComputableInPolyTime rawHNNHardnessTape tableWord (rawPartISiteInverse params odd port) := by
  let F := machineComposition_polytime (rawLSInput_polytime params odd port) (lsIterate_polytime (n := 64)) none
  exact F

theorem rawPartISiteInverse_at (params : PartIRationalParameters) (odd : Bool) (port : SitePort) (p : RawHNNHardnessInput) :
    mat (rawPartISiteInverse params odd port p) 2 =
      finiteLeastSquaresInverse
        (siteMomentBasisMatrix (siteRationalMoments port (siteDriveValue params odd p)
          (partISiteBits params (handoffSitePrecision params p)) (rawPartIContactBits params p)))
        params.siteGram (partISiteSteps params (handoffSitePrecision params p)) := by
  rw [rawPartISiteInverse, lsIterateResult_at]
  change finiteLeastSquaresIterate (mat (lsSeed params odd port p) 0) (mat (lsSeed params odd port p) 1) _ = _
  rw [lsSeed_at, lsSeed_at]
  simp only [ite_true, show (1 : Fin 3) ≠ 0 by decide, ite_false, pullbackBasis_at, finiteLeastSquaresInverse]
  rfl

end QMA1D
