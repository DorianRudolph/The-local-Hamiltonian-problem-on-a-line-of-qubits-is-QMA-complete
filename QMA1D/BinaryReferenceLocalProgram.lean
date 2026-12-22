import QMA1D.BinaryReferenceTrace
import QMA1D.RationalFieldProgram

/-! Charged local inputs for the reference chain's site and edge field program. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryReferenceSiteScalarExpression (K : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (t : BinaryRational) : BinaryRationalExpression :=
  (word t).sub (((inputConstant responseTargetRat).mul (binaryCoreTraceExpression K)).div (inputConstant 2))

theorem binaryReferenceSiteScalarExpression_spec (K : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (t : BinaryRational)
    (w : ℕ) (hw : 91≤w) (hK : ∀ i j, (K i j).fits w) (ht : t.Canonical ∧ RatFitsBits w t.value) :
    let R := (binaryReferenceSiteScalarExpression K t).run
    R.1.Canonical ∧ R.1.value=t.value-responseTargetRat*(K.map BinaryGaussianRat.value).trace.re/2 ∧
      RatFitsBits (11*(w+1)) R.1.value ∧ R.2≤11*stepBudget (11*(w+1)) := by
  intro R
  let e := binaryReferenceSiteScalarExpression K t
  have hτ : RatFitsBits w responseTargetRat := ratFitsBits_mono hw (by unfold responseTargetRat; rw [one_div]; exact ratFitsBits_inv_total (ratFitsBits_two_pow 90))
  have h₂ : RatFitsBits w (2:ℚ) := ratFitsBits_mono (by omega) (by norm_num [RatFitsBits] : RatFitsBits 2 (2:ℚ))
  have hL : e.literalsBounded w := ⟨ht,⟨inputConstant_bound _ _ hτ,(hK 0 0).1,(hK 1 1).1⟩,inputConstant_bound _ _ h₂⟩
  have hS : e.size≤11 := le_rfl
  obtain ⟨hc,he,hB,hC⟩ := e.run_spec w 11 hL hS
  exact ⟨hc,he.trans (by simp [e,binaryReferenceSiteScalarExpression]),hB,hC⟩

def binaryReferenceSiteProgram (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat) (K : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) :
    ((PauliAxis → BinaryRational) × BinaryRational) × ℕ :=
  let T := eagerFiniteVector fun i : Fin 3 => binaryCoreSiteTarget K (responseAxisEquiv.symm i)
  let F := binaryCoreCounterfield W (fun a => (T (responseAxisEquiv a)).1)
  let R := (binaryReferenceSiteScalarExpression K F.1.2).run
  ((F.1.1,R.1),(∑ i, (T i).2)+F.2+R.2+4)

def binaryReferenceSiteProgramWidth (a c d e w : ℕ) : ℕ :=
  let V := w+binaryCoreSiteTargetWidth a w
  w+28*(binaryCoreCounterfieldTraceWidth c d e V+1)+91

def binaryReferenceSiteProgramBudget (a c d e w : ℕ) : ℕ :=
  let V := w+binaryCoreSiteTargetWidth a w
  let U := binaryReferenceSiteProgramWidth a c d e w
  3*(44*stepBudget (44*(w+a+1))+rationalInstructionBudget 0 (binaryCoreSiteTargetWidth a w)+1)+
    binaryCoreCounterfieldBudget c d e V+11*stepBudget (11*(U+1))+4

attribute [local irreducible] binaryCoreSiteTarget binaryCoreCounterfield binaryReferenceSiteScalarExpression

theorem binaryReferenceSiteProgram_spec : ∃ a c d e : ℕ, ∀ (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat)
    (K : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (w : ℕ),
    (∀ i j, (W i j).fits w) → (∀ i j, (K i j).fits w) →
    let R := binaryReferenceSiteProgram W K
    let f := referenceRationalFieldSolve (W.map BinaryGaussianRat.value) (fun a => responseTargetRat*referenceRationalPauli a (K.map BinaryGaussianRat.value))
    (∀ j, (R.1.1 j).Canonical ∧ (R.1.1 j).value=f j ∧
      RatFitsBits (binaryCoreCounterfieldWidth c d (w+binaryCoreSiteTargetWidth a w)) (R.1.1 j).value) ∧
      (R.1.2.Canonical ∧ R.1.2.value=referenceRationalFieldTrace (W.map BinaryGaussianRat.value) f-
        responseTargetRat*(K.map BinaryGaussianRat.value).trace.re/2 ∧
        RatFitsBits (11*(binaryReferenceSiteProgramWidth a c d e w+1)) R.1.2.value) ∧ R.2≤binaryReferenceSiteProgramBudget a c d e w := by
  obtain ⟨a,hT⟩ := binaryCoreSiteTarget_spec
  obtain ⟨c,d,e,hF⟩ := binaryCoreCounterfield_spec
  refine ⟨a,c,d,e,?_⟩
  intro W K w hW hK R f
  let T := eagerFiniteVector fun i : Fin 3 => binaryCoreSiteTarget K (responseAxisEquiv.symm i)
  let u := fun a => (T (responseAxisEquiv a)).1
  let F := binaryCoreCounterfield W u
  let Q := (binaryReferenceSiteScalarExpression K F.1.2).run
  let V := w+binaryCoreSiteTargetWidth a w
  let U := binaryReferenceSiteProgramWidth a c d e w
  have hT' (i : Fin 3) := hT K (responseAxisEquiv.symm i) w hK
  have hUv (i : PauliAxis) : (u i).Canonical ∧ RatFitsBits V (u i).value := by
    simp only [u,T,eagerFiniteVector_eq,Equiv.symm_apply_apply]
    obtain ⟨hc,_,hB,_⟩ := hT K i w hK
    exact ⟨hc,ratFitsBits_mono (Nat.le_add_left ..) hB⟩
  have hUe : (fun a => (u a).value)=(fun a => responseTargetRat*referenceRationalPauli a (K.map BinaryGaussianRat.value)) := by
    funext a
    simpa only [u,T,eagerFiniteVector_eq,Equiv.symm_apply_apply] using (hT K a w hK).2.1
  obtain ⟨hFe,hFt,hFC⟩ := hF W u V (fun i j => BinaryGaussianRat.fits_mono (hW i j) (Nat.le_add_right ..)) hUv
  have hUw : w≤U := by dsimp only [U,binaryReferenceSiteProgramWidth]; omega
  have hUF : 28*(binaryCoreCounterfieldTraceWidth c d e V+1)≤U := by dsimp only [U,V,binaryReferenceSiteProgramWidth]; omega
  obtain ⟨hQc,hQe,hQw,hQC⟩ := binaryReferenceSiteScalarExpression_spec K F.1.2 U (by dsimp only [U,binaryReferenceSiteProgramWidth]; omega)
    (fun i j => BinaryGaussianRat.fits_mono (hK i j) hUw) ⟨hFt.1,ratFitsBits_mono hUF hFt.2.2⟩
  refine ⟨fun i => ⟨(hFe i).1,?_,(hFe i).2.2⟩,⟨hQc,?_,hQw⟩,?_⟩
  · have he := (hFe i).2.1
    rw [hUe] at he
    exact he
  · change Q.1.value=_
    rw [show Q.1.value=_ from hQe,show F.1.2.value=_ from hFt.2.1,hUe]
  · have hTC : (∑ i : Fin 3, (T i).2)≤3*(44*stepBudget (44*(w+a+1))+rationalInstructionBudget 0 (binaryCoreSiteTargetWidth a w)+1) := by
      calc
        _ ≤ ∑ _ : Fin 3, (44*stepBudget (44*(w+a+1))+rationalInstructionBudget 0 (binaryCoreSiteTargetWidth a w)+1) :=
          Finset.sum_le_sum (fun i _ => by simpa only [T,eagerFiniteVector_eq] using (hT' i).2.2.2)
        _ = _ := by simp
    change F.2≤_ at hFC
    change Q.2≤_ at hQC
    change (∑ i : Fin 3, (T i).2)+F.2+Q.2+4≤_
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hTC hFC) hQC) _

def binaryReferenceEdgeCounterfield (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat)
    (A : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (right : Bool) : ((PauliAxis → BinaryRational) × BinaryRational) × ℕ :=
  let T := eagerFiniteVector fun i : Fin 3 => (binaryCoreByproductTargetExpression A right (responseAxisEquiv.symm i)).run
  let F := binaryCoreCounterfield W (fun a => (T (responseAxisEquiv a)).1)
  (F.1,(∑ i, (T i).2)+F.2+4)

def binaryReferenceEdgeCounterfieldBudget (a c d e w : ℕ) : ℕ :=
  let V := w+148*(w+a+1)
  3*(148*stepBudget (148*(w+a+1))+1)+binaryCoreCounterfieldBudget c d e V+4

theorem binaryReferenceEdgeCounterfield_spec : ∃ a c d e : ℕ,
    ∀ (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat) (A : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (right : Bool) (w : ℕ),
    (∀ i j, (W i j).fits w) → (∀ i j, (A i j).fits w) →
    let R := binaryReferenceEdgeCounterfield W A right
    let f := referenceRationalFieldSolve (W.map BinaryGaussianRat.value) (fun a =>
      -responseRationalPauliCoordinate (A.map BinaryGaussianRat.value) (if right then (0,referencePauliChartIndex a) else (referencePauliChartIndex a,0)))
    let V := w+148*(w+a+1)
    (∀ j, (R.1.1 j).Canonical ∧ (R.1.1 j).value=f j ∧ RatFitsBits (binaryCoreCounterfieldWidth c d V) (R.1.1 j).value) ∧
      (R.1.2.Canonical ∧ R.1.2.value=referenceRationalFieldTrace (W.map BinaryGaussianRat.value) f ∧
        RatFitsBits (28*(binaryCoreCounterfieldTraceWidth c d e V+1)) R.1.2.value) ∧
      R.2≤binaryReferenceEdgeCounterfieldBudget a c d e w := by
  obtain ⟨a,hT⟩ := binaryCoreByproductTargetExpression_spec
  obtain ⟨c,d,e,hF⟩ := binaryCoreCounterfield_spec
  refine ⟨a,c,d,e,?_⟩
  intro W A right w hW hA R f V
  let T := eagerFiniteVector fun i : Fin 3 => (binaryCoreByproductTargetExpression A right (responseAxisEquiv.symm i)).run
  let u := fun a => (T (responseAxisEquiv a)).1
  let F := binaryCoreCounterfield W u
  have hT' (i : Fin 3) := hT A right (responseAxisEquiv.symm i) w hA
  have hUv (i : PauliAxis) : (u i).Canonical ∧ RatFitsBits V (u i).value := by
    simp only [u,T,eagerFiniteVector_eq,Equiv.symm_apply_apply]
    obtain ⟨hc,_,hB,_⟩ := hT A right i w hA
    exact ⟨hc,ratFitsBits_mono (Nat.le_add_left ..) hB⟩
  have hUe : (fun a => (u a).value)=(fun a => -responseRationalPauliCoordinate (A.map BinaryGaussianRat.value)
      (if right then (0,referencePauliChartIndex a) else (referencePauliChartIndex a,0))) := by
    funext a
    simpa only [u,T,eagerFiniteVector_eq,Equiv.symm_apply_apply] using (hT A right a w hA).2.1
  obtain ⟨hFe,hFt,hFC⟩ := hF W u V (fun i j => BinaryGaussianRat.fits_mono (hW i j) (Nat.le_add_right ..)) hUv
  refine ⟨fun i => ⟨(hFe i).1,?_,(hFe i).2.2⟩,⟨hFt.1,?_,hFt.2.2⟩,?_⟩
  · have he := (hFe i).2.1
    rw [hUe] at he
    exact he
  · change F.1.2.value=_
    rw [show F.1.2.value=_ from hFt.2.1,hUe]
  · have hTC : (∑ i : Fin 3, (T i).2)≤3*(148*stepBudget (148*(w+a+1))+1) := by
      calc
        _ ≤ ∑ _ : Fin 3, (148*stepBudget (148*(w+a+1))+1) := Finset.sum_le_sum (fun i _ => by
          simpa only [T,eagerFiniteVector_eq] using (hT' i).2.2.2)
        _ = _ := by simp
    change F.2≤_ at hFC
    change (∑ i : Fin 3, (T i).2)+F.2+4≤_
    exact Nat.add_le_add_right (Nat.add_le_add hTC hFC) _

def binaryReferenceEdgeScalarExpression (l r s : BinaryRational) : BinaryRationalExpression :=
  ((word l).add (word r)).add (word s)

def binaryReferenceEdgeFinish (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat) (A : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) :
    (((PauliAxis → BinaryRational) × (PauliAxis → BinaryRational)) × BinaryRational) × ℕ :=
  let L := binaryReferenceEdgeCounterfield W A false
  let R := binaryReferenceEdgeCounterfield W A true
  let S := (binaryResponsePauliCoordinateExpression A (0,0)).run
  let T := (binaryReferenceEdgeScalarExpression L.1.2 R.1.2 S.1).run
  ((⟨L.1.1,R.1.1⟩,T.1),L.2+R.2+S.2+T.2+5)

def binaryReferenceEdgeFinishWidth (a c d e z w : ℕ) : ℕ :=
  let V := w+148*(w+a+1)
  28*(binaryCoreCounterfieldTraceWidth c d e V+1)+148*(w+z+1)

def binaryReferenceEdgeFinishBudget (a c d e z w : ℕ) : ℕ :=
  2*binaryReferenceEdgeCounterfieldBudget a c d e w+148*stepBudget (148*(w+z+1))+
    5*stepBudget (5*(binaryReferenceEdgeFinishWidth a c d e z w+1))+5

attribute [local irreducible] binaryReferenceEdgeCounterfield binaryResponsePauliCoordinateExpression

theorem binaryReferenceEdgeFinish_spec : ∃ a c d e z : ℕ, ∀ (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat)
    (A : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (w : ℕ), (∀ i j, (W i j).fits w) → (∀ i j, (A i j).fits w) →
    let R := binaryReferenceEdgeFinish W A
    let W₀ := W.map BinaryGaussianRat.value
    let A₀ := A.map BinaryGaussianRat.value
    let fL := referenceRationalFieldSolve W₀ (fun a => -responseRationalPauliCoordinate A₀ (referencePauliChartIndex a,0))
    let fR := referenceRationalFieldSolve W₀ (fun a => -responseRationalPauliCoordinate A₀ (0,referencePauliChartIndex a))
    (∀ i, (R.1.1.1 i).Canonical ∧ (R.1.1.1 i).value=fL i ∧ RatFitsBits (binaryCoreCounterfieldWidth c d (w+148*(w+a+1))) (R.1.1.1 i).value) ∧
    (∀ i, (R.1.1.2 i).Canonical ∧ (R.1.1.2 i).value=fR i ∧ RatFitsBits (binaryCoreCounterfieldWidth c d (w+148*(w+a+1))) (R.1.1.2 i).value) ∧
      (R.1.2.Canonical ∧ R.1.2.value=referenceRationalFieldTrace W₀ fL+referenceRationalFieldTrace W₀ fR+responseRationalPauliCoordinate A₀ (0,0) ∧
        RatFitsBits (5*(binaryReferenceEdgeFinishWidth a c d e z w+1)) R.1.2.value) ∧
      R.2≤binaryReferenceEdgeFinishBudget a c d e z w := by
  obtain ⟨a,c,d,e,hF⟩ := binaryReferenceEdgeCounterfield_spec
  obtain ⟨z,hS⟩ := binaryResponsePauliCoordinateExpression_spec
  refine ⟨a,c,d,e,z,?_⟩
  intro W A w hW hA Out W₀ A₀ fL fR
  let L := binaryReferenceEdgeCounterfield W A false
  let R := binaryReferenceEdgeCounterfield W A true
  let S := (binaryResponsePauliCoordinateExpression A (0,0)).run
  let E := binaryReferenceEdgeScalarExpression L.1.2 R.1.2 S.1
  let V := binaryReferenceEdgeFinishWidth a c d e z w
  obtain ⟨hL,hLt,hLC⟩ := hF W A false w hW hA
  obtain ⟨hR,hRt,hRC⟩ := hF W A true w hW hA
  obtain ⟨hSc,hSe,hSf,hSC⟩ := hS A (0,0) w hA
  have hB : 28*(binaryCoreCounterfieldTraceWidth c d e (w+148*(w+a+1))+1)≤V := Nat.le_add_right ..
  have hEL : E.literalsBounded V := ⟨⟨⟨hLt.1,ratFitsBits_mono hB hLt.2.2⟩,⟨hRt.1,ratFitsBits_mono hB hRt.2.2⟩⟩,
    ⟨hSc,ratFitsBits_mono (Nat.le_add_left ..) hSf⟩⟩
  obtain ⟨hEc,hEe,hEB,hEC⟩ := E.run_spec V 5 hEL le_rfl
  refine ⟨fun i => ⟨(hL i).1,(hL i).2.1,(hL i).2.2⟩,fun i => ⟨(hR i).1,(hR i).2.1,(hR i).2.2⟩,⟨hEc,?_,hEB⟩,?_⟩
  · change E.run.1.value=_
    have hLV : L.1.2.value=referenceRationalFieldTrace W₀ fL := by
      simpa only [L,W₀,fL,A₀,Bool.false_eq_true,ite_false] using hLt.2.1
    have hRV : R.1.2.value=referenceRationalFieldTrace W₀ fR := by
      simpa only [R,W₀,fR,A₀,ite_true] using hRt.2.1
    exact hEe.trans (congrArg₂ (·+·) (congrArg₂ (·+·) hLV hRV) hSe)
  · change L.2≤_ at hLC
    change R.2≤_ at hRC
    change S.2≤_ at hSC
    change E.run.2≤5*stepBudget (5*(V+1)) at hEC
    change L.2+R.2+S.2+E.run.2+5≤_
    change _≤2*binaryReferenceEdgeCounterfieldBudget a c d e w+148*stepBudget (148*(w+z+1))+5*stepBudget (5*(V+1))+5
    omega

def binaryReferenceEdgeProgram (p : ℕ) (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat)
    (G : Matrix (Fin 24) (Fin 24) BinaryGaussianRat) (J : Fin 9 → BinaryRational) :
    (((Fin 6 → BinaryGaussianRat) × ((PauliAxis → BinaryRational) × (PauliAxis → BinaryRational))) × BinaryRational) × ℕ :=
  let T := eagerFiniteVector fun i => (binaryReferenceChartTargetExpression (J i)).run
  let C := binaryResponseCalibration p (fun i => (T i).1)
  let x (i : Fin 6) := ⟨C.1 (Fin.castAdd 6 i),C.1 (Fin.natAdd 6 i)⟩
  let A := binaryResponseSecondOrder G x
  let R := binaryReferenceEdgeFinish W A.1
  ((⟨x,R.1.1⟩,R.1.2),(∑ i, (T i).2)+C.2+A.2+R.2+13)

def binaryReferenceEdgeProgramWidth (c p w : ℕ) : ℕ := w+(c+9*(max (p+3) 20+2))

def binaryReferenceEdgeProgramOperandWidth (c p w : ℕ) : ℕ := w+986*(binaryReferenceEdgeProgramWidth c p w+1)

def binaryReferenceEdgeProgramBudget (a b c d e f j k l h g C a₀ c₀ d₀ e₀ z₀ p w : ℕ) : ℕ :=
  let V := binaryReferenceEdgeProgramWidth C p w
  9*(3*stepBudget (3*(w+1)))+binaryResponseCalibrationBudget a b c d e f j k l h g p (3*(w+1))+
    (16*(1972*stepBudget (986*(V+1))+2)+1)+binaryReferenceEdgeFinishBudget a₀ c₀ d₀ e₀ z₀ (w+986*(V+1))+13

attribute [local irreducible] binaryResponseCalibration binaryResponseSecondOrder binaryReferenceEdgeFinish
  referenceRationalFieldTrace referenceRationalFieldSolve responseComputedSecondOrder

theorem binaryReferenceEdgeProgram_spec : ∃ a b c d e f j k l h g C a₀ c₀ d₀ e₀ z₀ : ℕ,
    ∀ (p w : ℕ) (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat) (G : Matrix (Fin 24) (Fin 24) BinaryGaussianRat) (J : Fin 9 → BinaryRational),
    91≤w → (∀ i j, (W i j).fits w) → W.map BinaryGaussianRat.value=responseRationalCoreBasis p →
    (∀ i j, (G i j).fits w) → G.map BinaryGaussianRat.value=responseSparseRationalGram responseInverseScale p →
    (∀ i, (J i).Canonical ∧ RatFitsBits w (J i).value) →
    let R := binaryReferenceEdgeProgram p W G J
    let T := referenceRationalChartTarget (fun i => (J i).value)
    let x := responseRationalComplexCoordinates (responseRationalCalibration p T)
    let fL := referenceRationalByproductFields p T false
    let fR := referenceRationalByproductFields p T true
    let U := binaryReferenceEdgeProgramOperandWidth C p w
    (∀ i, (R.1.1.1 i).fits (binaryReferenceEdgeProgramWidth C p w) ∧ (R.1.1.1 i).value=x i) ∧
    (∀ a, (R.1.1.2.1 a).Canonical ∧ (R.1.1.2.1 a).value=fL a ∧
      RatFitsBits (binaryCoreCounterfieldWidth c₀ d₀ (U+148*(U+a₀+1))) (R.1.1.2.1 a).value) ∧
    (∀ a, (R.1.1.2.2 a).Canonical ∧ (R.1.1.2.2 a).value=fR a ∧
      RatFitsBits (binaryCoreCounterfieldWidth c₀ d₀ (U+148*(U+a₀+1))) (R.1.1.2.2 a).value) ∧
    (R.1.2.Canonical ∧ R.1.2.value=referenceRationalFieldTrace (responseRationalCoreBasis p) fL+
      referenceRationalFieldTrace (responseRationalCoreBasis p) fR+responseRationalPauliCoordinate (responseComputedSecondOrder p T) (0,0) ∧
      RatFitsBits (5*(binaryReferenceEdgeFinishWidth a₀ c₀ d₀ e₀ z₀ U+1)) R.1.2.value) ∧
    R.2≤binaryReferenceEdgeProgramBudget a b c d e f j k l h g C a₀ c₀ d₀ e₀ z₀ p w := by
  obtain ⟨a,b,c,d,e,f,j,k,l,h,g,hCal⟩ := binaryResponseCalibration_spec
  obtain ⟨C,hWidths⟩ := responseRationalCalibration_bits
  obtain ⟨a₀,c₀,d₀,e₀,z₀,hFinish⟩ := binaryReferenceEdgeFinish_spec
  refine ⟨a,b,c,d,e,f,j,k,l,h,g,C,a₀,c₀,d₀,e₀,z₀,?_⟩
  intro p w W G J hw hW hWe hG hGe hJ Out T₀ x₀ fL fR U
  let T := eagerFiniteVector fun i => (binaryReferenceChartTargetExpression (J i)).run
  let cal := binaryResponseCalibration p (fun i => (T i).1)
  let x (i : Fin 6) : BinaryGaussianRat := ⟨cal.1 (Fin.castAdd 6 i),cal.1 (Fin.natAdd 6 i)⟩
  let A := binaryResponseSecondOrder G x
  let R := binaryReferenceEdgeFinish W A.1
  let V := binaryReferenceEdgeProgramWidth C p w
  have hT (i : Fin 9) := binaryReferenceChartTargetExpression_spec (J i) w hw (hJ i)
  have hTf (i : Fin 9) : (T i).1.Canonical ∧ RatFitsBits (3*(w+1)) (T i).1.value := by
    simpa only [T,eagerFiniteVector_eq] using And.intro (hT i).1 (hT i).2.2.1
  have hTe : (fun i => (T i).1.value)=T₀ := funext (fun i => by simpa only [T,T₀,eagerFiniteVector_eq,referenceRationalChartTarget] using (hT i).2.1)
  obtain ⟨hC,hCC⟩ := hCal p (3*(w+1)) (fun i => (T i).1) hTf
  have hCe (i : Fin 12) : (cal.1 i).value=responseRationalCalibration p T₀ i := by
    have he := (hC i).2
    rwa [hTe] at he
  have hCv (i : Fin 12) : (cal.1 i).Canonical ∧ RatFitsBits V (cal.1 i).value := by
    refine ⟨(hC i).1,?_⟩
    rw [hCe i]
    exact ratFitsBits_mono (Nat.le_add_left ..) (hWidths p T₀ i)
  have hx : (fun i => (x i).value)=x₀ := by
    funext i
    exact QuadraticAlgebra.ext (hCe _) (hCe _)
  have hw' : 0<V := (by omega : 0<w).trans_le (Nat.le_add_right ..)
  obtain ⟨hAe,hAf,hAC⟩ := binaryResponseSecondOrder_spec G x V hw' (fun i j => BinaryGaussianRat.fits_mono (hG i j) (Nat.le_add_right ..))
    (fun i => ⟨hCv _,hCv _⟩)
  have hAV : A.1.map BinaryGaussianRat.value=responseComputedSecondOrder p T₀ := by
    change A.1.map BinaryGaussianRat.value=_ at hAe
    rw [hGe,hx] at hAe
    simpa only [responseComputedSecondOrder,x₀] using hAe
  obtain ⟨hL,hR,hS,hRC⟩ := hFinish W A.1 U (fun i j => BinaryGaussianRat.fits_mono (hW i j) (Nat.le_add_right ..))
    (fun i j => BinaryGaussianRat.fits_mono (hAf i j) (Nat.le_add_left ..))
  have hfL : (fun i => (R.1.1.1 i).value)=fL := by
    funext i
    have he := (hL i).2.1
    rw [hWe,hAV] at he
    simpa only [fL,referenceRationalByproductFields,eagerFiniteMatrix_eq,ite_false,Bool.false_eq_true] using he
  have hfR : (fun i => (R.1.1.2 i).value)=fR := by
    funext i
    have he := (hR i).2.1
    rw [hWe,hAV] at he
    simpa only [fR,referenceRationalByproductFields,eagerFiniteMatrix_eq,ite_true] using he
  refine ⟨fun i => ⟨⟨hCv _,hCv _⟩,congrFun hx i⟩,fun i => ⟨(hL i).1,congrFun hfL i,(hL i).2.2⟩,fun i => ⟨(hR i).1,congrFun hfR i,(hR i).2.2⟩,
    ⟨hS.1,?_,hS.2.2⟩,?_⟩
  · have hL₀ : (fun i => (R.1.1.1 i).value)=
        referenceRationalFieldSolve (W.map BinaryGaussianRat.value) (fun a =>
          -responseRationalPauliCoordinate (A.1.map BinaryGaussianRat.value) (referencePauliChartIndex a,0)) :=
      funext (fun i => (hL i).2.1)
    have hR₀ : (fun i => (R.1.1.2 i).value)=
        referenceRationalFieldSolve (W.map BinaryGaussianRat.value) (fun a =>
          -responseRationalPauliCoordinate (A.1.map BinaryGaussianRat.value) (0,referencePauliChartIndex a)) :=
      funext (fun i => (hR i).2.1)
    have he : R.1.2.value=referenceRationalFieldTrace (W.map BinaryGaussianRat.value) _+
        referenceRationalFieldTrace (W.map BinaryGaussianRat.value) _+
        responseRationalPauliCoordinate (A.1.map BinaryGaussianRat.value) (0,0) := hS.2.1
    rw [← hL₀,← hR₀,hfL,hfR,hWe,hAV] at he
    exact he
  · have hTC : (∑ i : Fin 9, (T i).2)≤9*(3*stepBudget (3*(w+1))) := by
      calc
        _ ≤ ∑ _ : Fin 9, (3*stepBudget (3*(w+1))) := Finset.sum_le_sum (fun i _ => by simpa only [T,eagerFiniteVector_eq] using (hT i).2.2.2)
        _ = _ := by simp
    change cal.2≤_ at hCC
    change A.2≤_ at hAC
    change R.2≤_ at hRC
    change (∑ i : Fin 9, (T i).2)+cal.2+A.2+R.2+13≤_
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hTC hCC) hAC) hRC) _

end QMA1D
