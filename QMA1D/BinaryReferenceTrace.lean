import QMA1D.BinaryCoreFieldSolve
import QMA1D.BinaryResponseSecondOrder
import QMA1D.ReferenceRationalByproductFields

/-! Charged scalar traces and counterfield targets for the physical reference chain. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000

def binaryCoreTraceExpression (A : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) : BinaryRationalExpression :=
  (word (A 0 0).re).add (word (A 1 1).re)

@[simp] theorem binaryCoreTraceExpression_value (A : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) :
    (binaryCoreTraceExpression A).value=(A.map BinaryGaussianRat.value).trace.re := by
  simp [binaryCoreTraceExpression,Matrix.trace,Matrix.diag,Fin.sum_univ_two,BinaryGaussianRat.value]

def binaryCoreFieldTraceExpression (P : PauliAxis → Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (f : PauliAxis → BinaryRational) :
    BinaryRationalExpression :=
  sumFin fun i : Fin 3 =>
    let a := responseAxisEquiv.symm i
    ((word (f a)).mul (binaryCoreTraceExpression (P a))).div (inputConstant 2)

theorem binaryCoreFieldTraceExpression_spec (P : PauliAxis → Matrix (Fin 2) (Fin 2) BinaryGaussianRat)
    (f : PauliAxis → BinaryRational) (w : ℕ) (hw : 2≤w)
    (hP : ∀ a i j, (P a i j).fits w) (hf : ∀ a, (f a).Canonical ∧ RatFitsBits w (f a).value) :
    let R := (binaryCoreFieldTraceExpression P f).run
    R.1.Canonical ∧ R.1.value=∑ a, (f a).value*((P a).map BinaryGaussianRat.value).trace.re/2 ∧
      RatFitsBits (28*(w+1)) R.1.value ∧ R.2≤28*stepBudget (28*(w+1)) := by
  intro R
  let e (a : PauliAxis) := ((word (f a)).mul (binaryCoreTraceExpression (P a))).div (inputConstant 2)
  have h₂ := inputConstant_bound 2 w (ratFitsBits_mono hw (by norm_num [RatFitsBits] : RatFitsBits 2 (2:ℚ)))
  have hE (a : PauliAxis) : (e a).literalsBounded w := ⟨⟨hf a,⟨(hP a 0 0).1,(hP a 1 1).1⟩⟩,h₂⟩
  have hL : (binaryCoreFieldTraceExpression P f).literalsBounded w := sumFin_bounded _ w (by omega) (fun i => hE (responseAxisEquiv.symm i))
  have hS : (binaryCoreFieldTraceExpression P f).size≤28 := sumFin_size_le _ 8 (fun _ => le_rfl)
  obtain ⟨hc,he,hB,hC⟩ := (binaryCoreFieldTraceExpression P f).run_spec w 28 hL hS
  refine ⟨hc,he.trans ?_,hB,hC⟩
  rw [binaryCoreFieldTraceExpression,sumFin_value]
  exact Fintype.sum_equiv responseAxisEquiv.symm _ _ (fun i => by simp)

def binaryCoreSiteTargetExpression (K : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (a : PauliAxis) : BinaryRationalExpression :=
  (inputConstant responseTargetRat).mul (binaryCorePauliExpression K a)

def binaryCoreByproductTargetExpression (A : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (right : Bool) (a : PauliAxis) : BinaryRationalExpression :=
  (binaryResponsePauliCoordinateExpression A (if right then (0,referencePauliChartIndex a) else (referencePauliChartIndex a,0))).negate

def binaryReferenceChartTargetExpression (J : BinaryRational) : BinaryRationalExpression :=
  (inputConstant (-responseTargetRat)).mul (word J)

theorem binaryReferenceChartTargetExpression_spec (J : BinaryRational) (w : ℕ) (hw : 91≤w)
    (hJ : J.Canonical ∧ RatFitsBits w J.value) :
    let R := (binaryReferenceChartTargetExpression J).run
    R.1.Canonical ∧ R.1.value= -responseTargetRat*J.value ∧ RatFitsBits (3*(w+1)) R.1.value ∧ R.2≤3*stepBudget (3*(w+1)) := by
  have hTarget : RatFitsBits w (-responseTargetRat) :=
    ratFitsBits_mono hw (ratFitsBits_neg (by unfold responseTargetRat; rw [one_div]; exact ratFitsBits_inv_total (ratFitsBits_two_pow 90)))
  have hL : (binaryReferenceChartTargetExpression J).literalsBounded w := ⟨inputConstant_bound _ _ hTarget,hJ⟩
  obtain ⟨hc,he,hB,hC⟩ := (binaryReferenceChartTargetExpression J).run_spec w 3 hL le_rfl
  exact ⟨hc,he.trans (by simp [binaryReferenceChartTargetExpression]),hB,hC⟩

def binaryCoreCounterfield (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat) (u : PauliAxis → BinaryRational) :
    ((PauliAxis → BinaryRational) × BinaryRational) × ℕ :=
  let M := binaryCoreFieldMatrix W
  let f := binaryCoreFields M.1 u
  let P := eagerFiniteVector fun i : Fin 3 => binaryCoreControlCompression W (responseAxisEquiv.symm i)
  let T := (binaryCoreFieldTraceExpression (fun a => (P (responseAxisEquiv a)).1) f.1).run
  ((f.1,T.1),M.2+f.2+(∑ i, (P i).2)+T.2+64*3+7)

def binaryCoreCounterfieldWidth (c d w : ℕ) : ℕ := 78*(w+binaryCoreFieldMatrixWidth c d w+1)

def binaryCoreCounterfieldTraceWidth (c d e w : ℕ) : ℕ :=
  binaryCoreCounterfieldWidth c d w+binaryGaussianRatPullbackWidth 8 (w+e)+2

def binaryCoreCounterfieldBudget (c d e w : ℕ) : ℕ :=
  binaryCoreFieldMatrixBudget c d w+(3*(78*stepBudget (binaryCoreCounterfieldWidth c d w))+3)+
    3*binaryGaussianRatPullbackBudget 8 2 (w+e)+28*stepBudget (28*(binaryCoreCounterfieldTraceWidth c d e w+1))+64*3+7

attribute [local irreducible] binaryCoreFieldMatrix binaryCoreFields binaryCoreControlCompression binaryCoreFieldTraceExpression

theorem binaryCoreCounterfield_spec : ∃ c d e : ℕ, ∀ (W : Matrix (Fin 8) (Fin 2) BinaryGaussianRat) (u : PauliAxis → BinaryRational) (w : ℕ),
    (∀ i j, (W i j).fits w) → (∀ a, (u a).Canonical ∧ RatFitsBits w (u a).value) →
    let R := binaryCoreCounterfield W u
    let W₀ := W.map BinaryGaussianRat.value
    let f := referenceRationalFieldSolve W₀ (fun a => (u a).value)
    (∀ a, (R.1.1 a).Canonical ∧ (R.1.1 a).value=f a ∧ RatFitsBits (binaryCoreCounterfieldWidth c d w) (R.1.1 a).value) ∧
      (R.1.2.Canonical ∧ R.1.2.value=referenceRationalFieldTrace W₀ f ∧
        RatFitsBits (28*(binaryCoreCounterfieldTraceWidth c d e w+1)) R.1.2.value) ∧
      R.2≤binaryCoreCounterfieldBudget c d e w := by
  obtain ⟨c,d,hM⟩ := binaryCoreFieldMatrix_spec
  obtain ⟨e,hP⟩ := binaryCoreControlCompression_spec
  refine ⟨c,d,e,?_⟩
  intro W u w hW hu R W₀ f₀
  let M := binaryCoreFieldMatrix W
  let V := w+binaryCoreFieldMatrixWidth c d w
  let f := binaryCoreFields M.1 u
  let P := eagerFiniteVector fun i : Fin 3 => binaryCoreControlCompression W (responseAxisEquiv.symm i)
  let T := (binaryCoreFieldTraceExpression (fun a => (P (responseAxisEquiv a)).1) f.1).run
  let Q := binaryCoreCounterfieldWidth c d w
  let Z := binaryCoreCounterfieldTraceWidth c d e w
  obtain ⟨hMe,hMf,hMC⟩ := hM W w hW
  obtain ⟨hF,hFC⟩ := binaryCoreFields_spec M.1 u V
    (fun a b => ⟨(hMf a b).1,ratFitsBits_mono (Nat.le_add_left ..) (hMf a b).2⟩)
    (fun a => ⟨(hu a).1,ratFitsBits_mono (Nat.le_add_right ..) (hu a).2⟩)
  have hFe : (fun a => (f.1 a).value)=f₀ := by
    funext a
    have h := (hF a).2.1
    change (f.1 a).value=_ at h
    change M.1.map BinaryRational.value=_ at hMe
    rw [hMe] at h
    exact h
  have hP' (i : Fin 3) := hP W (responseAxisEquiv.symm i) w hW
  have hPf (a : PauliAxis) (i j : Fin 2) : ((P (responseAxisEquiv a)).1 i j).fits Z := by
    have h := (hP' (responseAxisEquiv a)).2.1 i j
    have hh : binaryGaussianRatPullbackWidth 8 (w+e)≤Z := (Nat.le_add_left ..).trans (Nat.le_add_right ..)
    simpa only [P,eagerFiniteVector_eq] using BinaryGaussianRat.fits_mono h hh
  have hFf (a : PauliAxis) : (f.1 a).Canonical ∧ RatFitsBits Z (f.1 a).value :=
    ⟨(hF a).1,ratFitsBits_mono (show Q≤Z from (Nat.le_add_right ..).trans (Nat.le_add_right ..)) (hF a).2.2⟩
  obtain ⟨hTc,hTe,hTfit,hTC⟩ := binaryCoreFieldTraceExpression_spec (fun a => (P (responseAxisEquiv a)).1) f.1 Z
    (by unfold Z binaryCoreCounterfieldTraceWidth; omega) hPf hFf
  have hTrace : T.1.value=referenceRationalFieldTrace W₀ f₀ := by
    change T.1.value=_ at hTe
    rw [hTe,referenceRationalFieldTrace]
    apply Finset.sum_congr rfl
    intro a _
    have h := (hP' (responseAxisEquiv a)).1
    have hh : (P (responseAxisEquiv a)).1.map BinaryGaussianRat.value=referenceRationalControlCompression W₀ a := by
      simpa only [P,eagerFiniteVector_eq,Equiv.symm_apply_apply,W₀] using h
    rw [hh,congrFun hFe a]
  refine ⟨fun a => ⟨(hF a).1,congrFun hFe a,(hF a).2.2⟩,⟨hTc,hTrace,hTfit⟩,?_⟩
  have hPC : (∑ i : Fin 3, (P i).2)≤3*binaryGaussianRatPullbackBudget 8 2 (w+e) := by
    calc
      _ ≤ ∑ _ : Fin 3, binaryGaussianRatPullbackBudget 8 2 (w+e) := Finset.sum_le_sum (fun i _ => by
        simpa only [P,eagerFiniteVector_eq] using (hP' i).2.2)
      _ = _ := by simp
  change M.2≤_ at hMC
  change f.2≤3*(78*stepBudget Q)+3 at hFC
  change T.2≤28*stepBudget (28*(Z+1)) at hTC
  change M.2+f.2+(∑ i : Fin 3, (P i).2)+T.2+64*3+7≤_
  change _≤binaryCoreFieldMatrixBudget c d w+(3*(78*stepBudget Q)+3)+3*binaryGaussianRatPullbackBudget 8 2 (w+e)+
    28*stepBudget (28*(Z+1))+64*3+7
  omega

def binaryCoreSiteTarget (K : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (a : PauliAxis) : BinaryRational × ℕ :=
  let R := (binaryCorePauliExpression K a).run
  let k := binaryEncodeRational responseTargetRat
  let U := k.multiply R.1
  (U.1,R.2+U.2+1)

def binaryCoreSiteTargetWidth (c w : ℕ) : ℕ := 44*(w+c+1)+91

attribute [local irreducible] binaryEncodeRational binaryCorePauliExpression BinaryRational.multiply

theorem binaryCoreSiteTarget_spec : ∃ c : ℕ, ∀ (K : Matrix (Fin 2) (Fin 2) BinaryGaussianRat) (a : PauliAxis) (w : ℕ),
    (∀ i j, (K i j).fits w) →
    let R := binaryCoreSiteTarget K a
    R.1.Canonical ∧ R.1.value=responseTargetRat*referenceRationalPauli a (K.map BinaryGaussianRat.value) ∧
      RatFitsBits (binaryCoreSiteTargetWidth c w) R.1.value ∧
      R.2≤44*stepBudget (44*(w+c+1))+rationalInstructionBudget 0 (binaryCoreSiteTargetWidth c w)+1 := by
  obtain ⟨c,hC⟩ := binaryCorePauliExpression_spec
  refine ⟨c,?_⟩
  intro K a w hK Out
  let R := (binaryCorePauliExpression K a).run
  let k := binaryEncodeRational responseTargetRat
  let U := k.multiply R.1
  let W := binaryCoreSiteTargetWidth c w
  obtain ⟨hCan,hExact,hFit,hCost⟩ := hC K a w hK
  have hk : k.Canonical := binaryEncodeRational_canonical _
  have hKV : k.value=responseTargetRat := binaryEncodeRational_exact _
  have hkFit : RatFitsBits 91 k.value := by rw [hKV,responseTargetRat,one_div]; exact ratFitsBits_inv_total (ratFitsBits_two_pow 90)
  have hUV := k.multiply_exact R.1 hk.2.2.1 hCan.2.2.1
  have hUC := BinaryRationalFoldOp.applyBinary_cost .product W
    (BinaryRational.fits_of_canonical hk (ratFitsBits_mono (Nat.le_add_left ..) hkFit))
    (BinaryRational.fits_of_canonical hCan (ratFitsBits_mono (Nat.le_add_right ..) hFit))
  refine ⟨BinaryRational.multiply_canonical hk hCan,?_,?_,?_⟩
  · change U.1.value=_
    rw [hUV,hKV,show R.1.value=_ from hExact]
  · change RatFitsBits W U.1.value
    rw [hUV]
    exact ratFitsBits_mono (by unfold W binaryCoreSiteTargetWidth; omega) (ratFitsBits_mul hkFit hFit)
  · change R.2+U.2+1≤_
    exact Nat.add_le_add_right (Nat.add_le_add hCost hUC) _

theorem binaryCoreByproductTargetExpression_spec : ∃ c : ℕ, ∀ (A : Matrix (Fin 4) (Fin 4) BinaryGaussianRat)
    (right : Bool) (a : PauliAxis) (w : ℕ), (∀ i j, (A i j).fits w) →
    let R := (binaryCoreByproductTargetExpression A right a).run
    R.1.Canonical ∧ R.1.value= -responseRationalPauliCoordinate (A.map BinaryGaussianRat.value)
        (if right then (0,referencePauliChartIndex a) else (referencePauliChartIndex a,0)) ∧
      RatFitsBits (148*(w+c+1)) R.1.value ∧ R.2≤148*stepBudget (148*(w+c+1))+1 := by
  obtain ⟨c,hC⟩ := binaryResponsePauliCoordinateExpression_spec
  refine ⟨c,?_⟩
  intro A right a w hA Out
  let j := if right then (0,referencePauliChartIndex a) else (referencePauliChartIndex a,0)
  let R := (binaryResponsePauliCoordinateExpression A j).run
  obtain ⟨hc,he,hB,hCost⟩ := hC A j w hA
  refine ⟨BinaryRational.negate_canonical hc,?_,?_,Nat.add_le_add_right hCost _⟩
  · exact R.1.negate_exact.trans (congrArg Neg.neg he)
  · exact R.1.negate_exact.symm ▸ ratFitsBits_neg hB

end QMA1D
