import QMA1D.BinaryCoreAxisRotation
import QMA1D.BinaryRotatedBackground
import QMA1D.RationalLongitudinalReduction

/-! Compute the contracted background basis at the certified tolerance and prepare the rotated input. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryLongitudinalToleranceExpression (g n C : BinaryRational) : BinaryRationalExpression :=
  (word g).div (((inputConstant 7680).mul (word n)).mul (word C))

theorem binaryLongitudinalToleranceExpression_spec (g n C : BinaryRational) (m Crot w : ℕ) (hw : 13≤w)
    (hg : g.Canonical ∧ RatFitsBits w g.value) (hn : n.Canonical ∧ RatFitsBits w n.value)
    (hC : C.Canonical ∧ RatFitsBits w C.value) (hne : n.value=(m+1 : ℚ)) (hCe : C.value=(Crot+1 : ℚ)) :
    let R := (binaryLongitudinalToleranceExpression g n C).runSufficientBits
    R.1=sufficientDyadicBits 0 (partIILongitudinalBackgroundTol g.value m Crot) ∧ R.1≤9*(w+1) ∧
      R.2≤9*stepBudget (9*(w+1))+9*(w+1)+1 := by
  let e := binaryLongitudinalToleranceExpression g n C
  have h := inputConstant_bound 7680 w (ratFitsBits_mono hw (by norm_num [RatFitsBits]))
  have hL : e.literalsBounded w := ⟨hg,⟨⟨h,hn⟩,hC⟩⟩
  have hS : e.size≤9 := by simp [e,binaryLongitudinalToleranceExpression,size]
  obtain ⟨he,hB,hPrice⟩ := e.runSufficientBits_spec w 9 hL hS
  exact ⟨he.trans (by simp [e,binaryLongitudinalToleranceExpression,partIILongitudinalBackgroundTol,hne,hCe]),hB,hPrice⟩

def binaryLongitudinalPreparation {m : ℕ} (b : Bool) (Crot prot : ℕ) (g : BinaryRational) (H : BinaryXYZChain (m+1)) :
    ((Fin m → Fin 9 → BinaryRational) × (Fin (m+1) → Matrix (Fin 2) (Fin 2) BinaryGaussianRat) × BinaryRational) × ℕ :=
  let n := binaryEncodeRational (m+1 : ℚ)
  let C := binaryEncodeRational (Crot+1 : ℚ)
  let r := (binaryLongitudinalToleranceExpression g n C).runSufficientBits
  let U := binaryCoreAxisRotation b Crot (prot+r.1)
  let R := binaryRotatedBackground H U.1
  let d := ((word g).div (inputConstant 2)).run
  ((R.1.1,R.1.2,d.1),r.2+U.2+R.2+d.2+m+Crot+prot+9)

def binaryLongitudinalPreparationWidth (c d m Crot p w : ℕ) : ℕ :=
  let r := w+m+Crot+13
  let v := w+2*binaryCoreAxisRotationWidth (binaryCoreAxisCoordinateWidth c d p) Crot p
  4*(r+1)+binaryRotatedBackgroundWidth v

def binaryLongitudinalPreparationBudget (a b c d e m Crot prot p w : ℕ) : ℕ :=
  let r := w+m+Crot+13
  let v := w+2*binaryCoreAxisRotationWidth (binaryCoreAxisCoordinateWidth c d p) Crot p
  9*stepBudget (9*(r+1))+9*(r+1)+1+binaryCoreAxisRotationBudget a b c d e Crot p+
    binaryRotatedBackgroundBudget m v+4*stepBudget (4*(r+1))+m+Crot+prot+9

attribute [local irreducible] binaryCoreAxisRotation binaryRotatedBackground binaryLongitudinalToleranceExpression

theorem binaryLongitudinalPreparation_spec : ∃ a b c d e : ℕ,
    ∀ {m : ℕ} (positiveZ : Bool) (Crot prot w : ℕ) (g : BinaryRational) (H : BinaryXYZChain (m+1)),
    (g.Canonical ∧ RatFitsBits w g.value) → H.coefficientsFit w →
    let p := sufficientDyadicBits prot (partIILongitudinalBackgroundTol g.value m Crot)
    let U := referenceCoreZRotationContractRat positiveZ Crot p
    let R := binaryLongitudinalPreparation positiveZ Crot prot g H
    let W := binaryLongitudinalPreparationWidth c d m Crot p w
    (∀ i j, (R.1.1 i j).Canonical ∧ RatFitsBits W (R.1.1 i j).value ∧
      (R.1.1 i j).value=referenceRotatedInteractionsRat H.value U i j) ∧
    (∀ i, (∀ a b, (R.1.2.1 i a b).fits W) ∧ (R.1.2.1 i).map BinaryGaussianRat.value=referenceRotatedLocalTermsRat H.value U i) ∧
    (R.1.2.2.Canonical ∧ R.1.2.2.value=g.value/2 ∧ RatFitsBits W R.1.2.2.value) ∧
    p≤prot+9*(w+m+Crot+14) ∧ R.2≤binaryLongitudinalPreparationBudget a b c d e m Crot prot p w := by
  obtain ⟨a,b,c,d,e,hRot⟩ := binaryCoreAxisRotation_spec
  refine ⟨a,b,c,d,e,?_⟩
  intro m positiveZ Crot prot w g H hg hH p U Out W
  let n := binaryEncodeRational (m+1 : ℚ)
  let C := binaryEncodeRational (Crot+1 : ℚ)
  let r := (binaryLongitudinalToleranceExpression g n C).runSufficientBits
  let u := binaryCoreAxisRotation positiveZ Crot (prot+r.1)
  let R := binaryRotatedBackground H u.1
  let d' := ((word g).div (inputConstant 2)).run
  let V := w+m+Crot+13
  let Y := w+2*binaryCoreAxisRotationWidth (binaryCoreAxisCoordinateWidth c d p) Crot p
  have hV : 13≤V := by dsimp only [V]; omega
  have hwV : w≤V := by dsimp only [V]; omega
  have hNat (i : ℕ) (hi : i≤V) : RatFitsBits V (i : ℚ) :=
    ratFitsBits_natCast _ (hi.trans_lt Nat.lt_two_pow_self) (by omega)
  have hn : n.Canonical ∧ RatFitsBits V n.value := ⟨binaryEncodeRational_canonical _,by
    rw [show n.value=(m+1 : ℚ) from binaryEncodeRational_exact _]
    exact_mod_cast hNat (m+1) (by dsimp only [V]; omega)⟩
  have hC : C.Canonical ∧ RatFitsBits V C.value := ⟨binaryEncodeRational_canonical _,by
    rw [show C.value=(Crot+1 : ℚ) from binaryEncodeRational_exact _]
    exact_mod_cast hNat (Crot+1) (by dsimp only [V]; omega)⟩
  obtain ⟨hRe,hRB,hRC⟩ := binaryLongitudinalToleranceExpression_spec g n C m Crot V hV
    ⟨hg.1,ratFitsBits_mono hwV hg.2⟩ hn hC (binaryEncodeRational_exact _) (binaryEncodeRational_exact _)
  have hre : r.1=sufficientDyadicBits 0 (partIILongitudinalBackgroundTol g.value m Crot) := hRe
  have hp : prot+r.1=p := by rw [hre]; simp only [p,sufficientDyadicBits,zero_add,Nat.add_assoc]
  obtain ⟨hUe,hUF,hUC⟩ := hRot positiveZ Crot p
  have hu : u.1.map BinaryGaussianRat.value=U := by simpa only [u,U,hp] using hUe
  have hUY (i j) : (u.1 i j).fits Y := by
    simp only [u,hp]
    exact BinaryGaussianRat.fits_mono (hUF i j) (Nat.le_add_left ..)
  have hY : 0<Y := (ratFitsBits_pos hg.2).trans_le (Nat.le_add_right ..)
  have hwY : w≤Y := Nat.le_add_right ..
  have hHY : H.coefficientsFit Y :=
    ⟨fun i a => ⟨(hH.1 i a).1,ratFitsBits_mono hwY (hH.1 i a).2⟩,fun i a => ⟨(hH.2 i a).1,ratFitsBits_mono hwY (hH.2 i a).2⟩⟩
  obtain ⟨hJ,hK,hCost⟩ := binaryRotatedBackground_spec H u.1 Y hY hHY hUY
  have h₂ : RatFitsBits V (2:ℚ) := ratFitsBits_mono (by omega) (by norm_num [RatFitsBits] : RatFitsBits 2 (2:ℚ))
  obtain ⟨hdc,hde,hdF,hdC⟩ := ((word g).div (inputConstant 2)).run_spec V 4
    ⟨⟨hg.1,ratFitsBits_mono hwV hg.2⟩,inputConstant_bound _ _ h₂⟩ le_rfl
  refine ⟨fun i j => ⟨(hJ i j).1,ratFitsBits_mono (Nat.le_add_left ..) (hJ i j).2.1,?_⟩,
    fun i => ⟨fun a b => BinaryGaussianRat.fits_mono ((hK i).1 a b) (Nat.le_add_left ..),?_⟩,
    ⟨hdc,hde.trans (by simp),ratFitsBits_mono (Nat.le_add_right ..) hdF⟩,?_,?_⟩
  · exact (hJ i j).2.2.trans (by rw [hu])
  · exact (hK i).2.trans (by rw [hu])
  · have hBits : r.1≤9*(V+1) := hRB
    rw [← hp]
    exact Nat.add_le_add_left hBits _
  · have hu' : u.2≤binaryCoreAxisRotationBudget a b c d e Crot p := by simpa only [u,hp] using hUC
    have hr' : r.2≤9*stepBudget (9*(V+1))+9*(V+1)+1 := hRC
    have hR' : R.2≤binaryRotatedBackgroundBudget m Y := hCost
    have hd' : d'.2≤4*stepBudget (4*(V+1)) := hdC
    change r.2+u.2+R.2+d'.2+m+Crot+prot+9≤_
    change _≤9*stepBudget (9*(V+1))+9*(V+1)+1+binaryCoreAxisRotationBudget a b c d e Crot p+
      binaryRotatedBackgroundBudget m Y+4*stepBudget (4*(V+1))+m+Crot+prot+9
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hr' hu') hR') hd') m) Crot) prot) 9

end QMA1D
