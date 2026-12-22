import QMA1D.BinaryDyadicRoundMachine
import QMA1D.BinaryVerifierInputRounding

/-! A uniform tape program for signed rounding of all verifier field coefficients. -/

namespace QMA1D

open Turing Matrix

set_option maxHeartbeats 1500000

private def towardZeroInstructions : List (RationalInstruction 3) :=
  [.neg 0 2, .selectNegative 0 2 0 2, .mul 0 0 1, .floor 0 0,
    .inv 1 1, .mul 0 0 1, .neg 1 0, .selectNegative 0 2 1 0]

private def towardZeroRegisters (p : DyadicRoundMachineInput) : Fin 3 → BinaryRational :=
  ![p.coefficient,binaryTwoPower p.precision,p.coefficient]

private theorem towardZeroRegisters_canonical (p : DyadicRoundMachineInput) (i : Fin 3) :
    (towardZeroRegisters p i).Canonical := by
  fin_cases i
  · exact p.canonical
  · exact binaryTwoPower_canonical p.precision
  · exact p.canonical

private theorem towardZeroFits (p : DyadicRoundMachineInput) :
    RationalRegisters.fitsThrough (p.width+2*p.precision+2)
      towardZeroInstructions (towardZeroRegisters p) := by
  apply RationalRegisters.fitsThrough_of_rational _ _ _ (towardZeroRegisters_canonical p)
  let x := p.coefficient.value
  let k := (2 : ℚ)^p.precision
  let y := if x<0 then -x else x
  let W := p.width+2*p.precision+2
  have hx : RatFitsBits W x := ratFitsBits_mono (by dsimp [W]; omega) p.fits
  have hn := ratFitsBits_neg hx
  have hK := ratFitsBits_two_pow p.precision
  have hk : RatFitsBits W k := ratFitsBits_mono (by dsimp [W]; omega) hK
  have hKi := ratFitsBits_inv hK (by positivity)
  have hki : RatFitsBits W k⁻¹ := ratFitsBits_mono (by dsimp [W]; omega) hKi
  have hy : RatFitsBits p.width y := by
    unfold y
    split_ifs
    · exact ratFitsBits_neg p.fits
    · exact p.fits
  have hy' : RatFitsBits W y := ratFitsBits_mono (by dsimp [W]; omega) hy
  have hu := ratFitsBits_mul hy hK
  have hv := ratFitsBits_floor hu
  have hr : RatFitsBits W ((⌊y*k⌋ : ℚ)*k⁻¹) :=
    ratFitsBits_mono (by dsimp [W]; omega) (ratFitsBits_mul hv hKi)
  have hu' : RatFitsBits W (y*k) := ratFitsBits_mono (by dsimp [W]; omega) hu
  have hv' : RatFitsBits W (⌊y*k⌋ : ℚ) := ratFitsBits_mono (by dsimp [W]; omega) hv
  have hnr := ratFitsBits_neg hr
  have hs : RatFitsBits W (if x<0 then -((⌊y*k⌋ : ℚ)*k⁻¹) else (⌊y*k⌋ : ℚ)*k⁻¹) := by
    split_ifs <;> assumption
  change RationalRegisters.rationalFitsThrough W towardZeroInstructions _
  unfold towardZeroInstructions
  simp only [RationalRegisters.rationalFitsThrough,RationalInstruction.run]
  repeat' constructor
  all_goals
    intro i
    have hI : i=0 ∨ i=1 ∨ i=2 := by fin_cases i <;> decide
    rcases hI with rfl | rfl | rfl <;>
      simp only [towardZeroRegisters,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
        Function.update_self,Function.update_of_ne (by decide : (0 : Fin 3)≠1),
        Function.update_of_ne (by decide : (1 : Fin 3)≠0),
        Function.update_of_ne (by decide : (2 : Fin 3)≠0),
        Function.update_of_ne (by decide : (2 : Fin 3)≠1),binaryTwoPower_exact]
  all_goals
    first | exact hx | exact hn | exact hk | exact hki | exact hy' | exact hu' | exact hv' | exact hr | exact hnr | exact hs

private theorem towardZeroRun_exact (p : DyadicRoundMachineInput) :
    (rationalProgramRunBinary towardZeroInstructions (towardZeroRegisters p)).1 0 =
      (binaryRoundTowardZero p.precision p.coefficient).1 := by
  let x := p.coefficient
  change (rationalProgramRunBinary towardZeroInstructions _).1 0 =
    (binaryRoundTowardZero p.precision x).1
  cases h : x.isNegative <;>
    simp only [binaryRoundTowardZero,binaryDyadicRound,binaryDyadicRoundInstructions,
      towardZeroInstructions,towardZeroRegisters,rationalProgramRunBinary,List.foldl_cons,List.foldl_nil,
      RationalInstruction.runBinary,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
      Function.update_self,Function.update_of_ne (by decide : (0 : Fin 3)≠1),
      Function.update_of_ne (by decide : (1 : Fin 3)≠0),
      Function.update_of_ne (by decide : (2 : Fin 3)≠0),
      Function.update_of_ne (by decide : (2 : Fin 3)≠1),
      Function.update_of_ne (by decide : (0 : Fin 2)≠1),
      Function.update_of_ne (by decide : (1 : Fin 2)≠0),← show x=p.coefficient from rfl,h,
      Bool.false_eq_true,ite_true,ite_false]

private def towardZeroState (p : DyadicRoundMachineInput) : RationalProgramState 2 where
  instructions := towardZeroInstructions
  registers := towardZeroRegisters p
  width := p.width+2*p.precision+2
  positive := fun i => (towardZeroRegisters_canonical p i).2.2.1
  fits := towardZeroFits p

def binaryRoundTowardZeroEncoding (p : DyadicRoundMachineInput) : List (Option RationalProgramLetter) :=
  rationalProgramInput (towardZeroState p)

/-- The signed dyadic truncation used by the verifier is computed on tape. -/
noncomputable def binaryRoundTowardZero_polytime :
    TM2ComputableInPolyTime binaryRoundTowardZeroEncoding binaryRationalWord
      (fun p => (binaryRoundTowardZero p.precision p.coefficient).1) := by
  let F := rationalProgramRunBinary_polytime 2
  let G := machineComposition_polytime F (rationalRegisterZero_polytime 2) (some none)
  refine {tm:=G.tm,inputAlphabet:=G.inputAlphabet,outputAlphabet:=G.outputAlphabet,time:=G.time,outputsFun:=?_}
  intro p
  have h := G.outputsFun (towardZeroState p)
  change TM2OutputsInTime G.tm _ (some (((binaryRationalWord
    ((rationalProgramRunBinary towardZeroInstructions (towardZeroRegisters p)).1 0))).map _)) _ at h
  rw [towardZeroRun_exact] at h
  exact h

noncomputable def binaryRoundTowardZeroBatch_polytime :
    TM2ComputableInPolyTime (encodedRows binaryRoundTowardZeroEncoding)
      (encodedRows binaryRationalWord)
      (List.map (fun p => (binaryRoundTowardZero p.precision p.coefficient).1)) :=
  machineMapRows_polytime binaryRoundTowardZero_polytime none

structure VerifierFieldRoundInput (n : ℕ) where
  chain : BinaryXYZChain n
  precision : ℕ
  width : ℕ
  fits : chain.coefficientsFit width

def verifierFieldRoundRows {n : ℕ} (p : VerifierFieldRoundInput n) : List DyadicRoundMachineInput :=
  (List.ofFn (fun q : Fin n => List.ofFn (fun a : Fin 3 =>
    let axis := responseAxisEquiv.symm a
    ⟨p.precision,p.width,p.chain.field q axis,(p.fits.2 q axis).1,(p.fits.2 q axis).2⟩))).flatten

def verifierFieldRoundOutput {n : ℕ} (p : VerifierFieldRoundInput n) : List BinaryRational :=
  let H := (binaryRoundVerifierFields p.chain p.precision).1
  (List.ofFn (fun q : Fin n => List.ofFn (fun a : Fin 3 => H.field q (responseAxisEquiv.symm a)))).flatten

/-- All field coefficients produced by the verifier's input rounding routine,
in site-major order. The input tape contains one encoded record per field. -/
noncomputable def binaryRoundVerifierFields_polytime (n : ℕ) :
    TM2ComputableInPolyTime (encodedRows binaryRoundTowardZeroEncoding ∘ verifierFieldRoundRows (n := n))
      (encodedRows binaryRationalWord) (verifierFieldRoundOutput (n := n)) := by
  let G := binaryRoundTowardZeroBatch_polytime
  refine {tm:=G.tm,inputAlphabet:=G.inputAlphabet,outputAlphabet:=G.outputAlphabet,time:=G.time,outputsFun:=?_}
  intro p
  have he : (verifierFieldRoundRows p).map (fun q => (binaryRoundTowardZero q.precision q.coefficient).1) =
      verifierFieldRoundOutput p := by
    simp [verifierFieldRoundRows,verifierFieldRoundOutput,List.map_flatten,List.map_ofFn,
      binaryRoundVerifierFields,eagerFiniteMatrix_apply,Function.comp_def]
  have h := G.outputsFun (verifierFieldRoundRows p)
  rw [he] at h
  exact h

end QMA1D
