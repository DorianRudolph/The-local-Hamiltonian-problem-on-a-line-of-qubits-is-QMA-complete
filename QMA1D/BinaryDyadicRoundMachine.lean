import QMA1D.BinaryDyadicRound
import QMA1D.RationalProgramMachine
import QMA1D.TuringMachineMapRows

/-! The dyadic rounding kernel uses the uniform rational register interpreter. -/

namespace QMA1D

open Turing

structure DyadicRoundMachineInput where
  precision : ℕ
  width : ℕ
  coefficient : BinaryRational
  canonical : coefficient.Canonical
  fits : RatFitsBits width coefficient.value

def binaryDyadicRoundMachineState (p : DyadicRoundMachineInput) : RationalProgramState 1 where
  instructions := binaryDyadicRoundInstructions
  registers := ![p.coefficient,binaryTwoPower p.precision]
  width := p.width+2*p.precision+2
  positive := by
    intro i
    fin_cases i
    · exact p.canonical.2.2.1
    · exact (binaryTwoPower_canonical p.precision).2.2.1
  fits := binaryDyadicRound_fitsThrough p.precision p.width p.coefficient p.canonical p.fits

def binaryDyadicRoundMachineEncoding (p : DyadicRoundMachineInput) : List (Option RationalProgramLetter) :=
  rationalProgramInput (binaryDyadicRoundMachineState p)

noncomputable def rationalRegisterZero_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalRegisterTape (r := r+1)) binaryRationalWord
      (fun s => s (0 : Fin (r+1))) := by
  let F := rationalRegisterRead_polytime (r+1)
  refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
  intro s
  exact F.outputsFun (0,s)

/-- Compute the rounded rational word by executing the four register
instructions on the Turing machine. -/
noncomputable def binaryDyadicRound_polytime :
    TM2ComputableInPolyTime binaryDyadicRoundMachineEncoding binaryRationalWord
      (fun p => (binaryDyadicRound p.precision p.coefficient).1) := by
  let F := rationalProgramRunBinary_polytime 1
  let G := machineComposition_polytime F (rationalRegisterZero_polytime 1) (some none)
  refine {tm:=G.tm,inputAlphabet:=G.inputAlphabet,outputAlphabet:=G.outputAlphabet,time:=G.time,outputsFun:=?_}
  intro p
  exact G.outputsFun (binaryDyadicRoundMachineState p)

/-- Round a list of coefficients, using the same tape program for every record. -/
noncomputable def binaryDyadicRoundBatch_polytime :
    TM2ComputableInPolyTime (encodedRows binaryDyadicRoundMachineEncoding)
      (encodedRows binaryRationalWord)
      (List.map (fun p => (binaryDyadicRound p.precision p.coefficient).1)) :=
  machineMapRows_polytime binaryDyadicRound_polytime none

end QMA1D
