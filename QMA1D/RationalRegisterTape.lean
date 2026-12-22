import QMA1D.BinaryRationalMultiplyMachine
import QMA1D.TuringMachineIndexedWrite

/-! The rational register representation uses the same canonical words as
the arithmetic machines. Register addresses are unary on the tape. -/

namespace QMA1D

open Turing

def rationalRegisterWords {r : ℕ} (s : Fin r → BinaryRational) : List (List RationalWordLetter) :=
  List.ofFn (fun i => binaryRationalWord (s i))

def rationalRegisterTape {r : ℕ} (s : Fin r → BinaryRational) : List (RegisterCell RationalWordLetter) :=
  registerRows (rationalRegisterWords s)

private theorem rationalRegisterWords_at {r : ℕ} (s : Fin r → BinaryRational) (i : Fin r) :
    (rationalRegisterWords s)[i.val]?=some (binaryRationalWord (s i)) := by
  simp only [rationalRegisterWords,List.getElem?_ofFn,i.isLt,dif_pos]

private theorem rationalRegisterWords_update {r : ℕ} (s : Fin r → BinaryRational) (i : Fin r)
    (x : BinaryRational) :
    (rationalRegisterWords s).set i.val (binaryRationalWord x)=
      rationalRegisterWords (Function.update s i x) := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k<r
  · have h : k<(rationalRegisterWords s).length := by simpa only [rationalRegisterWords,List.length_ofFn] using hk
    let j : Fin r := ⟨k,hk⟩
    by_cases hj : j=i
    · have hki : k=i.val := congrArg Fin.val hj
      rw [hki,List.getElem?_set_self (by simpa only [rationalRegisterWords,List.length_ofFn] using i.isLt)]
      rw [rationalRegisterWords_at,Function.update_self]
    · have hki : i.val≠k := fun e => hj (Fin.ext e.symm)
      rw [List.getElem?_set_ne hki]
      change (rationalRegisterWords s)[j.val]?=(rationalRegisterWords (Function.update s i x))[j.val]?
      rw [rationalRegisterWords_at,rationalRegisterWords_at,Function.update_of_ne hj]
  · have h₀ : (rationalRegisterWords s).length≤k := by
      simpa only [rationalRegisterWords,List.length_ofFn] using Nat.le_of_not_gt hk
    have h₁ : (rationalRegisterWords (Function.update s i x)).length≤k := by
      simpa only [rationalRegisterWords,List.length_ofFn] using Nat.le_of_not_gt hk
    rw [List.getElem?_eq_none (by simpa only [List.length_set] using h₀),List.getElem?_eq_none h₁]

def rationalRegisterReadInput {r : ℕ} (p : Fin r × (Fin r → BinaryRational)) :
    List (RegisterCell RationalWordLetter) :=
  registerReadInput (p.1.val,rationalRegisterWords p.2)

noncomputable def rationalRegisterRead_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalRegisterReadInput (r := r)) binaryRationalWord (fun p => p.2 p.1) := by
  let F := registerRead_polytime (Sum.inr false : RationalWordLetter)
  refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (p.1.val,rationalRegisterWords p.2)
  simpa only [Option.getD_some,rationalRegisterWords_at,rationalRegisterReadInput] using h

private def rationalWriteData {r : ℕ} (p : Fin r × (Fin r → BinaryRational) × BinaryRational) :
    {p : ℕ × List (List RationalWordLetter) × List RationalWordLetter // p.1<p.2.1.length} :=
  ⟨(p.1.val,rationalRegisterWords p.2.1,binaryRationalWord p.2.2),
    by simpa only [rationalRegisterWords,List.length_ofFn] using p.1.isLt⟩

def rationalRegisterWriteInput {r : ℕ} (p : Fin r × (Fin r → BinaryRational) × BinaryRational) :
    List (RegisterWriteCell RationalWordLetter) :=
  registerWriteInput (rationalWriteData p)

noncomputable def rationalRegisterWrite_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalRegisterWriteInput (r := r)) rationalRegisterTape
      (fun p => Function.update p.2.1 p.1 p.2.2) := by
  let F := registerWrite_polytime (Sum.inr false : RationalWordLetter)
  refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (rationalWriteData p)
  simpa only [rationalRegisterWriteInput,rationalWriteData,rationalRegisterWords_update,rationalRegisterTape] using h

end QMA1D
