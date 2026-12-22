import QMA1D.RationalRegisterProgram
import QMA1D.RationalProgramBits

/-! Charged binary rounding of a rational coefficient onto a dyadic mesh. -/

namespace QMA1D

def binaryTwoPower (p : ℕ) : BinaryRational := ⟨⟨false,List.replicate p false ++ [true]⟩,[true]⟩

theorem binaryTwoPower_word_value (p : ℕ) : binaryValueLE (List.replicate p false ++ [true])=2^p := by
  induction p with
  | zero => rfl
  | succ p ih => simp only [List.replicate_succ,List.cons_append,binaryValueLE,Bool.toNat_false,zero_add,ih,pow_succ']

theorem binaryTwoPower_exact (p : ℕ) : (binaryTwoPower p).value=(2 : ℚ)^p := by
  change ((binaryValueLE (List.replicate p false ++ [true]) : ℕ) : ℚ)/binaryValueLE [true]=(2 : ℚ)^p
  rw [binaryTwoPower_word_value]
  norm_num [binaryValueLE]

private theorem binaryOne_word : binaryValueLE [true]=1 := rfl

theorem binaryTwoPower_canonical (p : ℕ) : (binaryTwoPower p).Canonical := by
  have hWord : binaryCanonicalWord (List.replicate p false ++ [true])=List.replicate p false ++ [true] := by
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [List.replicate_succ,List.cons_append,binaryCanonicalWord,ih]
      have hn : List.replicate p false ++ [true]≠[] := by simp
      cases h : List.replicate p false ++ [true] with
      | nil => exact (hn h).elim
      | cons x xs => rfl
  refine ⟨hWord,?_,?_,?_⟩
  · change binaryCanonicalWord [true]=[true]
    decide
  · change 0<binaryValueLE [true]
    decide
  · change (binaryValueLE (List.replicate p false ++ [true])).Coprime 1
    simp

def binaryDyadicRoundInstructions : List (RationalInstruction 2) :=
  [.mul 0 0 1,.floor 0 0,.inv 1 1,.mul 0 0 1]

def binaryDyadicRound (p : ℕ) (x : BinaryRational) : BinaryRational × ℕ :=
  let r := rationalProgramRunBinary binaryDyadicRoundInstructions ![x,binaryTwoPower p]
  (r.1 0,r.2+2*p+8)

theorem binaryDyadicRound_exact (p : ℕ) (x : BinaryRational) (hx : x.Canonical) :
    (binaryDyadicRound p x).1.value=roundDyadicRat p x.value := by
  let s : Fin 2 → BinaryRational := ![x,binaryTwoPower p]
  have hs : ∀ i, (s i).Canonical := by
    intro i
    fin_cases i
    · exact hx
    · exact binaryTwoPower_canonical p
  have he := (rationalProgramRunBinary_exact binaryDyadicRoundInstructions s (fun i => (hs i).2.2.1)).2
  have h := congrFun he 0
  change (binaryDyadicRound p x).1.value=_ at h
  rw [h]
  simp [s,binaryDyadicRoundInstructions,rationalProgramRun,RationalInstruction.run,binaryTwoPower_exact,roundDyadicRat]
  rw [mul_comm x.value, div_eq_mul_inv]

theorem binaryDyadicRound_canonical (p : ℕ) (x : BinaryRational) (hx : x.Canonical) :
    (binaryDyadicRound p x).1.Canonical := by
  have hs : ∀ i : Fin 2, ((![x,binaryTwoPower p] : Fin 2 → BinaryRational) i).Canonical := by
    intro i
    fin_cases i
    · exact hx
    · exact binaryTwoPower_canonical p
  exact rationalProgramRunBinary_canonical binaryDyadicRoundInstructions _ hs 0

theorem binaryDyadicRound_fitsThrough (p w : ℕ) (x : BinaryRational) (hx : x.Canonical)
    (hw : RatFitsBits w x.value) :
    RationalRegisters.fitsThrough (w+2*p+2) binaryDyadicRoundInstructions
      (![x,binaryTwoPower p] : Fin 2 → BinaryRational) := by
  let s : Fin 2 → BinaryRational := ![x,binaryTwoPower p]
  have hs : ∀ i, (s i).Canonical := by
    intro i
    fin_cases i
    · exact hx
    · exact binaryTwoPower_canonical p
  have hP := ratFitsBits_two_pow p
  have hPi := ratFitsBits_inv hP (by positivity)
  have hMul := ratFitsBits_mul hw hP
  have hFloor := ratFitsBits_floor hMul
  have hFinal := ratFitsBits_mul hFloor hPi
  have hX' := ratFitsBits_mono (q := w+2*p+2) (by omega) hw
  have hP' := ratFitsBits_mono (q := w+2*p+2) (by omega) hP
  have hPi' := ratFitsBits_mono (q := w+2*p+2) (by omega) hPi
  have hMul' := ratFitsBits_mono (q := w+2*p+2) (by omega) hMul
  have hFloor' := ratFitsBits_mono (q := w+2*p+2) (by omega) hFloor
  have hFinal' := ratFitsBits_mono (q := w+2*p+2) (by omega) hFinal
  have hTrack : RationalRegisters.rationalFitsThrough (w+2*p+2) binaryDyadicRoundInstructions (fun i => (s i).value) := by
    unfold binaryDyadicRoundInstructions
    simp only [RationalRegisters.rationalFitsThrough,RationalInstruction.run]
    repeat' constructor
    all_goals
      intro i
      have hI : i=0 ∨ i=1 := by fin_cases i <;> decide
      rcases hI with rfl | rfl <;> simp only [s,Matrix.cons_val_zero,Matrix.cons_val_one,Function.update_self,
        Function.update_of_ne (by decide : (0 : Fin 2)≠1),Function.update_of_ne (by decide : (1 : Fin 2)≠0),binaryTwoPower_exact]
    all_goals first | exact hX' | exact hP' | exact hPi' | exact hMul' | exact hFloor' | exact hFinal'
  exact RationalRegisters.fitsThrough_of_rational _ _ s hs hTrack

theorem binaryDyadicRound_cost (p w : ℕ) (x : BinaryRational) (hx : x.Canonical) (hw : RatFitsBits w x.value) :
    (binaryDyadicRound p x).2≤4*rationalInstructionBudget 2 (w+2*p+2)+2*p+8 := by
  have h := rationalProgramRunBinary_cost binaryDyadicRoundInstructions (![x,binaryTwoPower p] : Fin 2 → BinaryRational)
    (w+2*p+2) (binaryDyadicRound_fitsThrough p w x hx hw)
  exact Nat.add_le_add_right (Nat.add_le_add_right h _) _

end QMA1D
