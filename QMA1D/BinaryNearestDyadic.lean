import QMA1D.BinaryDyadicRound
import QMA1D.BinaryRationalExpression
import QMA1D.PartIIRationalRounding
import QMA1D.RationalTotalBits

/-! The final nearest-mesh round in Part II has exact charged binary semantics. -/

namespace QMA1D

private def binaryHalfMesh (p : ℕ) : BinaryRational := ⟨⟨false,[true]⟩,(binaryTwoPower (p+1)).numerator.magnitude⟩

private theorem binaryHalfMesh_canonical (p : ℕ) : (binaryHalfMesh p).Canonical := by
  have h := binaryTwoPower_canonical (p+1)
  have hW : binaryValueLE (binaryTwoPower (p+1)).numerator.magnitude=2^(p+1) := by
    exact binaryTwoPower_word_value (p+1)
  exact ⟨rfl,h.1,by change 0<binaryValueLE (binaryTwoPower (p+1)).numerator.magnitude; rw [hW]; positivity,
    by change Nat.Coprime 1 _; simp⟩

private theorem binaryHalfMesh_exact (p : ℕ) : (binaryHalfMesh p).value=1/(2*(2 : ℚ)^p) := by
  have hb : (binaryTwoPower (p+1)).reciprocal.1=binaryHalfMesh p := by
    change (if binaryZero (List.replicate (p+1) false++[true]) then _ else _)=_
    have h : binaryZero (List.replicate (p+1) false++[true])=false := by
      apply Bool.eq_false_iff.mpr
      intro hz
      have h := (binaryZero_spec _).mp hz
      rw [binaryTwoPower_word_value] at h
      exact (by positivity : 0<(2 : ℕ)^(p+1)).ne' h
    rw [ite_eq_right (by simp [h])]
    rfl
  rw [← hb,((binaryTwoPower (p+1)).reciprocal_exact (binaryTwoPower_canonical _).2.2.1).1,binaryTwoPower_exact]
  rw [one_div,pow_succ']

def binaryNearestDyadic (p : ℕ) (x : BinaryRational) : BinaryRational × ℕ :=
  let a := x.add (binaryHalfMesh p)
  let r := binaryDyadicRound p a.1
  (r.1,p+4+a.2+r.2)

theorem binaryNearestDyadic_exact (p : ℕ) (x : BinaryRational) (hx : x.Canonical) :
    (binaryNearestDyadic p x).1.Canonical ∧ (binaryNearestDyadic p x).1.value=roundNearestDyadicRat p x.value := by
  have hM := binaryHalfMesh_canonical p
  have hA := BinaryRational.add_canonical hx hM
  refine ⟨binaryDyadicRound_canonical p _ hA,?_⟩
  simp only [binaryNearestDyadic,binaryDyadicRound_exact _ _ hA,x.add_exact _ hx.2.2.1 hM.2.2.1,
    binaryHalfMesh_exact,roundNearestDyadicRat]

private theorem binaryHalfMesh_fits (p : ℕ) : RatFitsBits (p+2) (binaryHalfMesh p).value := by
  rw [binaryHalfMesh_exact,one_div,← pow_succ']
  exact ratFitsBits_inv (ratFitsBits_two_pow (p+1)) (by positivity)

open BinaryRationalExpression

/-- Add half a mesh unit, then perform the same scaled floor as the dyadic
register program. -/
def binaryNearestExpression (p : ℕ) (E : BinaryRationalExpression) : BinaryRationalExpression :=
  let q := .word (binaryTwoPower p)
  .combine .product (.floor (.combine .product (.combine .sum E (.word (binaryHalfMesh p))) q))
    (.reciprocal q)

theorem binaryNearestExpression_run (p : ℕ) (E : BinaryRationalExpression) :
    (binaryNearestExpression p E).run.1=(binaryNearestDyadic p E.run.1).1 := by
  simp only [binaryNearestExpression,run,BinaryRationalFoldOp.applyBinary,binaryNearestDyadic,binaryDyadicRound,
    binaryDyadicRoundInstructions,rationalProgramRunBinary,List.foldl_cons,List.foldl_nil,RationalInstruction.runBinary,
    Matrix.cons_val_zero,Matrix.cons_val_one,Function.update_self,
    Function.update_of_ne (by decide : (0 : Fin 2)≠1),Function.update_of_ne (by decide : (1 : Fin 2)≠0)]

theorem binaryNearestExpression_size (p : ℕ) (E : BinaryRationalExpression) :
    (binaryNearestExpression p E).size=E.size+8 := by
  simp only [binaryNearestExpression,size]

theorem binaryNearestExpression_lits (p w : ℕ) (E : BinaryRationalExpression) (h : E.literalsBounded w)
    (hw : p+2≤w) : (binaryNearestExpression p E).literalsBounded w := by
  have hp : (binaryTwoPower p).Canonical ∧ RatFitsBits w (binaryTwoPower p).value := by
    refine ⟨binaryTwoPower_canonical p,?_⟩
    rw [binaryTwoPower_exact]
    exact ratFitsBits_mono (by omega) (ratFitsBits_two_pow p)
  exact ⟨⟨⟨h,⟨binaryHalfMesh_canonical p,ratFitsBits_mono hw (binaryHalfMesh_fits p)⟩⟩,hp⟩,hp⟩

theorem binaryNearestDyadic_cost (p w : ℕ) (x : BinaryRational) (hx : x.Canonical) (hw : RatFitsBits w x.value) :
    (binaryNearestDyadic p x).2≤
      rationalInstructionBudget 0 (w+p+2)+4*rationalInstructionBudget 2 (w+3*p+5)+3*p+12 := by
  have hM := binaryHalfMesh_canonical p
  have hf := binaryHalfMesh_fits p
  have hA := BinaryRational.add_canonical hx hM
  have hEq := x.add_exact _ hx.2.2.1 hM.2.2.1
  have hV : RatFitsBits (w+p+3) (x.add (binaryHalfMesh p)).1.value := by
    rw [hEq]
    exact ratFitsBits_mono (by omega) (ratFitsBits_add hw hf)
  have hX := BinaryRational.fits_of_canonical hx (ratFitsBits_mono (q := w+p+2) (by omega) hw)
  have hH := BinaryRational.fits_of_canonical hM (ratFitsBits_mono (q := w+p+2) (by omega) hf)
  have h₁ := x.add_cost (binaryHalfMesh p) (w+p+2) hX hH
  have h₂ := binaryDyadicRound_cost p _ _ hA hV
  have hB : w+p+3+2*p+2=w+3*p+5 := by omega
  rw [hB] at h₂
  have h₁' : (x.add (binaryHalfMesh p)).2≤rationalInstructionBudget 0 (w+p+2) := by
    unfold rationalInstructionBudget
    omega
  dsimp only [binaryNearestDyadic]
  omega

end QMA1D
