import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import QMA1D.CslibOpenXYZ
import QMA1D.XYZPromiseVerifierBounds

/-! Polynomial-time reading of the exact openXYZ encoding in Cslib Frontier. -/

namespace QMA1D.PromiseStatement

open Turing.MultiTapeTM

private def xyzCell (a b c : Bool) : OpenXYZLetter :=
  if a then
    if b then if c then .inr () else .inl none else .inl (some (.inr c))
  else
    if b then .inl (some (.inl (.inr c))) else .inl (some (.inl (.inl c)))

private def openXYZCellAt (bs : List Bool) (i : ℕ) : OpenXYZLetter :=
  xyzCell (bs.getD (4*i) false) (bs.getD (4*i+1) false) (bs.getD (4*i+2) false)

/-- Read four-bit cells, ignoring a final incomplete cell on unencoded words. -/
def openXYZCells (bs : List Bool) : List OpenXYZLetter :=
  (List.range (bs.length/4)).map (openXYZCellAt bs)

private theorem openXYZCellAt_polytime :
    ComputableInPolyTime (fun p : List Bool × ℕ => openXYZCellAt p.1 p.2)
      (encPair encBits encUnary) (encFinite OpenXYZLetter) := by
  have h : ComputableInPolyTime (fun v : Bool × Bool × Bool => xyzCell v.1 v.2.1 v.2.2)
      (encPair encBool (encPair encBool encBool)) (encFinite OpenXYZLetter) :=
    ComputableInPolyTime.of_finite _
  have hBits : ComputableInPolyTime (fun p : List Bool × ℕ =>
      (p.1.getD (4*p.2) false,p.1.getD (4*p.2+1) false,p.1.getD (4*p.2+2) false))
      (encPair encBits encUnary) (encPair encBool (encPair encBool encBool)) := by fun_prop
  exact h.comp hBits

theorem openXYZCells_polytime :
    ComputableInPolyTime openXYZCells encBits (encList (encFinite OpenXYZLetter)) := by
  have hl := ComputableInPolyTime.length_bits
  have hd := (ComputableInPolyTime.unary_div_const 4).comp hl
  have hr : ComputableInPolyTime (fun bs : List Bool => List.range (bs.length/4))
      encBits (encList encUnary) := by fun_prop
  exact ComputableInPolyTime.mapWithInput hr openXYZCellAt_polytime

private theorem cells_cons (a b c d : Bool) (bs : List Bool) :
    openXYZCells ([a,b,c,d]++bs) = xyzCell a b c :: openXYZCells bs := by
  unfold openXYZCells
  have h : ([a,b,c,d]++bs).length/4 = bs.length/4+1 := by simp; omega
  rw [h,List.range_succ_eq_map,List.map_cons,List.map_map]
  congr 1

/-- The tape read by the verifier is exactly the encoded coefficient, threshold,
and inverse-gap tape. -/
theorem openXYZCells_exact (x : OpenXYZInput) : openXYZCells (encOpenXYZBits x) = encOpenXYZ x := by
  change openXYZCells (xyzPairBits (xyzBitPairs (encOpenXYZ x))) = encOpenXYZ x
  generalize encOpenXYZ x = ys
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [xyzBitPairs,List.flatMap_cons,xyzPairBits,List.flatMap_append]
    let p := letterBitPairs y
    change openXYZCells ([p.1.1,p.1.2,p.2.1,p.2.2] ++
      xyzPairBits (xyzBitPairs ys)) = y::ys
    rw [cells_cons,ih]
    fin_cases y <;> rfl

theorem openXYZRoundsForLength_polytime :
    ComputableInPolyTime openXYZRoundsForLength encUnary encUnary := by
  unfold openXYZRoundsForLength
  simp only [pow_two]
  fun_prop

end QMA1D.PromiseStatement
