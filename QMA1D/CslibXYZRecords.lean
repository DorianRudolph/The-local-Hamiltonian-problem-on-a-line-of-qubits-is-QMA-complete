import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Prefix
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Nat
import QMA1D.CslibXYZTape

/-! Runtime coefficient and threshold decoding in Cslib Frontier. -/

namespace QMA1D.PromiseStatement

open Turing.MultiTapeTM

private noncomputable abbrev encCell := encFinite OpenXYZLetter
private abbrev separator : OpenXYZLetter := .inl none

private def isSeparator (c : OpenXYZLetter) : Bool := c == separator

private def endPositions (cs : List OpenXYZLetter) : List ℕ :=
  (cs.zipIdx.filter fun p => isSeparator p.1).map fun p => p.2+1

private def rowAt (cs : List OpenXYZLetter) (i : ℕ) : List OpenXYZLetter :=
  ((cs.drop ((0::endPositions cs).getD i 0)).takeWhile fun c => !isSeparator c)

private theorem positions_append (u v : List OpenXYZLetter) :
    endPositions (u++v) = endPositions u ++ (endPositions v).map (u.length+·) := by
  unfold endPositions
  rw [List.zipIdx_append,Nat.zero_add,List.zipIdx_eq_map_add (l := v) (i := u.length)]
  simp only [List.filter_append,List.filter_map,List.map_append,List.map_map,Function.comp_def]
  rfl

private theorem positions_no_separator (u : List OpenXYZLetter) (h : ∀ c∈u, isSeparator c=false) :
    endPositions u=[] := by
  unfold endPositions
  have : (u.zipIdx.filter fun p => isSeparator p.1) = [] := by
    rw [List.filter_eq_nil_iff]
    rintro ⟨c,i⟩ hi
    rw [h c (by simpa [List.zipIdx_map_fst] using List.mem_map_of_mem (f := Prod.fst) hi)]
    decide
  rw [this,List.map_nil]

private theorem rowAt_frame_zero (u v : List OpenXYZLetter) (hu : ∀ c∈u, isSeparator c=false) :
    rowAt (u++separator::v) 0 = u := by
  change (u++separator::v).takeWhile (fun c => !isSeparator c) = u
  rw [List.takeWhile_append_of_pos (fun c hc => by simp [hu c hc])]
  simp [isSeparator]

private theorem rowAt_frame_succ (u v : List OpenXYZLetter) (hu : ∀ c∈u, isSeparator c=false)
    {i : ℕ} (hi : i < (0::endPositions v).length) :
    rowAt (u++separator::v) (i+1) = rowAt v i := by
  have hp : endPositions (u++separator::v) = (0::endPositions v).map (u.length+1+·) := by
    rw [show u++separator::v = (u++[separator])++v by simp,positions_append,
      positions_append u [separator],positions_no_separator _ hu]
    simp [endPositions,isSeparator]
  unfold rowAt
  rw [hp,List.getD_cons_succ,List.getD_eq_getElem _ _ (by simpa using hi),List.getElem_map]
  rw [show u.length+1+(0::endPositions v)[i] =
      (u++[separator]).length + (0::endPositions v).getD i 0 by
    rw [List.getD_eq_getElem _ _ hi]
    simp]
  rw [show u++separator::v = (u++[separator])++v by simp,← List.drop_drop,List.drop_append_length]

private theorem positions_length (cs : List OpenXYZLetter) :
    (endPositions cs).length = cs.countP isSeparator := by
  simp only [endPositions,List.length_map,← List.countP_eq_length_filter]
  rw [show (fun p : OpenXYZLetter × ℕ => isSeparator p.1) = isSeparator ∘ Prod.fst from rfl,
    ← List.countP_map,List.zipIdx_map_fst]

private theorem encOpenXYZ_cons (r : BinaryRational) (rs : List BinaryRational) (k : ℕ) :
    encOpenXYZ (r::rs,k) =
      ((binaryRationalWord r).map (fun c => .inl (some c))) ++ separator::encOpenXYZ (rs,k) := by
  simp [encOpenXYZ,encodedRows,List.map_map,Function.comp_def,List.append_assoc]

private theorem endPositions_encoded_length (rs : List BinaryRational) (k : ℕ) :
    (endPositions (encOpenXYZ (rs,k))).length = rs.length := by
  induction rs with
  | nil =>
    apply (congrArg List.length (positions_no_separator _ ?_)).trans rfl
    simp [encOpenXYZ,encodedRows,isSeparator]
  | cons r rs ih =>
    rw [encOpenXYZ_cons]
    have h : ∀ c ∈ (binaryRationalWord r).map (fun c => (Sum.inl (some c) : OpenXYZLetter)),
        isSeparator c=false := by
      intro c hc
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hc
      simp [isSeparator]
    have hv := positions_length (encOpenXYZ (rs,k))
    have hu := positions_length ((binaryRationalWord r).map (fun c => (Sum.inl (some c) : OpenXYZLetter)))
    rw [positions_no_separator _ h] at hu
    rw [positions_length,List.countP_append,List.countP_cons,← hu,← hv,ih]
    simp [isSeparator]

private theorem rowAt_record (rs : List BinaryRational) (k i : ℕ) (hi : i<rs.length) :
    rowAt (encOpenXYZ (rs,k)) i = (binaryRationalWord rs[i]).map (fun c => .inl (some c)) := by
  induction rs generalizing i with
  | nil => simp at hi
  | cons r rs ih =>
    rw [encOpenXYZ_cons]
    have h : ∀ c∈(binaryRationalWord r).map (fun c => (Sum.inl (some c) : OpenXYZLetter)),
        isSeparator c=false := by
      intro c hc
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hc
      simp [isSeparator]
    cases i with
    | zero => exact rowAt_frame_zero _ _ h
    | succ i =>
      have hI : i<rs.length := Nat.lt_of_succ_lt_succ hi
      rw [rowAt_frame_succ _ _ h (by simpa only [List.length_cons,endPositions_encoded_length] using Nat.lt_succ_of_lt hI)]
      exact ih i hI

private def isNumerator : OpenXYZLetter → Bool
  | .inl (some (.inl (.inl _))) => true
  | _ => false

private def isDenominator : OpenXYZLetter → Bool
  | .inl (some (.inl (.inr _))) => true
  | _ => false

private def cellBit : OpenXYZLetter → Bool
  | .inl (some (.inl (.inl b))) | .inl (some (.inl (.inr b))) | .inl (some (.inr b)) => b
  | _ => false

private def rawRowValue (cs : List OpenXYZLetter) : ℚ :=
  let a := ofBits ((cs.filter isNumerator).map cellBit)
  let b := ofBits ((cs.filter isDenominator).map cellBit)
  let z : ℤ := if cellBit (cs.getD 0 separator) then -(a : ℤ) else a
  Rat.divInt z b

private theorem ofBits_eq_local (bs : List Bool) : ofBits bs = binaryValueLE bs := by
  induction bs with
  | nil => rfl
  | cons a bs ih =>
    cases a <;> simp [ofBits,binaryValueLE,Nat.bit,← ih, Nat.two_mul, Nat.add_comm]

private theorem rawRowValue_exact (r : BinaryRational) :
    rawRowValue ((binaryRationalWord r).map (fun c => .inl (some c))) = r.value := by
  obtain ⟨⟨s,a⟩,b⟩ := r
  simp only [rawRowValue,binaryRationalWord,List.getD_cons_zero,List.map_cons,List.map_append,
    List.map_map,List.filter_cons,List.filter_append,List.filter_map,Function.comp_def,
    isNumerator,isDenominator,cellBit,Bool.false_eq_true,ite_false,
    List.filter_true,List.filter_false,List.nil_append,List.append_nil,List.map_nil,ofBits_eq_local,
    BinaryRational.value,BinaryInteger.value,Rat.divInt_eq_div,Int.cast_natCast]
  cases s <;> simp

/-- Read the coefficient and threshold values directly from the input bits. -/
def xyzRuntimeValues (x : List Bool) : List ℚ :=
  let cs := openXYZCells x
  (List.range (endPositions cs).length).map fun i => rawRowValue (rowAt cs i)

theorem xyzRuntimeValues_exact (x : OpenXYZInput) :
    xyzRuntimeValues (encOpenXYZBits x) = x.1.map BinaryRational.value := by
  obtain ⟨rs,k⟩ := x
  unfold xyzRuntimeValues
  rw [openXYZCells_exact]
  dsimp only
  rw [endPositions_encoded_length]
  apply List.ext_getElem (by simp)
  intro i hi _
  simp only [List.length_map,List.length_range] at hi
  rw [List.getElem_map,List.getElem_map,List.getElem_range,rowAt_record _ _ _ hi,rawRowValue_exact]

private theorem endPositions_polytime :
    ComputableInPolyTime endPositions (encList encCell) (encList encUnary) := by
  have h : ComputableInPolyTime (fun p : OpenXYZLetter × ℕ => isSeparator p.1)
      (encPair encCell encUnary) encBool :=
    (ComputableInPolyTime.of_finite isSeparator).comp (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime (fun p : OpenXYZLetter × ℕ => p.2+1)
      (encPair encCell encUnary) encUnary := by fun_prop
  unfold endPositions
  fun_prop

private theorem rowAt_polytime :
    ComputableInPolyTime (fun p : List OpenXYZLetter × ℕ => rowAt p.1 p.2)
      (encPair (encList encCell) encUnary) (encList encCell) := by
  have h : ComputableInPolyTime (fun p : (List OpenXYZLetter × ℕ) × OpenXYZLetter => !isSeparator p.2)
      (encPair (encPair (encList encCell) encUnary) encCell) encBool :=
    (ComputableInPolyTime.of_finite (fun a => !isSeparator a)).comp (ComputableInPolyTime.snd _ _)
  have he := endPositions_polytime.comp (ComputableInPolyTime.fst (encList encCell) encUnary)
  unfold rowAt
  apply ComputableInPolyTime.takeWhileWithInput _ h
  fun_prop

private theorem rawRowValue_polytime :
    ComputableInPolyTime rawRowValue (encList encCell) encRat := by
  have hn : ComputableInPolyTime isNumerator encCell encBool := ComputableInPolyTime.of_finite _
  have hd : ComputableInPolyTime isDenominator encCell encBool := ComputableInPolyTime.of_finite _
  have hb : ComputableInPolyTime cellBit encCell encBool := ComputableInPolyTime.of_finite _
  have bits : ComputableInPolyTime (fun cs : List OpenXYZLetter => cs.map cellBit)
      (encList encCell) encBits := by
    exact ComputableInPolyTime.listToBits.comp (ComputableInPolyTime.map hb)
  have ha := ComputableInPolyTime.bitsToNat.comp (bits.comp (ComputableInPolyTime.filter hn))
  have hb' := ComputableInPolyTime.bitsToNat.comp (bits.comp (ComputableInPolyTime.filter hd))
  unfold rawRowValue
  fun_prop

theorem xyzRuntimeValues_polytime :
    ComputableInPolyTime xyzRuntimeValues encBits (encList encRat) := by
  have hcs := openXYZCells_polytime
  have he := endPositions_polytime.comp hcs
  have hrow := rawRowValue_polytime.comp
    (rowAt_polytime.comp ((hcs.comp (ComputableInPolyTime.fst encBits encUnary)).prod
      (ComputableInPolyTime.snd encBits encUnary)))
  exact ComputableInPolyTime.mapWithInput (by fun_prop) hrow

end QMA1D.PromiseStatement
