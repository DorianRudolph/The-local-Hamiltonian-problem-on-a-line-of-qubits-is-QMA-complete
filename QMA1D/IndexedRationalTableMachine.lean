import QMA1D.GaussianTableMachine
import QMA1D.UnaryNumericalMachine
import QMA1D.UnaryTapeArithmetic
import QMA1D.TuringMachineRowFrame

/-! Indexed rational records and unary iteration controls. -/

namespace QMA1D

open Turing RationalTapeArithmetic

abbrev IndexedRationalTable (ι : Type) [Fintype ι] := CanonicalTable (Fintype.card ι)

namespace IndexedRationalTable

variable {ι X A : Type} [Fintype ι] {enc : X → List A}

noncomputable def entry (a : IndexedRationalTable ι) (i : ι) : BinaryRational :=
  a.val (Fintype.equivFin ι i)

noncomputable def read (i : ι) : RationalTapeArithmetic (tableWord (n := Fintype.card ι)) :=
  tableRead (Fintype.equivFin ι i)

noncomputable def result (F : ι → RationalTapeArithmetic enc) (a : X) : IndexedRationalTable ι :=
  tableResult (fun i => F ((Fintype.equivFin ι).symm i)) a

noncomputable def write [Fintype A] (blank : A) (F : ι → RationalTapeArithmetic enc) :
    TM2ComputableInPolyTime enc tableWord (result F) :=
  tableWrite blank (fun i => F ((Fintype.equivFin ι).symm i))

@[simp] theorem read_value (i : ι) (a : IndexedRationalTable ι) :
    (read i).value a = a.entry i := rfl

@[simp] theorem result_entry (F : ι → RationalTapeArithmetic enc) (a : X) (i : ι) :
    (result F a).entry i = (F i).value a := by
  simp only [result, entry, tableResult, Equiv.symm_apply_apply]

theorem entry_bits (a : IndexedRationalTable ι) (i : ι) :
    RatFitsBits (tableWord a).length (a.entry i).value :=
  tableRead_bits a _

theorem word_length_le (a : IndexedRationalTable ι) (w : ℕ)
    (h : ∀ i, RatFitsBits w (a.entry i).value) :
    (tableWord a).length ≤ Fintype.card ι*(2*w+2) :=
  tableWord_length_le a w (fun i => by simpa only [entry, Equiv.apply_symm_apply] using h ((Fintype.equivFin ι).symm i))

/-- Lift an operand routine through a program that generates its input table. -/
noncomputable def fromTable [Fintype A] {n : ℕ} {make : X → CanonicalTable n}
    (F : TM2ComputableInPolyTime enc tableWord make)
    (g : RationalTapeArithmetic (tableWord (n := n))) : RationalTapeArithmetic enc where
  value := g.value ∘ make
  canonical := fun x => g.canonical (make x)
  machine := machineComposition_polytime F g.machine none

end IndexedRationalTable

namespace GaussianMatrixProgram

open IndexedRationalTable

abbrev Indices (n m : ℕ) := Fin n × Fin m × Fin 2

noncomputable def inTable {ι : Type} [Fintype ι] {n m : ℕ}
    (loc : Indices n m → ι) : GaussianMatrixProgram (tableWord (n := Fintype.card ι)) n m :=
  fun i j => ⟨read (loc (i,j,0)), read (loc (i,j,1))⟩

noncomputable def inValue {ι : Type} [Fintype ι] {n m : ℕ}
    (loc : Indices n m → ι) (a : IndexedRationalTable ι) : Matrix (Fin n) (Fin m) GaussianRat :=
  Matrix.of (fun i j => ⟨(a.entry (loc (i,j,0))).value, (a.entry (loc (i,j,1))).value⟩)

@[simp] theorem inTable_at {ι : Type} [Fintype ι] {n m : ℕ} (loc : Indices n m → ι)
    (a : IndexedRationalTable ι) :
    (inTable loc).value a = inValue loc a := rfl

noncomputable def component {X A : Type} {word : X → List A} {n m : ℕ}
    (M : GaussianMatrixProgram word n m) (i : Indices n m) : RationalTapeArithmetic word :=
  if i.2.2 = 0 then (M i.1 i.2.1).re else (M i.1 i.2.1).im

@[simp] theorem component_re {X A : Type} {word : X → List A} {n m : ℕ}
    (M : GaussianMatrixProgram word n m) (i : Fin n) (j : Fin m) (x : X) :
    ((component M (i,j,0)).value x).value = (M.value x i j).re := rfl

@[simp] theorem component_im {X A : Type} {word : X → List A} {n m : ℕ}
    (M : GaussianMatrixProgram word n m) (i : Fin n) (j : Fin m) (x : X) :
    ((component M (i,j,1)).value x).value = (M.value x i j).im := rfl

theorem inValue_bits {ι : Type} [Fintype ι] {n m : ℕ} (loc : Indices n m → ι)
    (a : IndexedRationalTable ι) (i : Fin n) (j : Fin m) :
    GaussianRatFitsBits (tableWord a).length (inValue loc a i j) :=
  ⟨entry_bits a _, entry_bits a _⟩

end GaussianMatrixProgram

private def unaryDigit : RationalWordLetter → Option Unit
  | .inl (.inl _) => some ()
  | _ => none

private theorem unaryCountRational_digit_length (n : ℕ) (hn : 0<n) :
    (unaryCountRational n).numerator.magnitude.length = n.log2+1 := by
  let q := unaryCountRational n
  have hc : q.Canonical := (unaryCountRational_exact n).1
  have he : q.value = (n : ℚ) := (unaryCountRational_exact n).2
  have hnq := (BinaryRational.canonical_num_den hc).1
  rw [he, Rat.num_natCast, Int.natAbs_natCast] at hnq
  have hu : q.numerator.magnitude.length ≤ n.log2+1 :=
    hc.1 ▸ binaryCanonicalWord_fits (hnq ▸ Nat.lt_log2_self : binaryValueLE q.numerator.magnitude < 2^(n.log2+1))
  have hl := binaryValueLE_lt_radix q.numerator.magnitude
  rw [← hnq] at hl
  change q.numerator.magnitude.length = n.log2+1
  by_contra! h
  have heq : q.numerator.magnitude.length ≤ n.log2 := by omega
  have hBound := (Nat.le_log2 (Nat.ne_of_gt hn)).mp (le_refl n.log2)
  exact (not_lt_of_ge ((Nat.pow_le_pow_right (by decide) heq).trans hBound)) hl

/-- Count the binary digits of a positive unary natural on tape. -/
noncomputable def unaryLog2Succ_polytime :
    TM2ComputableInPolyTime (fun n : ℕ+ => unaryRationalWord n.val) unaryRationalWord
      (fun n => n.val.log2+1) := by
  let H := wordFilterMap_polytime unaryDigit ()
  let K : TM2ComputableInPolyTime binaryRationalWord id (fun q => (binaryRationalWord q).filterMap unaryDigit) :=
    {toTM2ComputableAux := H.toTM2ComputableAux, time := H.time, outputsFun := fun q => H.outputsFun _}
  let F := machineComposition_polytime unaryCountRational_polytime K (.inr false)
  refine {toTM2ComputableAux := F.toTM2ComputableAux, time := F.time, outputsFun := ?_}
  intro a
  have he (q : BinaryRational) : (binaryRationalWord q).filterMap unaryDigit =
      List.replicate q.numerator.magnitude.length () := by
    simp only [binaryRationalWord, List.filterMap_cons, List.filterMap_append, List.filterMap_map,
      Function.comp_def, unaryDigit, List.filterMap_none, List.nil_append, List.append_nil,
      List.filterMap_eq_map', List.map_const']
  simpa only [Function.comp_def, he, unaryCountRational_digit_length a.val a.pos, unaryRationalWord, id]
    using F.outputsFun a.val

/-- Attach unary fuel to an already generated state without supplying any extra input. -/
noncomputable def machineUnaryPrefix_polytime {X S A B : Type} [Fintype A] [Fintype B]
    {enc : X → List A} {word : S → List B} {n : X → ℕ} {state : X → S}
    (N : TM2ComputableInPolyTime enc unaryRationalWord n)
    (F : TM2ComputableInPolyTime enc word state) (blankA : A) (blankB : B) :
    TM2ComputableInPolyTime enc id
      (fun x => List.replicate (n x) (none : Option B) ++ (word (state x)).map some) := by
  let C := machineMapOutputLetters_polytime N (fun _ => (none : Option B)) () none
  let W := machineMapOutputLetters_polytime F some blankB (none : Option B)
  let M := machineCollect_polytime C W blankA none
  refine {toTM2ComputableAux := M.toTM2ComputableAux,time := M.time,outputsFun := ?_}
  intro p
  simpa only [Function.comp_def, id, unaryRationalWord, List.map_replicate] using M.outputsFun p

/-- Attach one generated header to every record of a generated row tape. -/
noncomputable def machineGeneratedFrames_polytime {X S Y A B C : Type}
    [Fintype A] [Fintype B] [Fintype C]
    {enc : X → List A} {header : S → List B} {word : Y → List C} {get : X → S} {rows : X → List Y}
    (H : TM2ComputableInPolyTime enc header get) (R : TM2ComputableInPolyTime enc (encodedRows word) rows)
    (blankA : A) (blankB : B) :
    TM2ComputableInPolyTime enc (encodedRows (fun a : S × Y => framedRow (header a.1) (word a.2)))
      (fun p => (rows p).map (fun r => (get p,r))) := by
  let F := machineEncodedFanout_polytime H R blankA blankB none
  let G : TM2ComputableInPolyTime enc rowFrameTaggedEncoding (fun p => (header (get p),(rows p).map word)) := by
    refine {toTM2ComputableAux := F.toTM2ComputableAux,time := F.time,outputsFun := ?_}
    intro p
    simpa only [rowFrameTaggedEncoding,encodedRows,List.flatMap_map,id] using F.outputsFun p
  let J := machineComposition_polytime G (machineRowFrameTagged_polytime blankB) (.inl blankB)
  refine {toTM2ComputableAux := J.toTM2ComputableAux,time := J.time,outputsFun := ?_}
  intro p
  simpa only [Function.comp_def, encodedRows, List.flatMap_map, List.map_map, id] using J.outputsFun p

end QMA1D
