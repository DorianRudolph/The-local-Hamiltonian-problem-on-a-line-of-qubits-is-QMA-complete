import QMA1D.RationalTapeArithmetic
import QMA1D.TuringMachineSelectRecord
import QMA1D.BinaryExpressionSums

/-! Fixed collections of rational tape computations and indexed operands. -/

namespace QMA1D

open Turing

namespace RationalTapeArithmetic

variable {X A : Type} {encoding : X → List A}

/-- Use a generated tape as the input of an operand routine. -/
noncomputable def through {Y B : Type} [Fintype B] {intermediate : Y → List B} {f : X → Y}
    (F : TM2ComputableInPolyTime encoding intermediate f) (g : RationalTapeArithmetic intermediate)
    (blank : B) : RationalTapeArithmetic encoding where
  value := g.value ∘ f
  canonical := fun x => g.canonical (f x)
  machine := machineComposition_polytime F g.machine blank

@[simp] theorem through_value {Y B : Type} [Fintype B] {intermediate : Y → List B} {f : X → Y}
    (F : TM2ComputableInPolyTime encoding intermediate f) (g : RationalTapeArithmetic intermediate)
    (blank : B) (x : X) : (through F g blank).value x = g.value (f x) := rfl

/-- Read an operand from a fixed position in a delimited table. -/
noncomputable def record {n : ℕ} (entries : X → Fin n → BinaryRational)
    (canonical : ∀ x i, (entries x i).Canonical) (i : Fin n) :
    RationalTapeArithmetic (fun x => encodedRows binaryRationalWord (List.ofFn (entries x))) where
  value := fun x => entries x i
  canonical := fun x => canonical x i
  machine := by
    let F := machineSelectRecord_polytime binaryRationalWord i.val (.inr false)
    refine {toTM2ComputableAux := F.toTM2ComputableAux, time := F.time, outputsFun := ?_}
    intro x
    have hi : (List.ofFn (entries x))[i.val]? = some (entries x i) := by
      rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn]
    simpa only [hi, Option.map_some, Option.getD_some, id] using F.outputsFun (List.ofFn (entries x))

/-- Preserve rational record boundaries when emitting a fixed list of computed entries. -/
noncomputable def batch_polytime [Fintype A] (blank : A) (rows : List (RationalTapeArithmetic encoding)) :
    TM2ComputableInPolyTime encoding (encodedRows binaryRationalWord)
      (fun p => rows.map (fun r => r.value p)) := by
  induction rows with
  | nil =>
    let F := wordFilterMap_polytime (fun _ : A => (none : Option (Option RationalWordLetter))) none
    refine {toTM2ComputableAux := F.toTM2ComputableAux, time := F.time, outputsFun := ?_}
    intro p
    simpa only [encodedRows, List.map_nil, List.flatMap_nil, List.filterMap_none] using F.outputsFun (encoding p)
  | cons r rs ih =>
    let F := machineMapOutputLetters_polytime r.machine some (.inr false) none
    let T := wordAppendOne_polytime (none : Option RationalWordLetter)
    let G : TM2ComputableInPolyTime (fun q => (binaryRationalWord q).map some) id
        (fun q => (binaryRationalWord q).map some ++ [none]) :=
      {toTM2ComputableAux := T.toTM2ComputableAux, time := T.time,
        outputsFun := fun q => T.outputsFun ((binaryRationalWord q).map some)}
    let H := machineCollect_polytime (machineComposition_polytime F G none) ih blank none
    refine {toTM2ComputableAux := H.toTM2ComputableAux, time := H.time, outputsFun := ?_}
    intro p
    simpa only [Function.comp_def, id, List.map_cons, encodedRows, List.flatMap_cons, List.append_assoc]
      using H.outputsFun p

@[simp] theorem record_value {n : ℕ} (entries : X → Fin n → BinaryRational)
    (canonical : ∀ x i, (entries x i).Canonical) (i : Fin n) (x : X) :
    (record entries canonical i).value x = entries x i := rfl

theorem constant_rat [Fintype A] (q : ℚ) (x : X) :
    ((constant (encoding := encoding) q).value x).value = q := binaryEncodeRational_exact q

theorem add_rat [Fintype A] (blank : A) (u v : RationalTapeArithmetic encoding) (x : X) :
    ((u.add blank v).value x).value = (u.value x).value + (v.value x).value :=
  BinaryRational.add_exact _ _ (u.canonical x).2.2.1 (v.canonical x).2.2.1

theorem mul_rat [Fintype A] (blank : A) (u v : RationalTapeArithmetic encoding) (x : X) :
    ((u.mul blank v).value x).value = (u.value x).value * (v.value x).value :=
  BinaryRational.multiply_exact _ _ (u.canonical x).2.2.1 (v.canonical x).2.2.1

theorem neg_rat (u : RationalTapeArithmetic encoding) (x : X) :
    (u.neg.value x).value = -(u.value x).value := BinaryRational.negate_exact _

theorem sub_rat [Fintype A] (blank : A) (u v : RationalTapeArithmetic encoding) (x : X) :
    ((u.sub blank v).value x).value = (u.value x).value - (v.value x).value := by
  rw [sub, add_rat, neg_rat, sub_eq_add_neg]

theorem div_rat [Fintype A] (blank : A) (u v : RationalTapeArithmetic encoding) (x : X) :
    ((u.div blank v).value x).value = (u.value x).value / (v.value x).value := by
  rw [div, mul_rat, inv_value, (BinaryRational.reciprocal_exact _ (v.canonical x).2.2.1).1, div_eq_mul_inv]

noncomputable def pow [Fintype A] (blank : A) (t : RationalTapeArithmetic encoding) :
    ℕ → RationalTapeArithmetic encoding
  | 0 => constant 1
  | n+1 => (pow blank t n).mul blank t

theorem pow_exact [Fintype A] (blank : A) (t : RationalTapeArithmetic encoding) (n : ℕ) (p : X) :
    (t.pow blank n).value p = ((BinaryRationalExpression.word (t.value p)).pow n).run.1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pow, mul_value, ih, BinaryRationalExpression.pow, BinaryRationalExpression.mul,
      BinaryRationalExpression.run, BinaryRationalFoldOp.applyBinary]

theorem pow_value [Fintype A] (blank : A) (t : RationalTapeArithmetic encoding) (n : ℕ) (p : X) :
    ((t.pow blank n).value p).value = (t.value p).value ^ n := by
  induction n with
  | zero =>
    change (binaryEncodeRational 1).value = _ ^ 0
    rw [binaryEncodeRational_exact, pow_zero]
  | succ n ih =>
    rw [pow, mul_value, BinaryRational.multiply_exact _ _ ((t.pow blank n).canonical p).2.2.1
      (t.canonical p).2.2.1, ih, pow_succ]

noncomputable def sumList [Fintype A] (blank : A) (xs : List (RationalTapeArithmetic encoding)) :
    RationalTapeArithmetic encoding :=
  xs.foldr (fun a b => a.add blank b) (constant 0)

noncomputable def sumFin [Fintype A] {n : ℕ} (blank : A) (xs : Fin n → RationalTapeArithmetic encoding) :
    RationalTapeArithmetic encoding :=
  sumList blank (List.ofFn xs)

theorem sumList_exact [Fintype A] (blank : A) (xs : List (RationalTapeArithmetic encoding)) (p : X) :
    (sumList blank xs).value p =
      (BinaryRationalExpression.sumList (xs.map (fun r => .word (r.value p)))).run.1 := by
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    change ((r.value p).add ((sumList blank rs).value p)).1 =
      ((r.value p).add (BinaryRationalExpression.sumList (rs.map (fun r => .word (r.value p)))).run.1).1
    rw [ih]

theorem sumList_value [Fintype A] (blank : A) (xs : List (RationalTapeArithmetic encoding)) (p : X) :
    ((sumList blank xs).value p).value = (xs.map (fun r => (r.value p).value)).sum := by
  induction xs with
  | nil => exact binaryEncodeRational_exact _
  | cons r rs ih =>
    change ((r.value p).add ((sumList blank rs).value p)).1.value = _
    rw [BinaryRational.add_exact _ _ (r.canonical p).2.2.1 ((sumList blank rs).canonical p).2.2.1, ih]
    rfl

theorem sumFin_value [Fintype A] {n : ℕ} (blank : A) (xs : Fin n → RationalTapeArithmetic encoding) (p : X) :
    ((sumFin blank xs).value p).value = ∑ i, ((xs i).value p).value := by
  simp only [sumFin, sumList_value, List.map_ofFn, List.sum_ofFn, Function.comp_def]

/-- The record for a finite collection of canonical operands. -/
def CanonicalTable (n : ℕ) := {a : Fin n → BinaryRational // ∀ i, (a i).Canonical}

def tableWord {n : ℕ} (a : CanonicalTable n) : List (Option RationalWordLetter) :=
  encodedRows binaryRationalWord (List.ofFn a.val)

noncomputable def tableRead {n : ℕ} (i : Fin n) :
    RationalTapeArithmetic (tableWord (n := n)) :=
  record Subtype.val (fun a => a.property) i

@[simp] theorem tableRead_value {n : ℕ} (i : Fin n) (a : CanonicalTable n) :
    (tableRead i).value a = a.val i := rfl

def tableResult {n : ℕ} (F : Fin n → RationalTapeArithmetic encoding) (a : X) : CanonicalTable n :=
  ⟨fun i => (F i).value a, fun i => (F i).canonical a⟩

/-- Write one fixed finite table of the program's outputs. -/
noncomputable def tableWrite [Fintype A] {n : ℕ} (blank : A)
    (F : Fin n → RationalTapeArithmetic encoding) :
    TM2ComputableInPolyTime encoding tableWord
      (tableResult F) := by
  let G := batch_polytime blank (List.ofFn F)
  refine {toTM2ComputableAux := G.toTM2ComputableAux, time := G.time, outputsFun := ?_}
  intro a
  simpa only [tableWord, tableResult, List.map_ofFn, Function.comp_def] using G.outputsFun a

theorem tableWord_length_le {n : ℕ} (a : CanonicalTable n) (w : ℕ)
    (h : ∀ i, RatFitsBits w (a.val i).value) :
    (tableWord a).length ≤ n*(2*w+2) := by
  unfold tableWord
  have H := encodedRows_length_le binaryRationalWord (List.ofFn a.val) (2*w+1)
    (fun q hq => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      obtain ⟨hm,hd⟩ := BinaryRational.fits_of_canonical (a.property i) (h i)
      simp only [binaryRationalWord, List.length_cons, List.length_append, List.length_map]
      omega)
  simpa only [List.length_ofFn, Nat.add_assoc, Nat.reduceAdd] using H

theorem tableRead_bits {n : ℕ} (a : CanonicalTable n) (i : Fin n) :
    RatFitsBits (tableWord a).length (a.val i).value := by
  have hmem : a.val i ∈ List.ofFn a.val := List.mem_ofFn.mpr ⟨i,rfl⟩
  have hlen : (binaryRationalWord (a.val i)).length ≤ (tableWord a).length := by
    change _ ≤ ((List.ofFn a.val).flatMap (fun x => (binaryRationalWord x).map some ++ [none])).length
    rw [List.length_flatMap]
    have H := List.le_sum_of_mem (List.mem_map_of_mem
      (f := fun x => ((binaryRationalWord x).map some ++ [none]).length) hmem)
    simp only [List.length_append, List.length_map, List.length_singleton] at H ⊢
    exact (Nat.le_succ _).trans H
  simp only [binaryRationalWord, List.length_cons, List.length_append, List.length_map] at hlen
  obtain ⟨hn,hd⟩ := BinaryRational.canonical_num_den (a.property i)
  rw [RatFitsBits,hn,hd]
  exact ⟨(binaryValueLE_lt_radix _).trans_le (Nat.pow_le_pow_right (by decide) (by omega)),
    (binaryValueLE_lt_radix _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))⟩

end RationalTapeArithmetic

end QMA1D
