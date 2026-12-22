import QMA1D.RationalXYZ
import QMA1D.BinaryRationalMultiplyMachine
import QMA1D.TuringMachineMapRows

/-!
# Open-chain XYZ ground energy

This file specifies the normalized XYZ-plus-fields promise problem from Part I
of AI-12. Its imports provide the Hamiltonian and the tape encoding primitives.
The circuit-to-chain proof is in `XYZPromiseReduction.lean`.
-/

namespace QMA1D.PromiseStatement

open Turing

/-- Disjoint yes and no sets on the encoded inputs to a decision problem. -/
structure PromiseProblem (α : Type) where
  yes : Set α
  no : Set α
  disjoint : Disjoint yes no

/-- A polynomial-time tape computation preserving both promise sets. -/
def PromiseProblem.PolyTimeReducible {α β A B : Type} (enc : α → List A) (enc' : β → List B)
    (P : PromiseProblem α) (Q : PromiseProblem β) : Prop :=
  ∃ f : α → β, Nonempty (TM2ComputableInPolyTime enc enc' f) ∧
    (∀ x ∈ P.yes, f x ∈ Q.yes) ∧ (∀ x ∈ P.no, f x ∈ Q.no)

/-- Binary rational records for the Hamiltonian and thresholds, and a unary
inverse-gap bound `k`. The two parts of the tape have disjoint alphabets. -/
abbrev OpenXYZInput := List BinaryRational × ℕ
abbrev OpenXYZLetter := Option RationalWordLetter ⊕ Unit

def encOpenXYZ (x : OpenXYZInput) : List OpenXYZLetter :=
  (encodedRows binaryRationalWord x.1).map Sum.inl ++ List.replicate x.2 (.inr ())

private theorem rationalWord_injective : Function.Injective binaryRationalWord := by
  rintro ⟨⟨sx,nx⟩,dx⟩ ⟨⟨sy,ny⟩,dy⟩ h
  simp only [binaryRationalWord,List.cons.injEq] at h
  obtain ⟨hSign,h⟩ := h
  have hs := Sum.inr.inj hSign
  subst sy
  change nx.map (Sum.inl ∘ Sum.inl) ++ dx.map (Sum.inl ∘ Sum.inr) =
    ny.map (Sum.inl ∘ Sum.inl) ++ dy.map (Sum.inl ∘ Sum.inr) at h
  rw [← List.map_map,← List.map_map,← List.map_append,
    ← List.map_map,← List.map_map,← List.map_append] at h
  have split := List.map_injective_iff.mpr Sum.inl_injective h
  have hn := congrArg (taggedLeft (β := Bool)) split
  have hd := congrArg (taggedRight (α := Bool)) split
  rw [taggedLeft_concat,taggedLeft_concat] at hn
  rw [taggedRight_concat,taggedRight_concat] at hd
  subst ny
  subst dy
  rfl

private theorem encodedRationals_split (rs : List BinaryRational) :
    (encodedRows binaryRationalWord rs).splitOnP Option.isNone =
      (rs.map (fun q => (binaryRationalWord q).map some)) ++ [[]] := by
  induction rs with
  | nil => rfl
  | cons q rs ih =>
    rw [show encodedRows binaryRationalWord (q::rs) =
      (binaryRationalWord q).map some ++ none :: encodedRows binaryRationalWord rs by
      simp only [encodedRows,List.flatMap_cons,List.append_assoc,List.singleton_append]]
    rw [List.splitOnP_append_cons_of_forall_mem (fun _ hx => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      rfl) none rfl,ih]
    rfl

theorem encOpenXYZ_injective : Function.Injective encOpenXYZ := by
  rintro ⟨xs,k⟩ ⟨ys,l⟩ h
  have left := congrArg (taggedLeft (β := Unit)) h
  have right := congrArg (taggedRight (α := Option RationalWordLetter)) h
  simp only [encOpenXYZ,← List.map_replicate (f := Sum.inr) (a := ()),
    taggedLeft_concat,taggedRight_concat] at left right
  have hk := congrArg List.length right
  simp only [List.length_replicate] at hk
  have hr := congrArg (List.splitOnP Option.isNone) left
  rw [encodedRationals_split,encodedRationals_split] at hr
  have hs : xs=ys := List.map_injective_iff.mpr
    ((List.map_injective_iff.mpr (Option.some_injective _)).comp rationalWord_injective)
    (List.append_cancel_right hr)
  exact Prod.ext hs hk

/-- Injective finite-alphabet encoding used by the reduction theorem. -/
def encOpenXYZEmbedding : OpenXYZInput ↪ List OpenXYZLetter := ⟨encOpenXYZ,encOpenXYZ_injective⟩

/-- The eight tape symbols encoded as two pairs of bits. The fourth bit is
padding so that the binary translation uses two fixed-width tape passes. -/
def letterBitPairs : OpenXYZLetter → (Bool × Bool) × (Bool × Bool)
  | .inl (some (.inl (.inl b))) => ((false,false),(b,false))
  | .inl (some (.inl (.inr b))) => ((false,true),(b,false))
  | .inl (some (.inr b)) => ((true,false),(b,false))
  | .inl none => ((true,true),(false,false))
  | .inr () => ((true,true),(true,false))

private theorem letterBitPairs_inj : Function.Injective letterBitPairs := by
  intro x y
  fin_cases x <;> fin_cases y <;> decide

def xyzBitPairs (xs : List OpenXYZLetter) : List (Bool × Bool) :=
  xs.flatMap fun x => [(letterBitPairs x).1,(letterBitPairs x).2]

def xyzPairBits (xs : List (Bool × Bool)) : List Bool :=
  xs.flatMap fun x => [x.1,x.2]

private theorem flatMapPair_inj {α β : Type} {f : α → β × β} (hf : Function.Injective f) :
    Function.Injective (fun xs : List α => xs.flatMap fun x => [(f x).1,(f x).2]) := by
  intro xs
  induction xs with
  | nil =>
    intro ys h
    cases ys with
    | nil => rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    intro ys h
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.cons.injEq] at h
      rw [hf (Prod.ext h.1 h.2.1),ih h.2.2]

/-- Binary embedding of the XYZ instance, including its unary gap suffix. -/
def encOpenXYZBits : OpenXYZInput ↪ List Bool :=
  ⟨fun x => xyzPairBits (xyzBitPairs (encOpenXYZ x)),
    (flatMapPair_inj (f := id) Function.injective_id).comp
      ((flatMapPair_inj letterBitPairs_inj).comp encOpenXYZ_injective)⟩

theorem encOpenXYZBits_length (x : OpenXYZInput) :
    (encOpenXYZBits x).length = 4*(encOpenXYZ x).length := by
  have h (xs : List OpenXYZLetter) : (xyzPairBits (xyzBitPairs xs)).length = 4*xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      simp only [xyzBitPairs,List.flatMap_cons,xyzPairBits,List.length_cons,List.cons_append,List.nil_append] at *
      omega
  exact h _

private def readXYZLetter : Bool → Bool → Bool → OpenXYZLetter
  | false,false,b => .inl (some (.inl (.inl b)))
  | false,true,b => .inl (some (.inl (.inr b)))
  | true,false,b => .inl (some (.inr b))
  | true,true,false => .inl none
  | true,true,true => .inr ()

private def readXYZTape : List Bool → List OpenXYZLetter
  | a::b::c::_::xs => readXYZLetter a b c :: readXYZTape xs
  | _ => []

private theorem readXYZTape_exact (xs : List OpenXYZLetter) :
    readXYZTape (xyzPairBits (xyzBitPairs xs)) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [xyzBitPairs,List.flatMap_cons,xyzPairBits,List.flatMap_append]
    change readXYZTape ((xyzPairBits [(letterBitPairs a).1,(letterBitPairs a).2]) ++
      xyzPairBits (xyzBitPairs xs)) = _
    fin_cases a <;> (change _ :: readXYZTape (xyzPairBits (xyzBitPairs xs)) = _; rw [ih] <;> rfl)

private def xyzNumeratorBit : Option RationalWordLetter → Option Bool
  | some (.inl (.inl b)) => some b
  | _ => none

private def xyzDenominatorBit : Option RationalWordLetter → Option Bool
  | some (.inl (.inr b)) => some b
  | _ => none

private def readXYZRational (xs : List (Option RationalWordLetter)) : BinaryRational :=
  let negative := match xs.head? with
    | some (some (.inr b)) => b
    | _ => false
  ⟨⟨negative,xs.filterMap xyzNumeratorBit⟩,xs.filterMap xyzDenominatorBit⟩

private theorem readXYZRational_exact (r : BinaryRational) :
    readXYZRational ((binaryRationalWord r).map some) = r := by
  obtain ⟨⟨s,n⟩,d⟩ := r
  simp only [readXYZRational,binaryRationalWord,List.map_cons,List.map_append,List.map_map,List.head?_cons,
    List.filterMap_cons,List.filterMap_append,List.filterMap_map,Function.comp_def,xyzNumeratorBit,xyzDenominatorBit,
    List.filterMap_none,List.filterMap_some,List.nil_append,List.append_nil]

/-- Decode binary cells back into their rational records and unary gap count.
This is total, including on words outside the encoding's image. -/
def decodeOpenXYZBits (bs : List Bool) : OpenXYZInput :=
  let w := readXYZTape bs
  (((taggedLeft w).splitOnP Option.isNone).dropLast.map readXYZRational,(taggedRight w).length)

theorem decodeOpenXYZBits_exact (x : OpenXYZInput) : decodeOpenXYZBits (encOpenXYZBits x) = x := by
  obtain ⟨rs,k⟩ := x
  change decodeOpenXYZBits (xyzPairBits (xyzBitPairs (encOpenXYZ (rs,k)))) = _
  unfold decodeOpenXYZBits
  rw [readXYZTape_exact]
  simp only [encOpenXYZ,← List.map_replicate (f := Sum.inr) (a := ()),
    taggedLeft_concat,taggedRight_concat,List.length_replicate,encodedRationals_split,
    List.dropLast_append_of_ne_nil (by decide : ([[]] : List (List (Option RationalWordLetter)))≠[]),
    List.dropLast_singleton,List.append_nil,List.map_map]
  apply congrArg (fun xs => (xs,k))
  calc
    _ = rs.map id := List.map_congr_left fun r _ => readXYZRational_exact r
    _ = _ := List.map_id _

private def axes : Fin 3 → PauliAxis := ![.X,.Y,.Z]

private def axisValues {n : ℕ} (f : Fin n → PauliAxis → ℚ) : List ℚ :=
  (List.ofFn fun i : Fin n => List.ofFn fun j : Fin 3 => f i (axes j)).flatten

/-- Values in tape order. The scalar is followed by the exchange coefficients,
the field coefficients, and the lower and upper thresholds. Each bond and
site has three records in X, Y, Z order. -/
def xyzValues {n : ℕ} (H : RationalXYZChain n) (a b : ℚ) : List ℚ :=
  H.scalar :: ((axisValues H.exchange ++ axisValues H.field) ++ [a,b])

theorem xyzValues_mapCoefficients {n : ℕ} (H : RationalXYZChain n) (a b A B : ℚ)
    (f : ℚ → ℚ) :
    f H.scalar :: (((xyzValues H a b).tail.take ((xyzValues H a b).length-3)).map f ++ [A,B]) =
      xyzValues ⟨f H.scalar,fun e axis => f (H.exchange e axis),fun i axis => f (H.field i axis)⟩ A B := by
  have hAxis {k : ℕ} (v : Fin k → PauliAxis → ℚ) :
      (axisValues v).map f = axisValues (fun i a => f (v i a)) := by
    simp [axisValues,List.map_flatten,List.map_ofFn,Function.comp_def]
  let pre := axisValues H.exchange ++ axisValues H.field
  have he : (pre++[a,b]).length+1-3=pre.length := by simp
  change f H.scalar :: (((pre++[a,b]).take ((pre++[a,b]).length+1-3)).map f ++ [A,B]) = _
  rw [he,List.take_append_length]
  simp only [pre,List.map_append,hAxis,xyzValues]

/-- The open-chain Hamiltonian with nearest-neighbor matching-axis
interactions and single-qubit fields. -/
noncomputable def xyzHam {n : ℕ} (H : RationalXYZChain n) := H.interpret.toMatrix

/-- All syntactic and numerical conditions on a promised XYZ instance. -/
def OpenXYZValid (x : OpenXYZInput) {n : ℕ} (H : RationalXYZChain n) (a b : ℚ) : Prop :=
  0 < n ∧ x.1.map BinaryRational.value = xyzValues H a b ∧
  (∀ q ∈ xyzValues H a b, ∃ (m : ℤ) (p : ℕ), q = (m : ℚ) / 2^p) ∧
  H.scalar = 0 ∧ (∀ e j, |(H.exchange e j : ℝ)| ≤ 1) ∧
  (∀ i j, |(H.field i j : ℝ)| ≤ 1) ∧ 0 < x.2 ∧ 1 / (x.2 : ℚ) ≤ b - a

theorem OpenXYZValid.gap_from_tape_length {x : OpenXYZInput} {n : ℕ}
    {H : RationalXYZChain n} {a b : ℚ} (h : OpenXYZValid x H a b) :
    1 / ((encOpenXYZ x).length : ℚ) ≤ b-a := by
  obtain ⟨_,_,_,_,_,_,hk,hg⟩ := h
  have hlen : x.2 ≤ (encOpenXYZ x).length := by simp [encOpenXYZ]
  exact (one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast hlen)).trans hg

private theorem axisValues_ofFn {n : ℕ} (f : Fin n → PauliAxis → ℚ) :
    axisValues f = List.ofFn (fun k : Fin (n * 3) =>
      f (finProdFinEquiv.symm k).1 (axes (finProdFinEquiv.symm k).2)) := by
  rw [List.ofFn_mul]
  unfold axisValues
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have h : finProdFinEquiv (i,j) = (⟨i.val * 3 + j.val, by omega⟩ : Fin (n * 3)) := by
    apply Fin.ext
    change j.val + 3*i.val = i.val*3 + j.val
    omega
  rw [← h,finProdFinEquiv.symm_apply_apply]

private theorem axisValues_length {n : ℕ} (f : Fin n → PauliAxis → ℚ) :
    (axisValues f).length = n * 3 := by
  rw [axisValues_ofFn,List.length_ofFn]

private theorem axisValues_inj {n : ℕ} {f g : Fin n → PauliAxis → ℚ} (h : axisValues f = axisValues g) : f=g := by
  rw [axisValues_ofFn,axisValues_ofFn] at h
  have h' := List.ofFn_injective h
  funext i a
  have get (j : Fin 3) : f i (axes j) = g i (axes j) := by
    simpa only [finProdFinEquiv.symm_apply_apply] using congrFun h' (finProdFinEquiv (i,j))
  cases a
  · exact get 0
  · exact get 1
  · exact get 2

theorem xyzValues_length {n : ℕ} (H : RationalXYZChain n) (hn : 0<n) (a b : ℚ) :
    (xyzValues H a b).length = 6*n := by
  simp only [xyzValues,List.length_cons,List.length_append,axisValues_length,List.length_nil]
  omega

theorem xyzValues_coefficients {n : ℕ} (H : RationalXYZChain n) (a b : ℚ) :
    H.scalar ∈ xyzValues H a b ∧
    (∀ i j, H.exchange i j ∈ xyzValues H a b) ∧ (∀ i j, H.field i j ∈ xyzValues H a b) := by
  have axis_mem {m : ℕ} (f : Fin m → PauliAxis → ℚ) (i : Fin m) (j : Fin 3) :
      f i (axes j) ∈ axisValues f := by
    rw [axisValues_ofFn]
    exact List.mem_ofFn.mpr ⟨finProdFinEquiv (i,j),by rw [finProdFinEquiv.symm_apply_apply]⟩
  have axis_mem' {m : ℕ} (f : Fin m → PauliAxis → ℚ) (i : Fin m) (j : PauliAxis) :
      f i j ∈ axisValues f := by
    cases j
    · exact axis_mem f i 0
    · exact axis_mem f i 1
    · exact axis_mem f i 2
  exact ⟨List.mem_cons_self ..,
    fun i j => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (axis_mem' _ i j))),
    fun i j => List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (axis_mem' _ i j)))⟩

def axisNumber : PauliAxis → Fin 3
  | .X => 0
  | .Y => 1
  | .Z => 2

private def readAxis {n : ℕ} (xs : List ℚ) (i : Fin n) (a : PauliAxis) : ℚ :=
  xs.getD ((finProdFinEquiv (i,axisNumber a)).val) 0

private theorem readAxis_exact {n : ℕ} (f : Fin n → PauliAxis → ℚ) (i : Fin n) (a : PauliAxis) :
    readAxis (axisValues f) i a = f i a := by
  unfold readAxis
  rw [axisValues_ofFn]
  have hi : (finProdFinEquiv (i,axisNumber a) : Fin (n*3)).val <
      (List.ofFn fun k : Fin (n*3) => f (finProdFinEquiv.symm k).1 (axes (finProdFinEquiv.symm k).2)).length := by
    rw [List.length_ofFn]
    exact (finProdFinEquiv (i,axisNumber a) : Fin (n*3)).isLt
  rw [List.getD_eq_getElem _ _ hi,List.getElem_ofFn]
  change f (finProdFinEquiv.symm (finProdFinEquiv (i,axisNumber a))).1
    (axes (finProdFinEquiv.symm (finProdFinEquiv (i,axisNumber a))).2) = f i a
  rw [finProdFinEquiv.symm_apply_apply]
  cases a <;> rfl

/-- The exchange coefficient at its original binary-tape record index. -/
theorem xyzValues_exchange_at {n : ℕ} (H : RationalXYZChain n) (a b : ℚ)
    (i : Fin (n-1)) (axis : PauliAxis) :
    (xyzValues H a b).getD (1+3*i.val+(axisNumber axis).val) 0 = H.exchange i axis := by
  have hi : 3*i.val+(axisNumber axis).val<(axisValues H.exchange).length := by
    rw [axisValues_length]
    have := i.isLt
    have := (axisNumber axis).isLt
    omega
  rw [show 1+3*i.val+(axisNumber axis).val=(3*i.val+(axisNumber axis).val)+1 by omega]
  unfold xyzValues
  rw [List.getD_cons_succ,List.append_assoc,List.getD_append _ _ _ _ hi]
  have he : 3*i.val+(axisNumber axis).val=(finProdFinEquiv (i,axisNumber axis) : Fin ((n-1)*3)).val := by
    change 3*i.val+(axisNumber axis).val=(axisNumber axis).val+3*i.val
    omega
  rw [he]
  exact readAxis_exact H.exchange i axis

/-- The field coefficient at its original binary-tape record index. -/
theorem xyzValues_field_at {n : ℕ} (H : RationalXYZChain n) (a b : ℚ)
    (i : Fin n) (axis : PauliAxis) :
    (xyzValues H a b).getD (1+3*(n-1)+3*i.val+(axisNumber axis).val) 0 = H.field i axis := by
  have hi : 3*i.val+(axisNumber axis).val<(axisValues H.field).length := by
    rw [axisValues_length]
    have := i.isLt
    have := (axisNumber axis).isLt
    omega
  rw [show 1+3*(n-1)+3*i.val+(axisNumber axis).val=(3*(n-1)+3*i.val+(axisNumber axis).val)+1 by omega]
  unfold xyzValues
  rw [List.getD_cons_succ,List.append_assoc,List.getD_append_right _ _ _ _ (by rw [axisValues_length]; omega)]
  rw [show 3*(n-1)+3*i.val+(axisNumber axis).val-(axisValues H.exchange).length = 3*i.val+(axisNumber axis).val by
    rw [axisValues_length]; omega]
  rw [List.getD_append _ _ _ _ hi]
  have he : 3*i.val+(axisNumber axis).val=(finProdFinEquiv (i,axisNumber axis) : Fin (n*3)).val := by
    change 3*i.val+(axisNumber axis).val=(axisNumber axis).val+3*i.val
    omega
  rw [he]
  exact readAxis_exact H.field i axis

/-- The normalized XYZ chain and the two thresholds decoded from the records. -/
structure DecodedXYZ where
  sites : ℕ
  chain : RationalXYZChain sites
  lower : ℚ
  upper : ℚ

private def decodeXYZValues (rs : List ℚ) : DecodedXYZ :=
  let n := rs.length / 6
  let e := (n-1)*3
  let u := n*3
  let tail := rs.drop 1
  let fields := tail.drop e
  let thresholds := fields.drop u
  ⟨n,⟨rs.getD 0 0,readAxis (tail.take e),readAxis (fields.take u)⟩,
    thresholds.getD 0 0,thresholds.getD 1 0⟩

/-- A total decoder on the record input, whose output agrees with every
valid interpretation of that input. -/
def decodeOpenXYZ (x : OpenXYZInput) : DecodedXYZ :=
  decodeXYZValues (x.1.map BinaryRational.value)

theorem decodeOpenXYZ_exact {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) : decodeOpenXYZ x = ⟨n,H,a,b⟩ := by
  unfold decodeOpenXYZ
  rw [h.2.1]
  unfold decodeXYZValues
  have hn : (6*n)/6=n := by omega
  rw [xyzValues_length H h.1,hn]
  have eL := axisValues_length H.exchange
  have fL := axisValues_length H.field
  have he : ((axisValues H.exchange ++ axisValues H.field) ++ [a,b]).take ((n-1)*3) =
      axisValues H.exchange := by rw [← eL,List.append_assoc,List.take_append_length]
  have hf : ((axisValues H.exchange ++ axisValues H.field) ++ [a,b]).drop ((n-1)*3) =
      axisValues H.field ++ [a,b] := by rw [← eL,List.append_assoc,List.drop_append_length]
  change DecodedXYZ.mk n
      ⟨H.scalar,readAxis (((axisValues H.exchange ++ axisValues H.field) ++ [a,b]).take ((n-1)*3)),
        readAxis ((((axisValues H.exchange ++ axisValues H.field) ++ [a,b]).drop ((n-1)*3)).take (n*3))⟩
      (((((axisValues H.exchange ++ axisValues H.field) ++ [a,b]).drop ((n-1)*3)).drop (n*3)).getD 0 0)
      (((((axisValues H.exchange ++ axisValues H.field) ++ [a,b]).drop ((n-1)*3)).drop (n*3)).getD 1 0) =
      ⟨n,H,a,b⟩
  rw [he,hf,← fL,List.take_append_length,List.drop_append_length]
  simp only [show readAxis (axisValues H.exchange) = H.exchange from funext fun i => funext (readAxis_exact H.exchange i),
    show readAxis (axisValues H.field) = H.field from funext fun i => funext (readAxis_exact H.field i)]
  cases H
  rfl

theorem xyzValues_sites_eq {n m : ℕ} {H : RationalXYZChain n} {G : RationalXYZChain m}
    (hn : 0<n) (hm : 0<m) {a b c d : ℚ} (h : xyzValues H a b = xyzValues G c d) : n=m := by
  have hh := congrArg List.length h
  simp only [xyzValues,List.length_cons,List.length_append,axisValues_length,List.length_nil] at hh
  omega

theorem xyzValues_inj {n : ℕ} {H G : RationalXYZChain n} {a b c d : ℚ}
    (h : xyzValues H a b = xyzValues G c d) : H=G ∧ a=c ∧ b=d := by
  have ⟨hs,h⟩ := List.cons.inj h
  obtain ⟨hc,ht⟩ := List.append_inj' h (show [a,b].length=[c,d].length from rfl)
  obtain ⟨he,hf⟩ := List.append_inj hc (by rw [axisValues_length,axisValues_length])
  have he' := axisValues_inj he
  have hf' := axisValues_inj hf
  have ⟨ha,hb⟩ := List.cons.inj ht
  refine ⟨?_,ha,(List.cons.inj hb).1⟩
  cases H
  cases G
  cases hs
  cases he'
  cases hf'
  rfl

/-- On a nonempty open qubit chain, YES means `Emin H ≤ a` and NO means
`b ≤ Emin H`, with dyadic data and `b - a ≥ 1/k`. The unary encoding
of `k` makes the gap at least inverse-linear in the tape length. -/
noncomputable def openXYZ : PromiseProblem OpenXYZInput where
  yes := {x | ∃ (n : ℕ) (H : RationalXYZChain n) (a b : ℚ), OpenXYZValid x H a b ∧ Emin (xyzHam H) ≤ (a : ℝ)}
  no := {x | ∃ (n : ℕ) (H : RationalXYZChain n) (a b : ℚ), OpenXYZValid x H a b ∧ (b : ℝ) ≤ Emin (xyzHam H)}
  disjoint := by
    rw [Set.disjoint_left]
    rintro x ⟨n,H,a,b,hY,hy⟩ ⟨m,G,c,d,hN,hn⟩
    have hs := xyzValues_sites_eq hY.1 hN.1 (hY.2.1.symm.trans hN.2.1)
    subst m
    obtain ⟨rfl,rfl,rfl⟩ := xyzValues_inj (hY.2.1.symm.trans hN.2.1)
    obtain ⟨_,_,_,_,_,_,hk,hg⟩ := hY
    have hab : a < b := sub_pos.mp (lt_of_lt_of_le (by positivity) hg)
    exact (not_le_of_gt (Rat.cast_lt.mpr hab)) (hn.trans hy)

end QMA1D.PromiseStatement
