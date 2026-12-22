import QMA1D.CslibHardness
import QMA1D.TuringMachineAdjacentRecords

/-! The length-budgeted, rational open XYZ promise for Part I. -/

namespace QMA1D.Part1

open PromiseStatement
open Cslib.Complexity Cslib.Quantum Turing Turing.MultiTapeTM
open scoped Polynomial

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- In tape order, list the XYZ bond triples, field triples, then the two
thresholds. Each record holds a signed binary numerator and a binary denominator. -/
abbrev XYZInput := List BinaryRational

/-- The record framing is the binary framing from Part I, with no scalar
record or unary gap suffix. -/
def encXYZ : XYZInput ↪ List Bool :=
  (⟨fun xs => (xs,0), fun _ _ h => congrArg Prod.fst h⟩ : XYZInput ↪ OpenXYZInput).trans encOpenXYZBits

/-- The polynomial is fixed for the promise problem, and its bounds are
evaluated at the number of sites. -/
def Valid (p : ℕ[X]) (xs : XYZInput) {n : ℕ} (H : RationalXYZChain n) (a b : ℚ) : Prop :=
  0 < n ∧ 0 :: xs.map BinaryRational.value = xyzValues H a b ∧
  (∀ q ∈ xs, 0 < binaryValueLE q.denominator) ∧
  (encXYZ xs).length ≤ p.eval n ∧
  (∀ e axis, |H.exchange e axis| ≤ ((p.eval n : ℕ) : ℚ)) ∧
  (∀ i axis, |H.field i axis| ≤ ((p.eval n : ℕ) : ℚ)) ∧
  0 < p.eval n ∧ 1/((p.eval n : ℕ) : ℚ) ≤ b-a

noncomputable def openXYZ (p : ℕ[X]) : Cslib.Complexity.PromiseProblem XYZInput where
  yes := {xs | ∃ (n : ℕ) (H : RationalXYZChain n) (a b : ℚ), Valid p xs H a b ∧ Emin (xyzHam H) ≤ (a : ℝ)}
  no := {xs | ∃ (n : ℕ) (H : RationalXYZChain n) (a b : ℚ), Valid p xs H a b ∧ (b : ℝ) ≤ Emin (xyzHam H)}
  disjoint := by
    rw [Set.disjoint_left]
    rintro xs ⟨n,H,a,b,hY,hy⟩ ⟨m,G,c,d,hN,hn⟩
    have hn' := xyzValues_sites_eq hY.1 hN.1 (hY.2.1.symm.trans hN.2.1)
    subst m
    obtain ⟨rfl,rfl,rfl⟩ := xyzValues_inj (hY.2.1.symm.trans hN.2.1)
    have hp : (0 : ℚ) < (p.eval n : ℕ) := by exact_mod_cast hY.2.2.2.2.2.2.1
    have hg : 0 < b-a := (one_div_pos.mpr hp).trans_le hY.2.2.2.2.2.2.2
    exact (not_le_of_gt (Rat.cast_lt.mpr (sub_pos.mp hg))) (hn.trans hy)

def IsPromiseQMAComplete (P : Cslib.Complexity.PromiseProblem XYZInput) : Prop :=
  P ∈ PromiseQMA (fun _ => 2/3) (fun _ => 1/3) encXYZ ∧
  ∀ {α : Type} (enc : α ↪ List Bool) (R : Cslib.Complexity.PromiseProblem α),
    R ∈ PromiseQMA (fun _ => 2/3) (fun _ => 1/3) enc →
    Cslib.Complexity.PromiseProblem.PolyTimeReducible enc encXYZ R P

/-- The completeness clause of the main result for every sufficiently
large fixed chain-length budget. -/
def OpenXYZCompleteness : Prop :=
  ∃ (p₀ : ℕ[X]), ∀ (p : ℕ[X]), (∀ n : ℕ, 1 ≤ n → p₀.eval n ≤ p.eval n) →
    IsPromiseQMAComplete (openXYZ p)

private theorem zipWithDefaults_length {α β : Type} (a : α) (b : β) (xs : List α) (ys : List β) :
    (zipWithDefaults a b xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => simp [zipWithDefaults]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipWithDefaults]
    | cons y ys => simp [zipWithDefaults, ih, Nat.succ_max_succ]

private theorem circuitPairTape_length_le {w : ℕ} (hw : 2 ≤ w) (g : List (CircuitPairInstruction w)) :
    (circuitPairTape g).length ≤ 2*w*g.length := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    have hMax : max a.left.val a.right.val < w := max_lt a.left.isLt a.right.isLt
    simp only [circuitPairTape, encodedRows, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, List.length_nil, circuitPairWord, List.length_reverse,
      zipWithDefaults_length, List.length_replicate, Nat.mul_succ] at ih ⊢
    omega

private theorem routeCircuit_length_ge {w : ℕ} (g : List (CircuitPairInstruction w)) :
    g.length ≤ (routeCircuit g).length := by
  induction g with
  | nil => rfl
  | cons a g ih =>
    have hpos : 1 ≤ a.route.length := by
      unfold CircuitPairInstruction.route
      split
      · rw [routeCircuitPair, routeCircuitPairAux_length]
        omega
      · simp only [List.length_append, routeCircuitPair, routeCircuitPairAux_length]
        omega
    simp only [routeCircuit,List.flatMap_cons,List.length_append,List.length_cons]
    change g.length+1 ≤ a.route.length+(routeCircuit g).length
    omega

private theorem inputLength_le_chainLength (p : RawHNNHardnessInput) :
    (rawHNNHardnessTape p).length ≤ nPath (rawHNNPhysicalLength p) := by
  let w := p.circuit.width
  let g := p.circuit.gates
  have hg : (circuitPairTape g).length ≤ 2*w*g.length := circuitPairTape_length_le p.circuit.widthValid g
  have hr : g.length ≤ (routeCircuitWithWork g).1.length := by
    rw [(routeCircuitWithWork_spec g).1]
    exact routeCircuit_length_ge g
  have hAnc : p.ancillas ≤ w := p.ancillasValid
  have hL : 2 ≤ rawHNNPhysicalLength p := (rawHNNPartISetupInput p).lengthValid
  have ht : (rawHNNHardnessTape p).length = p.ancillas+w+(circuitPairTape g).length := by
    simp [rawHNNHardnessTape, hnnPairScheduleEncoding, unaryRationalWord, w, g, Nat.add_assoc]
  have hc : w+w+2*w*g.length ≤ rawHNNPhysicalLength p := by
    change w+w+2*w*g.length ≤ 2*w*((routeCircuitWithWork g).1.length+1)
    rw [Nat.mul_succ]
    have := Nat.mul_le_mul_left (2*w) hr
    omega
  rw [ht]
  exact (by omega : p.ancillas+w+(circuitPairTape g).length ≤ rawHNNPhysicalLength p).trans
    (by rw [nPath_eq _ (by omega)]; omega)

private noncomputable def emitXYZ (params : PartIRationalParameters) (p : RawHNNHardnessInput) : XYZInput :=
  (rawPartIDyadicXYZOutputRecords params p).tail

private noncomputable def tailRationalRecords :
    TM2ComputableInPolyTime (encodedRows binaryRationalWord) (encodedRows binaryRationalWord)
      (List.tail : XYZInput → XYZInput) := by
  let M := tailRecords_polytime (A := RationalWordLetter)
  refine {toTM2ComputableAux := M.toTM2ComputableAux, time := M.time, outputsFun := ?_}
  intro xs
  have ht : (xs.map binaryRationalWord).tail = xs.tail.map binaryRationalWord := by cases xs <;> rfl
  simpa only [encodedRows, List.flatMap_map, Function.comp_def, ht, id] using M.outputsFun (xs.map binaryRationalWord)

private noncomputable def encodeXYZRecords :
    TM2ComputableInPolyTime (encodedRows binaryRationalWord) encXYZ (id : XYZInput → XYZInput) := by
  let I := wordFilterMap_polytime (some : Option RationalWordLetter → Option (Option RationalWordLetter)) none
  let R : TM2ComputableInPolyTime (encodedRows binaryRationalWord) (encodedRows binaryRationalWord)
      (id : XYZInput → XYZInput) :=
    {toTM2ComputableAux := I.toTM2ComputableAux, time := I.time,
      outputsFun := by
        intro xs
        simpa [id] using I.outputsFun (encodedRows binaryRationalWord xs)}
  let A := machineMapOutputLetters_polytime R (Sum.inl : Option RationalWordLetter → OpenXYZLetter) none (.inl none)
  let T : TM2ComputableInPolyTime (encodedRows binaryRationalWord) encOpenXYZ (fun xs : XYZInput => (xs,0)) := by
    refine {toTM2ComputableAux := A.toTM2ComputableAux, time := A.time, outputsFun := ?_}
    intro xs
    simpa only [encOpenXYZ, List.replicate_zero, List.append_nil,id] using A.outputsFun xs
  let B : TM2ComputableInPolyTime (encodedRows binaryRationalWord) encOpenXYZBits
      (fun xs : XYZInput => (xs,0)) :=
    machineComposition_polytime T xyzBits_polytime (Sum.inl none)
  refine {toTM2ComputableAux := B.toTM2ComputableAux, time := B.time, outputsFun := ?_}
  intro xs
  exact B.outputsFun xs

attribute [local irreducible] encodeXYZRecords tailRationalRecords rawPartIDyadicXYZOutput_polytime

private noncomputable def emitXYZ_machine (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape encXYZ (emitXYZ params) := by
  let F : TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows binaryRationalWord) (emitXYZ params) :=
    machineComposition_polytime (rawPartIDyadicXYZOutput_polytime params) tailRationalRecords none
  exact machineComposition_polytime (f := emitXYZ params) (g := id) F encodeXYZRecords none

private theorem emitXYZ_polytime (params : PartIRationalParameters) :
    ComputableInPolyTime (emitXYZ params) encCircuitVerification encXYZ := by
  let M := (emitXYZ_machine params).restrictAlphabet
  let : ∀ k, Finite (M.tm.Γ k) := (emitXYZ_machine params).restrictAlphabet_finite
  have G := M.computableInPolyTime_encList (encA := encFinite _) (encB := encFinEnum Bool)
    rawHNNHardnessTape_injective encXYZ.injective
  obtain ⟨_,hbits⟩ := trans_encList_polyTime encXYZ (encFinEnum Bool)
  exact hbits.comp G

/-- The generated decision tape has polynomial length and inverse gap in
the number of output sites, with all coefficients of magnitude at most one. -/
theorem openXYZ_hard :
    ∃ (p₀ : ℕ[X]), ∀ (p : ℕ[X]), (∀ n : ℕ, 1 ≤ n → p₀.eval n ≤ p.eval n) →
    ∀ {α : Type} (enc : α ↪ List Bool) (P : Cslib.Complexity.PromiseProblem α),
      P ∈ PromiseQMA (fun _ => 2/3) (fun _ => 1/3) enc →
      Cslib.Complexity.PromiseProblem.PolyTimeReducible enc encXYZ P (openXYZ p) := by
  obtain ⟨params,c,d,hc,_,H⟩ := rawPartIDyadicHardness
  let C := ⌈1/c⌉₊
  let M := emitXYZ_machine params
  let size : ℕ[X] := Polynomial.X + Polynomial.C (machinePushBound M.tm)*M.time
  let budget : ℕ[X] := size + Polynomial.C C*Polynomial.X^d + 1
  refine ⟨budget,?_⟩
  intro p hp α enc P hP
  have valid (x : RawHNNHardnessInput) :
      let n := nPath (rawHNNPhysicalLength x)
      let H₀ := rawPartIOutputXYZ params true x
      let a := ((rawPartIDyadicThreshold params false).value x).value
      let b := ((rawPartIDyadicThreshold params true).value x).value
      Valid p (emitXYZ params x) H₀ a b := by
    intro n H₀ a b
    obtain ⟨hr,_,hscalar,hJ,hF,_,_,hGap⟩ := H x
    have hn : 0 < n := by
      dsimp only [n]
      have h := (rawHNNPartISetupInput x).lengthValid
      rw [nPath_eq _ (by change 2 ≤ rawHNNPhysicalLength x at h; omega)]
      change 2 ≤ rawHNNPhysicalLength x at h
      omega
    have ht : (rawHNNHardnessTape x).length ≤ n := inputLength_le_chainLength x
    have hP₀ : budget.eval n ≤ p.eval n := hp n (by omega)
    have hb : budget.eval n = size.eval n+C*n^d+1 := by simp [budget]
    have hOne : 1 ≤ p.eval n := by omega
    have hn' : 0 < (n : ℚ) := by exact_mod_cast hn
    have hC : 1/c ≤ (C : ℚ) := Nat.le_ceil _
    have hGap' : c/(n : ℚ)^d ≤ b-a := by
      have ht₀ : 0 < (rawHNNHardnessTape x).length := by
        have h := rawPartIPhysicalLength_le_input x
        have hl := (rawHNNPartISetupInput x).lengthValid
        change 2 ≤ rawHNNPhysicalLength x at hl
        by_contra! hzero
        simp [Nat.eq_zero_of_le_zero hzero] at h
        omega
      exact (div_le_div_of_nonneg_left hc.le (pow_pos (by exact_mod_cast ht₀) _)
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast ht) d)).trans hGap
    have hPos : 0 < p.eval n := by omega
    have hSize : size.eval n ≤ p.eval n := by omega
    refine ⟨hn,?_,?_,?_,?_,?_,hPos,?_⟩
    · have hVals : (rawPartIDyadicXYZOutputRecords params x).map BinaryRational.value = xyzValues H₀ a b := hr
      have hHead : H₀.scalar = 0 := hscalar
      have ht' : (rawPartIDyadicXYZOutputRecords params x).tail.map BinaryRational.value =
          ((rawPartIDyadicXYZOutputRecords params x).map BinaryRational.value).tail := by
        cases rawPartIDyadicXYZOutputRecords params x <;> rfl
      rw [emitXYZ,ht',hVals]
      simp only [xyzValues,List.tail_cons,hHead]
    · intro q hq
      have hMem := List.mem_of_mem_tail hq
      exact (rawPartIXYZRecordsWithThresholds_canonical params true
        (rawPartIDyadicThreshold params false) (rawPartIDyadicThreshold params true) x q hMem).2.2.1
    · exact (machineOutputLength_polytime M x).trans ((polynomialNat_eval_mono size ht).trans hSize)
    · intro e axis
      exact ((show |H₀.exchange e axis| ≤ 1 by exact_mod_cast hJ e axis)).trans
        (by exact_mod_cast hOne)
    · intro i axis
      exact ((show |H₀.field i axis| ≤ 1 by exact_mod_cast hF i axis)).trans
        (by exact_mod_cast hOne)
    · refine (show 1/((p.eval n : ℕ) : ℚ) ≤ c/(n : ℚ)^d from ?_).trans hGap'
      rw [div_le_div_iff₀ (by exact_mod_cast (show 0 < p.eval n by omega)) (pow_pos hn' _),one_mul]
      have h₁ : 1 ≤ (C : ℚ)*c := (div_le_iff₀ hc).mp hC
      calc
        (n : ℚ)^d ≤ ((C : ℚ)*c)*(n : ℚ)^d := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (n : ℚ)^d)
        _ = c*((C : ℚ)*(n : ℚ)^d) := by ring
        _ ≤ c*((p.eval n : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left (by exact_mod_cast (show C*n^d ≤ p.eval n by omega)) hc.le
  obtain ⟨V,hV⟩ := hP
  have hb : ComputableInPolyTime enc enc encBits := ComputableInPolyTime.of_eq fun _ => rfl
  refine ⟨emitXYZ params ∘ cslibVerifierCircuitInput V ∘ enc,
    (emitXYZ_polytime params).comp ((cslibVerifierCircuitInput_polytime V).comp hb),?_,?_⟩
  · intro x hx
    let q := cslibVerifierCircuitInput V (enc x)
    exact ⟨_,_,_,_,valid q,(H q).2.2.2.2.2.1
      ((cslibVerifierCircuitInput_promises V (enc x)).1 ((hV x).1 hx))⟩
  · intro x hx
    let q := cslibVerifierCircuitInput V (enc x)
    exact ⟨_,_,_,_,valid q,(H q).2.2.2.2.2.2.1
      ((cslibVerifierCircuitInput_promises V (enc x)).2 ((hV x).2 hx))⟩

end QMA1D.Part1
