import CslibFrontier.Computability.Circuit.Quantum.Classical
import QMA1D.ReversibleCircuitGates

/-! Exact lowering of CSLib's verifier gate set to the Part I gate alphabet. -/

namespace QMA1D

open Matrix Cslib.Quantum

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def gateCompanion {n : ℕ} (hn : 2≤n) (t : Fin n) : {s : Fin n // t≠s} :=
  if h : t.val=0 then ⟨⟨1,by omega⟩,by
    intro he
    have := congrArg Fin.val he
    simp only [h] at this
    omega⟩
  else ⟨⟨0,by omega⟩,fun e => h (congrArg Fin.val e)⟩

/-- Translate one Hadamard, NOT, CNOT or Toffoli. Malformed codes have an
empty expansion, as in CSLib's code decoder. -/
def lowerCslibGate {n : ℕ} (hn : 2≤n) : GateCode → List (CircuitPairInstruction n)
  | (true,t,[]) =>
    if h : t<n then
      let i : Fin n := ⟨t,h⟩
      let j := gateCompanion hn i
      [hadamardInstruction i j.1 j.2]
    else []
  | (false,t,[]) =>
    if h : t<n then
      let i : Fin n := ⟨t,h⟩
      let j := gateCompanion hn i
      bitFlipCircuit i j.1 j.2
    else []
  | (false,t,[c]) =>
    if h : c<n ∧ t<n ∧ c≠t then
      [cnotInstruction ⟨c,h.1⟩ ⟨t,h.2.1⟩ (fun e => h.2.2 (congrArg Fin.val e))]
    else []
  | (false,t,[c,d]) =>
    if h : c<n ∧ d<n ∧ t<n ∧ c≠d ∧ c≠t ∧ d≠t then
      toffoliCircuit ⟨c,h.1⟩ ⟨d,h.2.1⟩ ⟨t,h.2.2.1⟩
        (fun e => h.2.2.2.1 (congrArg Fin.val e))
        (fun e => h.2.2.2.2.1 (congrArg Fin.val e))
        (fun e => h.2.2.2.2.2 (congrArg Fin.val e))
    else []
  | _ => []

private theorem classical_apply {n t : ℕ} {cs : List ℕ}
    (h : GateCode.WellFormed n (false,t,cs)) (ht : t<n)
    (ψ : Qubits n) (y : Fin n → Bool) :
    (Circuit.eval (Circuit.ofCodes n [(false,t,cs)]) ψ).ofLp y =
      ψ.ofLp (Function.update y ⟨t,ht⟩ (y ⟨t,ht⟩ ^^ cs.all (readBit y))) := by
  have H := Circuit.eval_ofCodes_apply
    (GateCode.IsClassical.cons.mpr ⟨⟨rfl,h⟩,fun _ hg => (List.not_mem_nil hg).elim⟩) ψ y
  simpa only [GateCode.classicalUnrun_cons,GateCode.classicalUnrun,List.foldr_nil,
    GateCode.classicalStep,GateCode.target,GateCode.controls,ht,dite_true] using H

private theorem hadamard_matrix_agrees {n : ℕ} (i j : Fin n) (hij : i≠j)
    (g : PlacedGate n) (hg : GateCode.toPlacedGate? n (true,i.val,[]) = some g) :
    (g.matrix : Matrix _ _ ℂ) = circuitPairTransform (hadamardInstruction i j hij) := by
  simp only [GateCode.toPlacedGate?,i.isLt,dite_true,Option.some.injEq] at hg
  subst g
  ext y x : 1
  rw [PlacedGate.matrix_apply]
  have hw (l : Fin 1) : (![i] : Fin 1 → Fin n) l = i := by
    rw [Subsingleton.elim l 0]
    rfl
  have hAgree : (∀ q : Fin n, (¬ ∃ l : Fin 1, (![i] : Fin 1 → Fin n) l=q) → y q=x q) ↔
      ∀ q≠i, y q=x q := by
    refine forall_congr' fun q => ?_
    have : (∃ l : Fin 1, (![i] : Fin 1 → Fin n) l=q) ↔ i=q :=
      ⟨fun ⟨l,hl⟩ => (hw l).symm.trans hl,fun h => ⟨0,h⟩⟩
    rw [this,eq_comm]
  change (if (∀ q : Fin n, (¬ ∃ l : Fin 1, (![i] : Fin 1 → Fin n) l = q) → y q = x q)
      then (Gate.hadamard : Matrix _ _ ℂ) (y ∘ (![i] : Fin 1 → Fin n)) (x ∘ (![i] : Fin 1 → Fin n))
      else 0) = _
  rw [if_congr hAgree rfl rfl]
  let e (z : Fin n → Bool) : (Fin n → Bool) → ℂ := fun u => if u=x then 1 else 0
  have hRow := wirePairMatrix_left_mulVec (circuitSingleGate .hadamard) i j hij (e x) y
  have hBasis : (circuitPairTransform (hadamardInstruction i j hij) *ᵥ (e x)) y =
      circuitPairTransform (hadamardInstruction i j hij) y x := by
    simp only [e,Matrix.mulVec,dotProduct,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
  change (circuitPairTransform (hadamardInstruction i j hij) *ᵥ (e x)) y = _ at hRow
  rw [hBasis] at hRow
  rw [hRow]
  have ha (b : Bool) : Function.update y i b=x ↔ x i=b ∧ ∀ q≠i, y q=x q := by
    rw [eq_comm,Function.eq_update_iff]
    simp only [eq_comm]
  have hr : Real.sqrt (1/2) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ)≤1),Real.sqrt_one,one_div]
  have hEntry (u v : Bool) :
      circuitSingleGate .hadamard ⟨u.toNat,by cases u <;> decide⟩ ⟨v.toNat,by cases v <;> decide⟩ =
        if u && v then -((Real.sqrt (1/2) : ℝ) : ℂ) else ((Real.sqrt (1/2) : ℝ) : ℂ) := by
    cases u <;> cases v <;> rfl
  have h0 : circuitSingleGate .hadamard ⟨(y i).toNat,by cases y i <;> decide⟩ 0 =
      ((Real.sqrt (1/2) : ℝ) : ℂ) := by
    simpa only [Bool.and_false,ite_false,Bool.false_eq_true] using! hEntry (y i) false
  have h1 : circuitSingleGate .hadamard ⟨(y i).toNat,by cases y i <;> decide⟩ 1 =
      if y i then -((Real.sqrt (1/2) : ℝ) : ℂ) else ((Real.sqrt (1/2) : ℝ) : ℂ) := by
    simpa only [Bool.and_true] using! hEntry (y i) true
  rw [h0,h1,Gate.hadamard_apply]
  simp only [Function.comp_apply,hw,e,ha]
  by_cases h : ∀ q≠i, y q=x q
  · rw [ite_eq_left h]
    cases hx : x i <;> cases hy : y i <;>
      simp only [hx,hy,true_and,false_and,Bool.false_eq_true,Bool.true_eq_false,
        Bool.and_true,Bool.and_false,ite_true,ite_false,add_zero,zero_add,mul_one,mul_zero,
        one_mul,neg_one_mul,hr,Complex.ofReal_inv] <;> rw [ite_eq_left h,mul_one]
  · rw [ite_eq_right h]
    simp only [h,and_false,ite_false,mul_zero,add_zero]

private theorem hadamard_apply {n : ℕ} (i j : Fin n) (hij : i≠j) (ψ : Qubits n) :
    (Circuit.eval (Circuit.ofCodes n [(true,i.val,[])]) ψ).ofLp =
      pairCircuitVector [hadamardInstruction i j hij] ψ.ofLp := by
  have hvalid : GateCode.WellFormed n (true,i.val,[]) := ⟨i.isLt,rfl⟩
  obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr hvalid)
  simp only [Circuit.ofCodes,List.filterMap_cons,List.filterMap_nil,hg,Circuit.eval_cons,Circuit.eval_nil]
  change (g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) *ᵥ ψ.ofLp = _
  rw [hadamard_matrix_agrees i j hij g hg]
  rfl

/-- Gate-level semantic bridge for CSLib's verifier gate set. -/
theorem lowerCslibGate_exact {n : ℕ} (hn : 2≤n) (g : GateCode)
    (hg : GateCode.WellFormed n g) (ψ : Qubits n) :
    pairCircuitVector (lowerCslibGate hn g) ψ.ofLp =
      (Circuit.eval (Circuit.ofCodes n [g]) ψ).ofLp := by
  rcases g with ⟨flag,t,cs⟩
  cases flag with
  | true =>
    obtain ⟨ht,rfl⟩ := hg
    let i : Fin n := ⟨t,ht⟩
    let j := gateCompanion hn i
    simpa only [lowerCslibGate,ht,dite_true,i,j] using (hadamard_apply i j.1 j.2 ψ).symm
  | false =>
    have ht := hg.2.2 t (List.mem_cons_self ..)
    funext y
    rw [classical_apply hg ht]
    cases cs with
    | nil =>
      simp only [lowerCslibGate,ht,dite_true,List.all_nil,Bool.xor_true,bitFlipCircuit_exact]
    | cons c cs =>
      have hc := hg.2.2 c (by simp)
      have hct : c≠t := fun he => (List.nodup_cons.mp hg.2.1).1 (by simp [he])
      cases cs with
      | nil =>
        rw [lowerCslibGate,dite_eq_left ⟨hc,ht,hct⟩]
        change (wirePairMatrix (circuitAdjacentGate .cnot) ⟨c,hc⟩ ⟨t,ht⟩ *ᵥ ψ.ofLp) y = _
        rw [wirePairMatrix_cnot_mulVec (fun e => hct (congrArg Fin.val e))]
        simp [circuitCNOTUpdate,readBit_of_lt y hc,Bool.xor_comm]
      | cons d cs =>
        cases cs with
        | nil =>
          have hd := hg.2.2 d (by simp)
          have hdt : d≠t := fun he => (List.nodup_cons.mp hg.2.1).1 (by simp [he])
          have hcd : c≠d := fun he => (List.nodup_cons.mp (List.nodup_cons.mp hg.2.1).2).1 (by simp [he])
          rw [lowerCslibGate,dite_eq_left ⟨hc,hd,ht,hcd,hct,hdt⟩,toffoliCircuit_exact]
          simp only [toffoliUpdate,List.all_cons,List.all_nil,Bool.and_true,readBit_of_lt y hc,readBit_of_lt y hd]
          exact congrArg (fun bit => ψ.ofLp (Function.update y ⟨t,ht⟩ bit)) (Bool.xor_comm _ _)
        | cons d' cs =>
          have h := hg.1
          simp only [List.length_cons] at h
          omega

/-- The gate translations preserve the entire output vector. -/
theorem lowerCslibCircuit_exact {n : ℕ} (hn : 2≤n) (g : List GateCode)
    (hg : ∀ c ∈ g, GateCode.WellFormed n c) (ψ : Qubits n) :
    pairCircuitVector (g.flatMap (lowerCslibGate hn)) ψ.ofLp =
      (Circuit.eval (Circuit.ofCodes n g) ψ).ofLp := by
  induction g generalizing ψ with
  | nil => simp [pairCircuitVector]
  | cons c g ih =>
    rw [List.flatMap_cons,pairCircuitVector_append,lowerCslibGate_exact hn c (hg c (by simp)),
      ih (fun d hd => hg d (List.mem_cons_of_mem _ hd))]
    rw [show c::g = [c]++g from rfl,Circuit.ofCodes_append,Circuit.eval_append]

/-- A fixed expansion on three formal wire slots, instantiated by the tape
writer with the actual unary addresses. -/
def cslibGateTemplate (g : GateCode) : List (CircuitPairInstruction 3) :=
  lowerCslibGate (by decide) g

def cslibGateSlots (a b c : ℕ) (j : Fin 3) : ℕ :=
  if j = 0 then a else if j = 1 then b else c

def cslibGateAddresses {n : ℕ} (a : CircuitPairInstruction n) : ℕ × ℕ × CircuitAdjacentGate :=
  (a.left.val,a.right.val,a.gate)

def instantiateCslibTemplate (g : GateCode) (a b c : ℕ) :
    List (ℕ × ℕ × CircuitAdjacentGate) :=
  (cslibGateTemplate g).map fun k =>
    (cslibGateSlots a b c k.left,cslibGateSlots a b c k.right,k.gate)

def lowerCslibAddresses (g : GateCode) : List (ℕ × ℕ × CircuitAdjacentGate) :=
  let t := g.2.1
  let cs := g.2.2
  let s := if t = 0 then 1 else 0
  if g.1 then instantiateCslibTemplate (true,0,[]) t s 0
  else if cs.length = 0 then instantiateCslibTemplate (false,0,[]) t s 0
  else if cs.length = 1 then instantiateCslibTemplate (false,1,[0]) (cs.getD 0 0) t 0
  else instantiateCslibTemplate (false,2,[0,1]) (cs.getD 0 0) (cs.getD 1 0) t

theorem lowerCslibAddresses_exact {n : ℕ} (hn : 2≤n) (g : GateCode)
    (hg : g.WellFormed n) :
    lowerCslibAddresses g = (lowerCslibGate hn g).map cslibGateAddresses := by
  rcases g with ⟨b,t,cs⟩
  cases b
  · have ht := hg.2.2 t (List.mem_cons_self ..)
    cases cs with
    | nil =>
      rw [lowerCslibGate,dite_eq_left ht]
      by_cases h : t=0
      · subst t
        rfl
      · simp only [lowerCslibAddresses,gateCompanion,Fin.val_mk,h,ite_false,dite_false]
        rfl
    | cons c cs =>
      have hc := hg.2.2 c (by simp)
      have hct : c≠t := fun he => (List.nodup_cons.mp hg.2.1).1 (by simp [he])
      cases cs with
      | nil =>
        rw [lowerCslibGate,dite_eq_left ⟨hc,ht,hct⟩]
        rfl
      | cons d cs =>
        cases cs with
        | nil =>
          have hd := hg.2.2 d (by simp)
          have hdt : d≠t := fun he => (List.nodup_cons.mp hg.2.1).1 (by simp [he])
          have hcd : c≠d := fun he =>
            (List.nodup_cons.mp (List.nodup_cons.mp hg.2.1).2).1 (by simp [he])
          rw [lowerCslibGate,dite_eq_left ⟨hc,hd,ht,hcd,hct,hdt⟩]
          rfl
        | cons d' cs =>
          have h := hg.1
          simp only [List.length_cons] at h
          omega
  · obtain ⟨ht,rfl⟩ := hg
    rw [lowerCslibGate,dite_eq_left ht]
    by_cases h : t=0
    · subst t
      rfl
    · simp only [lowerCslibAddresses,gateCompanion,Fin.val_mk,h,ite_false,dite_false]
      rfl

end QMA1D
