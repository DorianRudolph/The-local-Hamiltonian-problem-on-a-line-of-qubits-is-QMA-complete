import QMA1D.BooleanSamplerControl
import QMA1D.ReversibleCircuitGates

/-! Reversible computation of a Boolean formula into fresh ancillary wires. -/

namespace QMA1D

inductive ReversibleBitGate where
  | flip (out : ℕ)
  | copy (source out : ℕ)
  | andInto (left right out : ℕ)

def ReversibleBitGate.run (g : ReversibleBitGate) (x : ℕ → Bool) : ℕ → Bool :=
  match g with
  | .flip i => Function.update x i (!x i)
  | .copy i j => Function.update x j (xor (x i) (x j))
  | .andInto i j k => Function.update x k (xor (x i && x j) (x k))

def reversibleBitCircuitRun (g : List ReversibleBitGate) (x : ℕ → Bool) : ℕ → Bool :=
  g.foldl (fun x i => i.run x) x

def ReversibleBitGate.valid (w : ℕ) (g : ReversibleBitGate) : Prop :=
  match g with
  | .flip i => i<w
  | .copy i j => i<w ∧ j<w ∧ i≠j
  | .andInto i j k => i<w ∧ j<w ∧ k<w ∧ i≠j ∧ i≠k ∧ j≠k

theorem ReversibleBitGate.valid_mono {u v : ℕ} (h : u≤v) {g : ReversibleBitGate} (hg : g.valid u) : g.valid v := by
  cases g <;> simp only [valid] at * <;> grind

def BooleanFormula.inputsBelow : BooleanFormula → ℕ → Prop
  | .input i, w => i<w
  | .constant _, _ => True
  | .neg a, w => a.inputsBelow w
  | .and a b, w | .or a b, w => a.inputsBelow w ∧ b.inputsBelow w

theorem BooleanFormula.eval_congr_below (f : BooleanFormula) (w : ℕ) {x y : ℕ → Bool}
    (hf : f.inputsBelow w) (h : ∀ i<w, x i=y i) : f.eval x=f.eval y := by
  induction f with
  | input i => exact h i hf
  | constant => rfl
  | neg a ih => rw [BooleanFormula.eval,BooleanFormula.eval,ih hf]
  | and a b ih₁ ih₂ => rw [BooleanFormula.eval,BooleanFormula.eval,ih₁ hf.1,ih₂ hf.2]
  | or a b ih₁ ih₂ => rw [BooleanFormula.eval,BooleanFormula.eval,ih₁ hf.1,ih₂ hf.2]

theorem BooleanFormula.inputsBelow_mono {f : BooleanFormula} {u v : ℕ} (h : u≤v) (hf : f.inputsBelow u) :
    f.inputsBelow v := by
  induction f with
  | input i => exact (hf : i<u).trans_le h
  | constant => trivial
  | neg a ih => exact ih hf
  | and a b ih₁ ih₂ => exact ⟨ih₁ hf.1,ih₂ hf.2⟩
  | or a b ih₁ ih₂ => exact ⟨ih₁ hf.1,ih₂ hf.2⟩

structure ReversibleFormulaProgram where
  gates : List ReversibleBitGate
  result : ℕ
  next : ℕ

private def combineBooleanPrograms (left right : ReversibleFormulaProgram) (isOr : Bool) : ReversibleFormulaProgram :=
  let out := right.next
  let extra := if isOr then [ReversibleBitGate.copy left.result out,.copy right.result out] else []
  ⟨left.gates++right.gates++extra++[.andInto left.result right.result out],out,out+1⟩

def BooleanFormula.compileReversible : BooleanFormula → ℕ → ReversibleFormulaProgram
  | .input i, w => ⟨[.copy i w],w,w+1⟩
  | .constant a, w => ⟨if a then [.flip w] else [],w,w+1⟩
  | .neg a, w =>
    let A := a.compileReversible w
    ⟨A.gates++[.copy A.result A.next,.flip A.next],A.next,A.next+1⟩
  | .and a b, w =>
    let A := a.compileReversible w
    let B := b.compileReversible A.next
    combineBooleanPrograms A B false
  | .or a b, w =>
    let A := a.compileReversible w
    let B := b.compileReversible A.next
    combineBooleanPrograms A B true

theorem BooleanFormula.compileReversible_binary (chooseOr : Bool) (a b : BooleanFormula) (w : ℕ) :
    let A := a.compileReversible w
    let B := b.compileReversible A.next
    let out := B.next
    (if chooseOr then a.or b else a.and b).compileReversible w =
      ⟨A.gates++B.gates++
        (if chooseOr then [.copy A.result out,.copy B.result out] else [])++
        [.andInto A.result B.result out],out,out+1⟩ := by
  cases chooseOr <;> rfl

theorem BooleanFormula.compileReversible_size (f : BooleanFormula) (w : ℕ) :
    let P := f.compileReversible w
    P.next=w+f.size ∧ P.gates.length≤3*f.size := by
  induction f generalizing w with
  | input i => simp [compileReversible,size]
  | constant a => cases a <;> simp [compileReversible,size]
  | neg a ih =>
    obtain ⟨h₁,h₂⟩ := ih w
    simp only [compileReversible,size,List.length_append,List.length_cons,List.length_nil]
    omega
  | and a b ih₁ ih₂ =>
    obtain ⟨hA,hG⟩ := ih₁ w
    obtain ⟨hB,hH⟩ := ih₂ (a.compileReversible w).next
    simp only [compileReversible,combineBooleanPrograms,size,Bool.false_eq_true,ite_false,List.length_append,
      List.length_cons,List.length_nil]
    omega
  | or a b ih₁ ih₂ =>
    obtain ⟨hA,hG⟩ := ih₁ w
    obtain ⟨hB,hH⟩ := ih₂ (a.compileReversible w).next
    simp only [compileReversible,combineBooleanPrograms,size,ite_true,List.length_append,List.length_cons,List.length_nil]
    omega

private theorem reversibleBitCircuitRun_append (g h : List ReversibleBitGate) (x : ℕ → Bool) :
    reversibleBitCircuitRun (g++h) x=reversibleBitCircuitRun h (reversibleBitCircuitRun g x) := List.foldl_append ..

def ReversibleFormulaProgram.ResultSpec (P : ReversibleFormulaProgram) (f : BooleanFormula) (w : ℕ) : Prop :=
  w≤P.result ∧ P.result<P.next ∧ (∀ g∈P.gates, g.valid P.next) ∧
  ∀ x : ℕ → Bool, (∀ i≥w, x i=false) →
    let y := reversibleBitCircuitRun P.gates x
    y P.result=f.eval x ∧ (∀ i<w, y i=x i) ∧ ∀ i≥P.next, y i=x i

private theorem combinedBooleanPrograms_spec (a b : BooleanFormula) (w : ℕ) (A B : ReversibleFormulaProgram)
    (ha : A.ResultSpec a w) (hb : B.ResultSpec b A.next) (hInput : b.inputsBelow w) (isOr : Bool) :
    (combineBooleanPrograms A B isOr).ResultSpec (if isOr then .or a b else .and a b) w := by
  obtain ⟨haR,haN,haG,ha⟩ := ha
  obtain ⟨hbR,hbN,hbG,hb⟩ := hb
  have hDist : A.result≠B.result := by omega
  have hAOut : A.result≠B.next := by omega
  have hBOut : B.result≠B.next := by omega
  have hAb : A.result<B.next+1 := by omega
  have hBb : B.result<B.next+1 := by omega
  refine ⟨by dsimp only [combineBooleanPrograms]; omega,by dsimp only [combineBooleanPrograms]; omega,?_,?_⟩
  · intro g hg
    simp only [combineBooleanPrograms,List.mem_append,List.mem_singleton] at hg
    rcases hg with ((hg|hg)|hg)|rfl
    · exact ReversibleBitGate.valid_mono (by dsimp only [combineBooleanPrograms]; omega) (haG g hg)
    · exact ReversibleBitGate.valid_mono (by dsimp only [combineBooleanPrograms]; omega) (hbG g hg)
    · cases isOr <;> simp at hg
      rcases hg with rfl | rfl
      · exact ⟨hAb,Nat.lt_succ_self _,hAOut⟩
      · exact ⟨hBb,Nat.lt_succ_self _,hBOut⟩
    · exact ⟨hAb,hBb,Nat.lt_succ_self _,hDist,hAOut,hBOut⟩
  · intro x hx
    let X := reversibleBitCircuitRun A.gates x
    let Y := reversibleBitCircuitRun B.gates X
    obtain ⟨hX,hLow,hHigh⟩ := ha x hx
    have hX0 (i : ℕ) (hi : A.next ≤ i) : X i=false := (hHigh i hi).trans (hx i (by omega))
    obtain ⟨hY,hLow',hHigh'⟩ := hb X hX0
    have hY₀ : Y B.next=false := (hHigh' B.next le_rfl).trans (hX0 B.next (by omega))
    have hbEval : b.eval X=b.eval x := b.eval_congr_below w hInput hLow
    have hYL (i : ℕ) (hi : i<w) : Y i=x i := (hLow' i (by omega)).trans (hLow i hi)
    have hYH (i : ℕ) (hi : B.next ≤ i) : Y i=x i := (hHigh' i hi).trans (hHigh i (by omega))
    have hYA : Y A.result=a.eval x := (hLow' A.result haN).trans hX
    have hYB : Y B.result=b.eval x := hY.trans hbEval
    simp only [combineBooleanPrograms,reversibleBitCircuitRun_append]
    cases isOr with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      change let T := (ReversibleBitGate.andInto A.result B.result B.next).run Y
             T B.next=(a.eval x && b.eval x) ∧ (∀ i<w, T i=x i) ∧ ∀ i≥B.next+1, T i=x i
      simp only [ReversibleBitGate.run,Function.update_self,hYA,hYB,hY₀,Bool.xor_false]
      exact ⟨trivial,fun i hi => (Function.update_of_ne (by omega) _ _).trans (hYL i hi),
        fun i hi => (Function.update_of_ne (by omega) _ _).trans (hYH i (by omega))⟩
    | true =>
      simp only [ite_true]
      let Z := Function.update (Function.update Y B.next (xor (Y A.result) (Y B.next))) B.next
        (xor (Y B.result) (xor (Y A.result) (Y B.next)))
      have hZA : Z A.result=Y A.result := by simp only [Z,Function.update_of_ne hAOut]
      have hZB : Z B.result=Y B.result := by simp only [Z,Function.update_of_ne hBOut]
      have hZ0 : Z B.next=xor (b.eval x) (a.eval x) := by
        simp only [Z,Function.update_self,hYA,hYB,hY₀,Bool.xor_false]
      let T := (ReversibleBitGate.andInto A.result B.result B.next).run Z
      have hT (i : ℕ) (hi : i≠B.next) : T i=Y i := by simp only [T,Z,ReversibleBitGate.run,Function.update_of_ne hi]
      have he : T= reversibleBitCircuitRun [.andInto A.result B.result B.next]
          (reversibleBitCircuitRun [.copy A.result B.next,.copy B.result B.next] Y) := by
        simp only [T,Z,reversibleBitCircuitRun,List.foldl_cons,List.foldl_nil,ReversibleBitGate.run,
          Function.update_self,Function.update_of_ne hBOut]
      rw [← he]
      refine ⟨?_,fun i hi => (hT i (by omega)).trans (hYL i hi),fun i hi => (hT i (by omega)).trans (hYH i (by omega))⟩
      simp only [T,ReversibleBitGate.run,Function.update_self,hZA,hZB,hZ0,hYA,hYB,BooleanFormula.eval]
      cases a.eval x <;> cases b.eval x <;> decide

theorem BooleanFormula.compileReversible_spec (f : BooleanFormula) (w : ℕ) (h : f.inputsBelow w) :
    (f.compileReversible w).ResultSpec f w := by
  induction f generalizing w with
  | input i =>
    have hi : i<w := h
    refine ⟨le_rfl,Nat.lt_succ_self w,?_,?_⟩
    · intro g hg
      simp only [compileReversible,List.mem_singleton] at hg
      subst g
      exact ⟨hi.trans (Nat.lt_succ_self w),Nat.lt_succ_self w,hi.ne⟩
    · intro x hx
      simp only [compileReversible,reversibleBitCircuitRun,List.foldl_cons,List.foldl_nil,ReversibleBitGate.run,
        Function.update_self,hx w le_rfl,Bool.xor_false,BooleanFormula.eval]
      exact ⟨trivial,fun _ hi => Function.update_of_ne (by omega) _ _,fun _ hi => Function.update_of_ne (by omega) _ _⟩
  | constant a =>
    cases a with
    | false =>
      refine ⟨le_rfl,Nat.lt_succ_self w,by simp [compileReversible],?_⟩
      intro x hx
      exact ⟨hx w le_rfl,fun _ _ => rfl,fun _ _ => rfl⟩
    | true =>
      refine ⟨le_rfl,Nat.lt_succ_self w,?_,?_⟩
      · intro g hg
        simp only [compileReversible,ite_true,List.mem_singleton] at hg
        subst g
        show w<w+1
        omega
      · intro x hx
        simp only [compileReversible,reversibleBitCircuitRun,ite_true,List.foldl_cons,List.foldl_nil,
          ReversibleBitGate.run,Function.update_self,hx w le_rfl,Bool.not_false,BooleanFormula.eval]
        exact ⟨trivial,fun _ hi => Function.update_of_ne (by omega) _ _,fun _ hi => Function.update_of_ne (by omega) _ _⟩
  | neg a ih =>
    let A := a.compileReversible w
    obtain ⟨hR,hN,hG,hSem⟩ := ih w h
    have hAB : A.result<A.next := hN
    have hRA : w≤A.result := hR
    refine ⟨hRA.trans hAB.le,Nat.lt_succ_self A.next,?_,?_⟩
    · intro g hg
      change g∈A.gates++[.copy A.result A.next,.flip A.next] at hg
      simp only [List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hg
      rcases hg with hg|(rfl|rfl)
      · exact ReversibleBitGate.valid_mono (Nat.le_succ _) (hG g hg)
      · exact ⟨hAB.trans (Nat.lt_succ_self _),Nat.lt_succ_self _,hAB.ne⟩
      · show A.next<A.next+1
        omega
    · intro x hx
      let X := reversibleBitCircuitRun A.gates x
      obtain ⟨hX,hL,hH⟩ := hSem x hx
      have hX' : X A.result=a.eval x := hX
      have hZero : X A.next=false := (hH A.next le_rfl).trans (hx A.next (hRA.trans hAB.le))
      change let Y := reversibleBitCircuitRun (A.gates++[.copy A.result A.next,.flip A.next]) x
        Y A.next=!(a.eval x) ∧ (∀ i<w, Y i=x i) ∧ ∀ i≥A.next+1, Y i=x i
      rw [reversibleBitCircuitRun_append]
      change let Y := reversibleBitCircuitRun [.copy A.result A.next,.flip A.next] X
        Y A.next=!(a.eval x) ∧ (∀ i<w, Y i=x i) ∧ ∀ i≥A.next+1, Y i=x i
      simp only [reversibleBitCircuitRun,List.foldl_cons,List.foldl_nil,ReversibleBitGate.run,
        Function.update_self,hZero,hX',Bool.xor_false]
      refine ⟨trivial,fun i hi => ?_,fun i hi => ?_⟩
      · simp only [Function.update_of_ne (by omega : i≠A.next)]
        exact hL i hi
      · change A.next+1 ≤ i at hi
        simp only [Function.update_of_ne (by omega : i≠A.next)]
        exact hH i (Nat.le_of_succ_le hi)
  | and a b ih₁ ih₂ =>
    let A := a.compileReversible w
    have hA := ih₁ w h.1
    have hWB : w≤A.next := hA.1.trans hA.2.1.le
    exact combinedBooleanPrograms_spec a b w A (b.compileReversible A.next) hA
      (ih₂ A.next (BooleanFormula.inputsBelow_mono hWB h.2)) h.2 false
  | or a b ih₁ ih₂ =>
    let A := a.compileReversible w
    have hA := ih₁ w h.1
    have hWB : w≤A.next := hA.1.trans hA.2.1.le
    exact combinedBooleanPrograms_spec a b w A (b.compileReversible A.next) hA
      (ih₂ A.next (BooleanFormula.inputsBelow_mono hWB h.2)) h.2 true

end QMA1D
