import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Nat.Log
import Lean.Elab.Tactic

/-! Closure rules for polynomial width and charged binary-work bounds. -/

namespace QMA1D

def PolynomialResourceBound {ι : Type*} (input cost : ι → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ i, cost i≤c*(input i+1)^d

namespace PolynomialResourceBound

theorem of_le {ι : Type*} {input f g : ι → ℕ} (h : PolynomialResourceBound input g)
    (hl : ∀ i, f i≤g i) : PolynomialResourceBound input f := by
  obtain ⟨c,d,h⟩ := h
  exact ⟨c,d,fun i => (hl i).trans (h i)⟩

theorem constant {ι : Type*} (input : ι → ℕ) (c : ℕ) : PolynomialResourceBound input (fun _ => c) :=
  ⟨c,0,fun _ => by simp⟩

theorem input {ι : Type*} (size : ι → ℕ) : PolynomialResourceBound size size :=
  ⟨1,1,fun _ => by simp⟩

theorem linear {ι : Type*} {input f : ι → ℕ} (c : ℕ) (h : ∀ i, f i≤c*(input i+1)) : PolynomialResourceBound input f :=
  ⟨c,1,by simpa only [pow_one]⟩

theorem add {ι : Type*} {input f g : ι → ℕ} (hf : PolynomialResourceBound input f) (hg : PolynomialResourceBound input g) :
    PolynomialResourceBound input (fun i => f i+g i) := by
  obtain ⟨a,d,ha⟩ := hf
  obtain ⟨b,e,hb⟩ := hg
  refine ⟨a+b,max d e,fun i => ?_⟩
  rw [Nat.add_mul]
  exact Nat.add_le_add ((ha i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))))
    ((hb i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))))

theorem mul {ι : Type*} {input f g : ι → ℕ} (hf : PolynomialResourceBound input f) (hg : PolynomialResourceBound input g) :
    PolynomialResourceBound input (fun i => f i*g i) := by
  obtain ⟨a,d,ha⟩ := hf
  obtain ⟨b,e,hb⟩ := hg
  refine ⟨a*b,d+e,fun i => (Nat.mul_le_mul (ha i) (hb i)).trans_eq ?_⟩
  rw [pow_add]
  ac_rfl

theorem pow {ι : Type*} {input f : ι → ℕ} (h : PolynomialResourceBound input f) (k : ℕ) :
    PolynomialResourceBound input (fun i => f i^k) := by
  induction k with
  | zero => simpa only [pow_zero] using constant input 1
  | succ k ih => simpa only [pow_succ] using ih.mul h

theorem log2 {ι : Type*} {input f : ι → ℕ} (h : PolynomialResourceBound input f) :
    PolynomialResourceBound input (fun i => (f i).log2) := h.of_le (fun i => Nat.log2_le_self _)

theorem sub {ι : Type*} {input f : ι → ℕ} (g : ι → ℕ) (h : PolynomialResourceBound input f) :
    PolynomialResourceBound input (fun i => f i-g i) := h.of_le (fun i => Nat.sub_le ..)

theorem max {ι : Type*} {input f g : ι → ℕ} (hf : PolynomialResourceBound input f) (hg : PolynomialResourceBound input g) :
    PolynomialResourceBound input (fun i => Max.max (f i) (g i)) :=
  (hf.add hg).of_le (fun i => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

theorem comp {ι κ : Type*} {input f : ι → ℕ} {size cost : κ → ℕ} (x : ι → κ)
    (h : PolynomialResourceBound size cost) (hx : PolynomialResourceBound input f) (hl : ∀ i, size (x i)≤f i) :
    PolynomialResourceBound input (fun i => cost (x i)) := by
  obtain ⟨a,d,ha⟩ := h
  have hl' : PolynomialResourceBound input (fun i => size (x i)) := hx.of_le hl
  exact ((constant input a).mul ((hl'.add (constant input 1)).pow d)).of_le (fun i => ha (x i))

end PolynomialResourceBound

open Lean Meta in
private partial def polynomialResourceProof (level : List Level) (type input i body : Expr)
    (known : Array (Expr × Expr)) : MetaM Expr := do
  for (cost, proof) in known do
    if cost == body then return proof
  let rule (name : Name) (args : Array Expr) := mkAppN (mkConst name level) (#[type,input]++args)
  let fvar := i.fvarId!
  if !body.containsFVar fvar then
    return rule ``PolynomialResourceBound.constant #[body]
  let body := body.consumeMData
  let args := body.getAppArgs
  let x := args[args.size-1]!
  let y := args[args.size-2]!
  let function (e : Expr) := mkLambdaFVars #[i] e
  let recur (e : Expr) := polynomialResourceProof level type input i e known
  let combine (name : Name) := do
    return rule name #[← function y,← function x,← recur y,← recur x]
  match body.getAppFn.constName? with
  | some ``HAdd.hAdd | some ``Nat.add => combine ``PolynomialResourceBound.add
  | some ``HMul.hMul | some ``Nat.mul => combine ``PolynomialResourceBound.mul
  | some ``Max.max => combine ``PolynomialResourceBound.max
  | some ``HPow.hPow | some ``Nat.pow =>
    if x.containsFVar fvar then throwError "The exponent depends on the input in {body}"
    return rule ``PolynomialResourceBound.pow #[← function y,← recur y,x]
  | some ``Nat.log2 => return rule ``PolynomialResourceBound.log2 #[← function x,← recur x]
  | some ``HSub.hSub | some ``Nat.sub =>
    return rule ``PolynomialResourceBound.sub #[← function y,← function x,← recur y]
  | _ =>
    for (cost, proof) in known do
      if ← withReducible (isDefEq cost body) then return proof
    throwError "No polynomial resource rule matches {body}"

open Lean Elab Tactic Meta in
elab "solve_polynomial_resource" : tactic => liftMetaTactic fun g => do
  g.withContext do
    let target := (← instantiateMVars (← g.getType)).consumeMData
    let .const ``PolynomialResourceBound levels := target.getAppFn |
      throwError "Expected a polynomial resource bound, got {target}"
    let #[type,input,cost] := target.getAppArgs |
      throwError "Expected a polynomial resource bound, got {target}"
    let proof ← withLocalDeclD `i type fun i => do
      let mut known := #[(mkApp input i |>.headBeta,mkApp2 (mkConst ``PolynomialResourceBound.input levels) type input)]
      for decl in ← getLCtx do
        let t := decl.type.consumeMData
        if t.getAppFn.isConstOf ``PolynomialResourceBound then
          let a := t.getAppArgs
          if ← withReducible (isDefEq a[1]! input) then
            known := known.push ((mkApp a[2]! i).headBeta,decl.toExpr)
      polynomialResourceProof levels type input i (mkApp cost i |>.headBeta) known
    g.assign proof
  pure []

end QMA1D
