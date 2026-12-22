import CslibFrontier.Computability.Complexity.Classes.QMA
import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import CslibFrontier.Foundations.Quantum.PauliTwirl
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary

/-!
# Standalone Statement: QMA-Completeness of the 1D Qubit-Chain Local Hamiltonian Problem

This file imports **only** `cslib-frontier` (zero imports from `QMA1D.*`) and states both
main `PromiseQMA (2/3) (1/3)`-completeness results proved unconditionally in `QMA1D/Main.lean`:

1. **Part I (`xyzChain`, `XYZChainIsQMAComplete`):** Open 1D chains of qubits with
   nearest-neighbor XYZ exchange couplings and local magnetic fields with polynomially bounded
   rational coefficients.
2. **Part II (`fixedExchangeChain`, `FixedExchangeChainIsQMAComplete`):** Open 1D chains of
   qubits with a fixed repeating period-13 ferromagnetic `-1` exchange pattern and
   constant-strength local fields (`‖h_j‖₂ < 2`), where moreover all instance dependence for a
   given input length is confined solely to single-qubit `Z` fields on core port sites
   `j ≡ 0 (mod 13)`.
-/

namespace QMA1D.Statement

open Matrix Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM

/-- Open 1D nearest-neighbor XYZ-plus-fields Hamiltonian on `h.length` qubits:
    `H(J, h) = ∑_{j=0}^{n-2} (J_j^X X_j X_{j+1} + J_j^Y Y_j Y_{j+1} + J_j^Z Z_j Z_{j+1})
             + ∑_{j=0}^{n-1} (h_j^X X_j + h_j^Y Y_j + h_j^Z Z_j)`. -/
noncomputable def xyzChainHam (J h : List (ℚ × ℚ × ℚ)) :
    Matrix (Fin h.length → Bool) (Fin h.length → Bool) ℂ :=
  let X (i : Fin h.length) := pauliXPow (Pi.single i true)
  let Z (i : Fin h.length) := pauliZPow (Pi.single i true)
  let Y (i : Fin h.length) := Complex.I • (X i * Z i)
  (∑ j : Fin (h.length - 1),
    let c := J.getD j.val (0, 0, 0)
    let j0 : Fin h.length := ⟨j.val, by omega⟩
    let j1 : Fin h.length := ⟨j.val + 1, by omega⟩
    (c.1 : ℂ) • (X j0 * X j1) + (c.2.1 : ℂ) • (Y j0 * Y j1) + (c.2.2 : ℂ) • (Z j0 * Z j1)) +
  (∑ i : Fin h.length,
    let f := h[i]
    (f.1 : ℂ) • X i + (f.2.1 : ℂ) • Y i + (f.2.2 : ℂ) • Z i)

/-- Standard `cslib-frontier` encoding of a rational triple `(x, y, z) : ℚ × ℚ × ℚ`. -/
def encRatTriple : (ℚ × ℚ × ℚ) ↪ List Bool :=
  encPair encRat (encPair encRat encRat)

/-! ## Part I: Open 1D XYZ-Plus-Fields Chain -/

/-- Standard `cslib-frontier` encoding of `(J, h, a, b, k)`: binary rational couplings `J`,
    local fields `h`, thresholds `a, b : ℚ`, and unary bound/inverse-gap parameter `k : ℕ`. -/
def encXYZChain : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ ↪ List Bool :=
  encPair (encList encRatTriple)
    (encPair (encList encRatTriple) (encPair encRat (encPair encRat encUnary)))

/-- Part I promise problem: given `(J, h, a, b, k)` with `|J_j^α|, |h_i^α| ≤ k` and
    `b - a ≥ 1 / k`, decide whether `λ_min(H(J, h)) ≤ a` (YES) or `λ_min(H(J, h)) ≥ b` (NO). -/
noncomputable def xyzChain : PromiseProblem (List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ) where
  yes := { ⟨J, h, a, b, k⟩ | 0 < h.length ∧ J.length + 1 = h.length ∧
    0 < k ∧ (a : ℝ) + (k : ℝ)⁻¹ ≤ b ∧
    (∀ c ∈ J, |c.1| ≤ (k : ℚ) ∧ |c.2.1| ≤ (k : ℚ) ∧ |c.2.2| ≤ (k : ℚ)) ∧
    (∀ f ∈ h, |f.1| ≤ (k : ℚ) ∧ |f.2.1| ≤ (k : ℚ) ∧ |f.2.2| ≤ (k : ℚ)) ∧
    ∃ ψ : Qubits h.length, ‖ψ‖ = 1 ∧ (star ψ.ofLp ⬝ᵥ (xyzChainHam J h *ᵥ ψ.ofLp)).re ≤ (a : ℝ) }
  no  := { ⟨J, h, a, b, k⟩ | 0 < h.length ∧ J.length + 1 = h.length ∧
    0 < k ∧ (a : ℝ) + (k : ℝ)⁻¹ ≤ b ∧
    (∀ c ∈ J, |c.1| ≤ (k : ℚ) ∧ |c.2.1| ≤ (k : ℚ) ∧ |c.2.2| ≤ (k : ℚ)) ∧
    (∀ f ∈ h, |f.1| ≤ (k : ℚ) ∧ |f.2.1| ≤ (k : ℚ) ∧ |f.2.2| ≤ (k : ℚ)) ∧
    ∀ ψ : Qubits h.length, ‖ψ‖ = 1 → (b : ℝ) ≤ (star ψ.ofLp ⬝ᵥ (xyzChainHam J h *ᵥ ψ.ofLp)).re }
  disjoint := by
    rw [Set.disjoint_left]
    rintro ⟨J, h, a, b, k⟩ ⟨_, _, hk, hgap, _, _, ψ, hψ, hle⟩ ⟨_, _, _, _, _, _, hge⟩
    exact not_lt.mpr ((hge ψ hψ).trans hle)
      (lt_of_lt_of_le (lt_add_of_pos_right _ (inv_pos.mpr (Nat.cast_pos.mpr hk))) hgap)

/-- Statement of `PromiseQMA (2/3) (1/3)`-completeness for Part I. -/
def XYZChainIsQMAComplete : Prop :=
  xyzChain ∈ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) encXYZChain ∧
  ∀ {α : Type} (enc : α ↪ List Bool) (P : PromiseProblem α),
    P ∈ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc →
      PromiseProblem.PolyTimeReducible enc encXYZChain P xyzChain

/-! ## Part II: Fixed Period-13 Ferromagnetic Exchange with Constant-Strength Local Fields -/

/-- Period-13 ferromagnetic `-1` exchange pattern on bond `(j, j + 1)`:
    `(XYZ, XYZ, Z, XYZ, XZ, XYZ, XY, XYZ, YZ, XYZ, XZ, XYZ, X)`. -/
def fixedExchangeBond (j : ℕ) : ℚ × ℚ × ℚ :=
  match j % 13 with
  | 0  => (-1, -1, -1)
  | 1  => (-1, -1, -1)
  | 2  => ( 0,  0, -1)
  | 3  => (-1, -1, -1)
  | 4  => (-1,  0, -1)
  | 5  => (-1, -1, -1)
  | 6  => (-1, -1,  0)
  | 7  => (-1, -1, -1)
  | 8  => ( 0, -1, -1)
  | 9  => (-1, -1, -1)
  | 10 => (-1,  0, -1)
  | 11 => (-1, -1, -1)
  | _  => (-1,  0,  0)

/-- Open 1D qubit-chain Hamiltonian with the fixed period-13 ferromagnetic `-1` exchange
    pattern and local magnetic fields `h`. -/
noncomputable def fixedExchangeHam (h : List (ℚ × ℚ × ℚ)) :
    Matrix (Fin h.length → Bool) (Fin h.length → Bool) ℂ :=
  xyzChainHam ((List.range (h.length - 1)).map fixedExchangeBond) h

/-- Standard `cslib-frontier` encoding of `(h, a, b, k)`: local magnetic fields `h`,
    thresholds `a, b : ℚ`, and unary inverse-gap parameter `k : ℕ`. -/
def encFixedExchange : List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ ↪ List Bool :=
  encPair (encList encRatTriple) (encPair encRat (encPair encRat encUnary))

/-- Part II promise problem: given `(h, a, b, k)` with `‖h_j‖₂ < 2` for every qubit `j` and
    `b - a ≥ 1 / k`, decide whether `λ_min(H_fix(h)) ≤ a` (YES) or `λ_min(H_fix(h)) ≥ b` (NO). -/
noncomputable def fixedExchangeChain : PromiseProblem (List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ) where
  yes := { ⟨h, a, b, k⟩ | 0 < h.length ∧
    (∀ f ∈ h, f.1 ^ 2 + f.2.1 ^ 2 + f.2.2 ^ 2 < 4) ∧
    0 < k ∧ (a : ℝ) + (k : ℝ)⁻¹ ≤ b ∧
    ∃ ψ : Qubits h.length, ‖ψ‖ = 1 ∧ (star ψ.ofLp ⬝ᵥ (fixedExchangeHam h *ᵥ ψ.ofLp)).re ≤ (a : ℝ) }
  no  := { ⟨h, a, b, k⟩ | 0 < h.length ∧
    (∀ f ∈ h, f.1 ^ 2 + f.2.1 ^ 2 + f.2.2 ^ 2 < 4) ∧
    0 < k ∧ (a : ℝ) + (k : ℝ)⁻¹ ≤ b ∧
    ∀ ψ : Qubits h.length, ‖ψ‖ = 1 → (b : ℝ) ≤ (star ψ.ofLp ⬝ᵥ (fixedExchangeHam h *ᵥ ψ.ofLp)).re }
  disjoint := by
    rw [Set.disjoint_left]
    rintro ⟨h, a, b, k⟩ ⟨_, _, hk, hgap, ψ, hψ, hle⟩ ⟨_, _, _, _, hge⟩
    exact not_lt.mpr ((hge ψ hψ).trans hle)
      (lt_of_lt_of_le (lt_add_of_pos_right _ (inv_pos.mpr (Nat.cast_pos.mpr hk))) hgap)

/-- Statement of `PromiseQMA (2/3) (1/3)`-completeness for Part II, including the fixed-background
    property: for every `PromiseQMA` problem there is a polynomial-time many-one reduction whose
    output chain length and all local fields outside the single-qubit `Z` fields on core port
    sites `j ≡ 0 (mod 13)` depend only on the input length `|(enc x)|`. -/
def FixedExchangeChainIsQMAComplete : Prop :=
  fixedExchangeChain ∈ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) encFixedExchange ∧
  ∀ {α : Type} (enc : α ↪ List Bool) (P : PromiseProblem α),
    P ∈ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc →
      ∃ f : α → List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ,
        ComputableInPolyTime f enc encFixedExchange ∧
        (∀ x ∈ P.yes, f x ∈ fixedExchangeChain.yes) ∧
        (∀ x ∈ P.no, f x ∈ fixedExchangeChain.no) ∧
        (∀ x y : α, (enc x).length = (enc y).length →
          (f x).1.length = (f y).1.length ∧
          ∀ j : ℕ,
            ((f x).1.getD j (0, 0, 0)).1 = ((f y).1.getD j (0, 0, 0)).1 ∧
            ((f x).1.getD j (0, 0, 0)).2.1 = ((f y).1.getD j (0, 0, 0)).2.1 ∧
            (j % 13 ≠ 0 → ((f x).1.getD j (0, 0, 0)).2.2 = ((f y).1.getD j (0, 0, 0)).2.2))

end QMA1D.Statement
