# The Local Hamiltonian Problem on a Line of Qubits is QMA-Complete

Lean 4 formalization of $`\mathrm{QMA}`$-completeness for the 2-local Hamiltonian problem on an open 1D chain of qubits, formalized in `cslib-frontier` (`PromiseQMA (2/3) (1/3)` under deterministic polynomial-time many-one reductions).

On an open chain of $`n`$ qubits with Pauli operators $`X_j, Y_j, Z_j`$ on site $`j \in \{0, \dots, n-1\}`$, consider the nearest-neighbor XYZ-plus-fields Hamiltonian

```math
H(J, h) = \sum_{j=0}^{n-2} \bigl(J_j^X X_j X_{j+1} + J_j^Y Y_j Y_{j+1} + J_j^Z Z_j Z_{j+1}\bigr) + \sum_{j=0}^{n-1} \bigl(h_j^X X_j + h_j^Y Y_j + h_j^Z Z_j\bigr).
```

## Main Theorems

> **Theorem 1 (Part I — Polynomial-Strength Nearest-Neighbor XYZ Chain).**
> Given rational nearest-neighbor couplings $`J_j \in ℚ^3`$, rational local fields $`h_j \in ℚ^3`$, thresholds $`a, b \in ℚ`$, and a unary parameter $`k \in ℕ_{\gt 0}`$ satisfying $`|J_j^\alpha|, |h_j^\alpha| \le k`$ for all $`\alpha \in \{X, Y, Z\}`$ and $`b - a \ge 1/k`$, deciding whether $`\lambda_{\min}(H(J, h)) \le a`$ or $`\lambda_{\min}(H(J, h)) \ge b`$ is $`\mathrm{QMA}`$-complete.

> **Theorem 2 (Part II — Fixed Period-13 Ferromagnetic Exchange with Constant-Strength Local Fields).**
> Fix the repeating period-13 ferromagnetic exchange pattern on bond $`(j, j+1)`$, determined by $`j \bmod 13`$:
>
> ```math
> (XYZ,\; XYZ,\; Z,\; XYZ,\; XZ,\; XYZ,\; XY,\; XYZ,\; YZ,\; XYZ,\; XZ,\; XYZ,\; X),
> ```
>
> where each listed Pauli label sets the corresponding nearest-neighbor coupling(s) to $`-1`$ and all unlisted couplings to $`0`$ (e.g. $`XZ`$ means $`-X_j X_{j+1} - Z_j Z_{j+1}`$), giving $`H_{\mathrm{fix}}(h)`$.
> Given rational local fields $`h_j \in ℚ^3`$ of constant strength $`\lVert h_j \rVert_2 \lt 2`$ (i.e. $`(h_j^X)^2 + (h_j^Y)^2 + (h_j^Z)^2 \lt 4`$), thresholds $`a, b \in ℚ`$, and a unary inverse-gap parameter $`k \in ℕ_{\gt 0}`$ with $`b - a \ge 1/k`$, deciding whether $`\lambda_{\min}(H_{\mathrm{fix}}(h)) \le a`$ or $`\lambda_{\min}(H_{\mathrm{fix}}(h)) \ge b`$ is $`\mathrm{QMA}`$-complete.
> Moreover, for every `PromiseQMA (2/3) (1/3)` problem there is a polynomial-time many-one reduction whose output chain length $`n`$ and every local field component other than the single-qubit $`Z`$ fields $`h_j^Z`$ on sites $`j \equiv 0 \pmod{13}`$ depend only on the input length.

## Where to Find It in Lean

- **Standalone statements:** [`QMA1D/Statement.lean`](QMA1D/Statement.lean) — imports **only** `cslib-frontier` (zero internal `QMA1D.*` imports) and defines:
  - Part I: [`xyzChain`](QMA1D/Statement.lean#L60-L75) and [`XYZChainIsQMAComplete`](QMA1D/Statement.lean#L78-L82).
  - Part II: [`fixedExchangeBond`](QMA1D/Statement.lean#L88-L102), [`fixedExchangeChain`](QMA1D/Statement.lean#L117-L130), and [`FixedExchangeChainIsQMAComplete`](QMA1D/Statement.lean#L136-L149).
- **Unconditional proofs:** [`QMA1D/Main.lean`](QMA1D/Main.lean) — proves both statements unconditionally (no `sorry`s, standard Lean axioms only):
  - [`QMA1D.Main.part1_QMAComplete`](QMA1D/Main.lean#L25-L26) `: QMA1D.Statement.XYZChainIsQMAComplete`
  - [`QMA1D.Main.part2_QMAComplete`](QMA1D/Main.lean#L32-L33) `: QMA1D.Statement.FixedExchangeChainIsQMAComplete`

## Building and Verifying

### Prerequisites

Install [elan](https://github.com/leanprover/elan) (the Lean 4 toolchain manager). The repository pins the exact toolchain (`leanprover/lean4:v4.36.0`) in [`lean-toolchain`](lean-toolchain) and all dependency revisions in [`lake-manifest.json`](lake-manifest.json).

### Compile

```bash
# Download prebuilt Mathlib oleans (recommended to avoid building Mathlib from source)
lake exe cache get

# Build the entire formalization
lake build
```

To build only the standalone statements or the main theorems:

```bash
lake build QMA1D.Statement
lake build QMA1D.Main
```

### Verify Axioms

After building, you can confirm that both main theorems depend only on the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake env lean --stdin <<'EOF'
import QMA1D.Main
#print axioms QMA1D.Main.part1_QMAComplete
#print axioms QMA1D.Main.part2_QMAComplete
EOF
```
