import QMA1D.Statement
import QMA1D.StatementEquiv
import QMA1D.Part2Main

/-!
# Main Theorems: QMA-Completeness of the 1D Qubit-Chain Local Hamiltonian Problem

Unconditionally proves both standalone statements from `QMA1D/Statement.lean`
(no `sorry`s, standard Lean axioms `propext`, `Classical.choice`, `Quot.sound` only):

1. `QMA1D.Main.part1_QMAComplete : QMA1D.Statement.XYZChainIsQMAComplete`
   — Part I: Open 1D qubit chains with nearest-neighbor XYZ couplings and local magnetic fields
   with polynomially bounded rational coefficients.
2. `QMA1D.Main.part2_QMAComplete : QMA1D.Statement.FixedExchangeChainIsQMAComplete`
   — Part II: Open 1D qubit chains with the fixed repeating period-13 ferromagnetic `-1`
   exchange pattern and constant-strength local magnetic fields (`‖h_j‖₂ < 2`), where moreover
   all instance dependence for a given input length is confined solely to single-qubit `Z`
   fields on core port sites `j ≡ 0 (mod 13)`.
-/

namespace QMA1D.Main

/-- Part I: Open 1D XYZ-plus-fields qubit chains with polynomially bounded rational coefficients
    are `PromiseQMA (2/3) (1/3)`-complete in `cslib-frontier`. -/
theorem part1_QMAComplete : QMA1D.Statement.XYZChainIsQMAComplete :=
  xyzChain_QMAComplete

/-- Part II: Open 1D qubit chains with fixed period-13 ferromagnetic `-1` exchange and
    constant-strength local fields (`‖h_j‖₂ < 2`) are `PromiseQMA (2/3) (1/3)`-complete in
    `cslib-frontier`, with all instance dependence confined to single-qubit `Z` fields on
    sites `j ≡ 0 (mod 13)`. -/
theorem part2_QMAComplete : QMA1D.Statement.FixedExchangeChainIsQMAComplete :=
  QMA1D.Part2.fixedExchangeChain_QMAComplete

end QMA1D.Main
