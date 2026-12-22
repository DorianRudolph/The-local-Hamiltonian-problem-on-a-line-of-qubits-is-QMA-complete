import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Basic Definitions for 1D Qubit Chains (Part I of ai-8)

This module defines:
- Single-qubit Pauli matrices `I₂`, `pauliX`, `pauliY`, `pauliZ` and ladder operators `σMinus`, `σPlus`.
- Multi-qubit operators and the `XYZChain` Hamiltonian structure (Eq. `eq:xyz`).
- Isometries, matrix compression `compress W O = Wᴴ * O * W`, spectral norm `opNorm`,
  and ground energy `Emin` (Rayleigh–Ritz infimum).
- Normalized $d=8$ nearest-neighbor input chains (`HNNInput`).
-/

namespace QMA1D

open Matrix Complex

/-- Single-qubit Pauli identity `I₂`. -/
def I₂ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]

/-- Single-qubit Pauli `X` matrix. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Single-qubit Pauli `Y` matrix. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -I; I, 0]

/-- Single-qubit Pauli `Z` matrix. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Single-qubit lowering operator `σ⁻ = (X + iY)/2 = |0⟩⟨1|`. -/
def σMinus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]

/-- Single-qubit raising operator `σ⁺ = (X - iY)/2 = |1⟩⟨0|`. -/
def σPlus : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]

lemma pauliX_hermitian : pauliX.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, conjTranspose]

lemma pauliY_hermitian : pauliY.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, conjTranspose]

lemma pauliZ_hermitian : pauliZ.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, conjTranspose]

lemma σMinus_eq : σMinus = ((1 / 2 : ℂ) • (pauliX + I • pauliY)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [σMinus, pauliX, pauliY] <;> ring

lemma σPlus_eq_conjTranspose : σPlus = σMinusᴴ := by
  ext i j
  fin_cases i <;> fin_cases j <;> (simp [σPlus, σMinus, conjTranspose])

/-- Pauli axis index `{X, Y, Z}`. -/
inductive PauliAxis : Type
  | X | Y | Z
  deriving DecidableEq, Repr

instance : Fintype PauliAxis where
  elems := {.X, .Y, .Z}
  complete := by intro a; cases a <;> decide

/-- The `2 × 2` Pauli matrix corresponding to a `PauliAxis`. -/
def pauliMat : PauliAxis → Matrix (Fin 2) (Fin 2) ℂ
  | .X => pauliX
  | .Y => pauliY
  | .Z => pauliZ

theorem pauliMat_isHermitian (a : PauliAxis) : (pauliMat a).IsHermitian := by
  cases a
  · exact pauliX_hermitian
  · exact pauliY_hermitian
  · exact pauliZ_hermitian

/-- An open 1D chain Hamiltonian in XYZ-plus-fields form (Eq. `eq:xyz`):
`H = c • I + ∑_{j=0}^{N-2} ∑_{a ∈ {X,Y,Z}} J_j^a σ_j^a σ_{j+1}^a + ∑_{j=0}^{N-1} h_j ⋅ σ_j`. -/
structure XYZChain (N : ℕ) where
  /-- Global scalar shift `c ∈ ℝ`. -/
  scalar : ℝ
  /-- Nearest-neighbor exchange couplings `J_j^a` on bond `(j, j+1)`. -/
  exchange : Fin (N - 1) → PauliAxis → ℝ
  /-- Local single-qubit magnetic field `h_j^a` on qubit `j`. -/
  field : Fin N → PauliAxis → ℝ

instance {N : ℕ} : Nonempty (XYZChain N) :=
  ⟨⟨0, fun _ _ => 0, fun _ _ => 0⟩⟩

/-- Abstract representation of an `m × n` complex matrix as an isometry: `Wᴴ * W = 1`. -/
structure Isometry (D d : ℕ) where
  mat : Matrix (Fin D) (Fin d) ℂ
  is_iso : matᴴ * mat = 1

/-- Canonical coordinate embedding `Isometry D d` whenever `d ≤ D`. -/
def isometryOfLe {D d : ℕ} (h : d ≤ D) : Isometry D d where
  mat := Matrix.of fun i j => if i.1 = j.1 then 1 else 0
  is_iso := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have hj₁ : j₁.1 < D := Nat.lt_of_lt_of_le j₁.2 h
    rw [Finset.sum_eq_single ⟨j₁.1, hj₁⟩]
    · simp only [↓reduceIte, star_one, one_mul]
      by_cases h12 : j₁ = j₂
      · subst h12; simp
      · have hne : j₁.1 ≠ j₂.1 := fun h' => h12 (Fin.ext h')
        simp [hne, h12]
    · intro i _ hi
      have hne : i.1 ≠ j₁.1 := fun h' => hi (Fin.ext h')
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem

/-- Orthogonal projector `P = W * Wᴴ` onto `im W`. -/
def Isometry.proj {D d : ℕ} (W : Isometry D d) : Matrix (Fin D) (Fin D) ℂ :=
  W.mat * W.matᴴ

/-- Orthogonal complement projector `Q = 1 - W * Wᴴ`. -/
def Isometry.perpProj {D d : ℕ} (W : Isometry D d) : Matrix (Fin D) (Fin D) ℂ :=
  1 - W.proj

/-- Matrix compression `O ↦ Wᴴ * O * W` onto `im W`. -/
def compress {D d : ℕ} (W : Isometry D d) (O : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  W.matᴴ * O * W.mat

/-- Euclidean inner product on `ι → ℂ` (bra-ket `⟨ψ, φ⟩`). -/
noncomputable def innerVec {ι : Type*} [Fintype ι] (ψ φ : ι → ℂ) : ℂ :=
  ∑ i : ι, star (ψ i) * φ i

/-- Rayleigh quotient `⟨ψ, H ψ⟩` as a real number (for Hermitian `H`). -/
noncomputable def rayleigh {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) (ψ : ι → ℂ) : ℝ :=
  (innerVec ψ (H.mulVec ψ)).re

/-- Squared Euclidean norm `‖ψ‖²`. -/
noncomputable def vecNormSq {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : ℝ :=
  (innerVec ψ ψ).re

/-- Minimum eigenvalue `Emin(H)` defined via the Rayleigh–Ritz variational formula. -/
noncomputable def Emin {ι : Type*} [Fintype ι] (H : Matrix ι ι ℂ) : ℝ :=
  sInf { r : ℝ | ∃ ψ : ι → ℂ, vecNormSq ψ = 1 ∧ r = rayleigh H ψ }

/-- Operator (spectral) norm `‖M‖ = sup_{‖ψ‖=1} ‖M ψ‖`. -/
noncomputable def opNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ ℂ) : ℝ :=
  sSup { r : ℝ | ∃ ψ : κ → ℂ, vecNormSq ψ = 1 ∧ r = Real.sqrt (vecNormSq (M.mulVec ψ)) }

/-- Loewner order `A ≤ B` for Hermitian matrices: `B - A` is positive semidefinite. -/
def matLe {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) : Prop :=
  ∀ ψ : ι → ℂ, rayleigh A ψ ≤ rayleigh B ψ

/-- Normalized `d = 8` nearest-neighbor input chain `K = ∑_{e=0}^{n-2} K_e`
from Hallgren–Nagaj–Narayanaswami (Section 1.2). -/
structure HNNInput where
  /-- Number of 8-state qudit sites (`n ≥ 2`). -/
  n : ℕ
  hn : 2 ≤ n
  /-- Nearest-neighbor `64 × 64` Hermitian bond terms `K_e`. -/
  bond : Fin (n - 1) → Matrix (Fin 64) (Fin 64) ℂ
  bond_herm : ∀ e, (bond e).IsHermitian
  bond_norm : ∀ e, opNorm (bond e) ≤ 1
  /-- Promise thresholds `a < b` with `δ = b - a ∈ (0, 1]`. -/
  a : ℝ
  b : ℝ
  hδ_pos : 0 < b - a
  hδ_le : b - a ≤ 1

/-- The promise gap `δ = b - a`. -/
def HNNInput.δ (inp : HNNInput) : ℝ := inp.b - inp.a

/-- Computational-basis configurations of an open chain. -/
abbrev SpinConfig (d n : ℕ) := Fin n → Fin d

/-- Convert configurations to the matrix indices used by the variational toolkit. -/
noncomputable def spinBasis (d n : ℕ) : SpinConfig d n ≃ Fin (d ^ n) :=
  Fintype.equivFinOfCardEq (by simp [SpinConfig])

/-- Matrix of a local operator tensored with identity off its support. -/
noncomputable def localMatrix {d n : ℕ} {ι : Type*} (support : Finset (Fin n))
    (restrict : SpinConfig d n → ι) (M : Matrix ι ι ℂ) :
    Matrix (SpinConfig d n) (SpinConfig d n) ℂ :=
  Matrix.of fun x y =>
    if ∀ j ∉ support, x j = y j then M (restrict x) (restrict y) else 0

theorem localMatrix_isHermitian {d n : ℕ} {ι : Type*} (support : Finset (Fin n))
    (restrict : SpinConfig d n → ι) {M : Matrix ι ι ℂ} (hM : M.IsHermitian) :
    (localMatrix support restrict M).IsHermitian := by
  classical
  unfold Matrix.IsHermitian at hM ⊢
  ext x y
  have hxy : (∀ j ∉ support, y j = x j) ↔ ∀ j ∉ support, x j = y j :=
    ⟨fun h j hj => (h j hj).symm, fun h j hj => (h j hj).symm⟩
  have hEntry := congrFun (congrFun hM (restrict x)) (restrict y)
  simp only [Matrix.conjTranspose_apply, localMatrix, Matrix.of_apply, hxy, apply_ite,
    star_zero]
  rw [← Matrix.conjTranspose_apply, hEntry]
  split_ifs <;> rfl

/-- Left endpoint of an open-chain bond. -/
def bondLeft {n : ℕ} (e : Fin (n - 1)) : Fin n :=
  ⟨e, by omega⟩

/-- Right endpoint of an open-chain bond. -/
def bondRight {n : ℕ} (e : Fin (n - 1)) : Fin n :=
  ⟨e + 1, by omega⟩

noncomputable def embedSite {d n : ℕ} (j : Fin n) (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (SpinConfig d n) (SpinConfig d n) ℂ :=
  localMatrix {j} (fun x => x j) M

noncomputable def embedBond {d n : ℕ} (e : Fin (n - 1))
    (M : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (SpinConfig d n) (SpinConfig d n) ℂ :=
  localMatrix {bondLeft e, bondRight e} (fun x => (x (bondLeft e), x (bondRight e))) M

/-- Total Hamiltonian obtained by inserting each input bond at its adjacent sites. -/
noncomputable def HNNInput.totalHamiltonian (inp : HNNInput) :
    Matrix (Fin (8 ^ inp.n)) (Fin (8 ^ inp.n)) ℂ :=
  Matrix.reindex (spinBasis 8 inp.n) (spinBasis 8 inp.n)
    (∑ e : Fin (inp.n - 1),
      embedBond e (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (inp.bond e)))

open scoped Kronecker in
/-- The physical XYZ Hamiltonian, with two-site and one-site terms in the computational basis. -/
noncomputable def XYZChain.toMatrix {N : ℕ} (H : XYZChain N) :
    Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  Matrix.reindex (spinBasis 2 N) (spinBasis 2 N)
    ((H.scalar : ℂ) • 1 +
      (∑ e : Fin (N - 1), ∑ a : PauliAxis,
        (H.exchange e a : ℂ) • embedBond e (pauliMat a ⊗ₖ pauliMat a)) +
      (∑ j : Fin N, ∑ a : PauliAxis, (H.field j a : ℂ) • embedSite j (pauliMat a)))

private theorem isHermitian_sum {ι κ : Type*} (s : Finset κ)
    (M : κ → Matrix ι ι ℂ) (h : ∀ i ∈ s, (M i).IsHermitian) :
    (∑ i ∈ s, M i).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro x y
  simp only [Matrix.sum_apply, star_sum]
  exact Finset.sum_congr rfl fun i hi => (h i hi).apply x y

theorem HNNInput.totalHamiltonian_isHermitian (inp : HNNInput) :
    inp.totalHamiltonian.IsHermitian := by
  unfold HNNInput.totalHamiltonian
  apply Matrix.IsHermitian.reindex
  apply isHermitian_sum
  intro e _
  apply localMatrix_isHermitian
  exact (inp.bond_herm e).reindex _

open scoped Kronecker in
theorem XYZChain.toMatrix_isHermitian {N : ℕ} (H : XYZChain N) :
    H.toMatrix.IsHermitian := by
  unfold XYZChain.toMatrix
  apply Matrix.IsHermitian.reindex
  apply Matrix.IsHermitian.add
  · apply Matrix.IsHermitian.add
    · exact Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])
    · apply isHermitian_sum
      intro e _
      apply isHermitian_sum
      intro a _
      apply Matrix.IsHermitian.smul _ (by simp [IsSelfAdjoint])
      apply localMatrix_isHermitian
      simp [Matrix.IsHermitian, conjTranspose_kronecker, (pauliMat_isHermitian a).eq]
  · apply isHermitian_sum
    intro j _
    apply isHermitian_sum
    intro a _
    exact (localMatrix_isHermitian _ _ (pauliMat_isHermitian a)).smul
      (by simp [IsSelfAdjoint])

end QMA1D
