import QMA1D.ParentGeometry
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Step 1: Encoding One 8-State Qudit in 7 Qubits (`Data` Block, Section 3 of ai-8)

This module formalizes Section 3 (`sec:block`):
- The 2-qubit singlet projector `|ψ⁻⟩⟨ψ⁻| = (1/4)(I - X⊗X - Y⊗Y - Z⊗Z)`.
- The 7-qubit parent Hamiltonian `H_p` (Eq. `eq:parent`) in nearest-neighbor XYZ form,
  its 8-dimensional symmetric kernel `S = Sym^7(ℂ²)` spanned by Dicke states `|D_0⟩,...,|D_7⟩`,
  and its positive spectral gap `γ_data > 0`.
- Endpoint compression identity `W_dataᴴ σ_1^a W_data = W_dataᴴ σ_7^a W_data = σ̄^a`.
- The boundary contact operator `A = (2 + i)I + (5/4) X̄ + i (3/4) Ȳ` (Eq. `eq:data-contact`).
- Lemma `lem:finite-block` (`lem_finite_block`): the 64 Hermitian moments
  `N_s = (Aᴴ)^s * A^s` (`0 ≤ s ≤ 63`) form a real basis of `Herm(ℂ⁸)`.
-/

namespace QMA1D

open Matrix Complex
open scoped Kronecker

section SingletAndParent

/-- Two-qubit singlet projector `|ψ⁻⟩⟨ψ⁻|` in the computational basis `{|00⟩, |01⟩, |10⟩, |11⟩}`. -/
noncomputable def singletProj : Matrix (Fin 4) (Fin 4) ℂ :=
  (1 / 2 : ℂ) • !![0, 0, 0, 0; 0, 1, -1, 0; 0, -1, 1, 0; 0, 0, 0, 0]

/-- Explicit XYZ decomposition of the singlet projector:
`|ψ⁻⟩⟨ψ⁻| = (1/4)(I - X⊗X - Y⊗Y - Z⊗Z)` (Section 3.1). -/
lemma singletProj_eq_xyz :
    Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm singletProj = (1 / 4 : ℂ) •
      (1 - (pauliX ⊗ₖ pauliX) - (pauliY ⊗ₖ pauliY) - (pauliZ ⊗ₖ pauliZ)) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [singletProj, pauliX, pauliY, pauliZ, kroneckerMap, finProdFinEquiv] <;>
    norm_num

/-- The 7-qubit parent Hamiltonian `H_p` (Eq. `eq:parent`) as a nearest-neighbor XYZ chain
with `exchange j a = -1/4` for all `j : Fin 6`, `a : PauliAxis`, `field = 0`, `scalar = 6/4`. -/
noncomputable def dataParentChain : XYZChain 7 where
  scalar := 6 / 4
  exchange := fun _ _ => -1 / 4
  field := fun _ _ => 0

private def dickeCount (j : Fin 8) : ℕ := Nat.choose 7 j

private noncomputable def dickeScale (j : Fin 8) : ℂ :=
  (Real.sqrt (dickeCount j : ℝ) : ℂ)

private theorem dickeScale_pos (j : Fin 8) : 0 < Real.sqrt (dickeCount j : ℝ) := by
  have h : 0 < dickeCount j := Nat.choose_pos (by have := j.isLt; omega)
  exact Real.sqrt_pos.mpr (by exact_mod_cast h)

private theorem dickeScale_ne (j : Fin 8) : dickeScale j ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (dickeScale_pos j).ne'

private def configWeight (x : SpinConfig 2 7) : ℕ :=
  (Finset.univ.filter fun p => x p = 1).card

private theorem dickeCount_eq :
    ∀ j : Fin 8, (Finset.univ.filter fun x : SpinConfig 2 7 => configWeight x = j.val).card =
      dickeCount j := by
  decide +kernel

private noncomputable def dickeEntry (x : SpinConfig 2 7) (j : Fin 8) : ℂ :=
  if configWeight x = j.val then (dickeScale j)⁻¹ else 0

/-- The data isometry with the eight normalized Dicke states as its columns. -/
noncomputable def W_data : Isometry 128 8 where
  mat := Matrix.of fun x j => dickeEntry ((spinBasis 2 7).symm x) j
  is_iso := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
    have hsum : (∑ x : Fin 128, star (dickeEntry ((spinBasis 2 7).symm x) i) *
        dickeEntry ((spinBasis 2 7).symm x) j) =
        ∑ x : SpinConfig 2 7, star (dickeEntry x i) * dickeEntry x j :=
      Equiv.sum_comp (spinBasis 2 7).symm (fun x => star (dickeEntry x i) * dickeEntry x j)
    rw [hsum]
    by_cases hij : i = j
    · subst j
      simp only [ite_true, dickeEntry, apply_ite, star_zero, ite_mul, zero_mul, mul_zero]
      rw [← Finset.sum_filter]
      have hs : dickeScale i * dickeScale i = (dickeCount i : ℂ) := by
        rw [dickeScale, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
      have hsStar : star (dickeScale i) = dickeScale i := by simp [dickeScale]
      calc
        _ = ∑ _x ∈ (Finset.univ.filter fun x : SpinConfig 2 7 => configWeight x = i.val),
            star ((dickeScale i)⁻¹) * (dickeScale i)⁻¹ := by
          refine Finset.sum_congr rfl (fun x hx => ?_)
          simp only [(Finset.mem_filter.mp hx).2, ite_true]
        _ = 1 := by
          rw [Finset.sum_const, nsmul_eq_mul, dickeCount_eq, star_inv₀, hsStar, ← hs]
          field_simp [dickeScale_ne i]
    · rw [ite_eq_right hij, Finset.sum_eq_zero]
      intro x _
      unfold dickeEntry
      split_ifs with hi hj
      · exact (hij (Fin.ext (hi.symm.trans hj))).elim
      all_goals simp

private def dickeLower (i j : Fin 8) : ℤ :=
  if i.val + 1 = j.val then 8 - (j.val : ℤ) else 0

private def dickeUpper (i j : Fin 8) : ℤ :=
  if i.val = j.val + 1 then (j.val : ℤ) + 1 else 0

/-- Dicke-basis matrices of the averaged collective Pauli operators. The two
off-diagonal formulas change from Hamming-weight sums to normalized Dicke states. -/
noncomputable def compressedPauli (a : PauliAxis) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j =>
    match a with
    | .X => (dickeScale i / dickeScale j) * ((dickeLower i j + dickeUpper i j : ℤ) : ℂ) / 7
    | .Y => (dickeScale i / dickeScale j) * I * ((dickeUpper i j - dickeLower i j : ℤ) : ℂ) / 7
    | .Z => if i = j then (7 - 2 * (j.val : ℂ)) / 7 else 0

/-- Single-qubit Pauli operator `σ_j^a` on qubit `j : Fin 7` of the 7-qubit Data block. -/
noncomputable def dataQubitPauli (j : Fin 7) (a : PauliAxis) : Matrix (Fin 128) (Fin 128) ℂ :=
  Matrix.reindex (spinBasis 2 7) (spinBasis 2 7) (embedSite j (pauliMat a))

private abbrev DataConfig := SpinConfig 2 7

private def configPerm (π : Equiv.Perm (Fin 7)) : Equiv.Perm DataConfig where
  toFun x := x ∘ π
  invFun x := x ∘ π.symm
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp

private theorem configWeight_perm (π : Equiv.Perm (Fin 7)) (x : DataConfig) :
    configWeight (configPerm π x) = configWeight x := by
  simp only [configWeight, Finset.card_filter]
  exact Equiv.sum_comp π (fun j => if x j = 1 then 1 else 0)

private noncomputable def dickeMatrix : Matrix DataConfig (Fin 8) ℂ := Matrix.of dickeEntry

private noncomputable def physicalCompress (M : Matrix DataConfig DataConfig ℂ) :
    Matrix (Fin 8) (Fin 8) ℂ :=
  compress W_data (Matrix.reindex (spinBasis 2 7) (spinBasis 2 7) M)

private theorem physicalCompress_eq (M : Matrix DataConfig DataConfig ℂ) :
    physicalCompress M = dickeMatrixᴴ * M * dickeMatrix := by
  let e := (spinBasis 2 7).symm
  change (dickeMatrix.submatrix e id)ᴴ * M.submatrix e e * dickeMatrix.submatrix e id = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e,
    Matrix.submatrix_mul_equiv _ _ _ e, Matrix.submatrix_id_id]

/-- In the computational basis a Pauli word sends each column to one output configuration. -/
private noncomputable def dataMonomial (output : DataConfig → DataConfig) (amp : DataConfig → ℂ) :
    Matrix DataConfig DataConfig ℂ :=
  Matrix.of fun x y => if x = output y then amp y else 0

private def spinOutput (a : PauliAxis) (b : Fin 2) : Fin 2 :=
  if a = .Z then b else 1 - b

private def spinSign (a : PauliAxis) (b : Fin 2) : ℤ :=
  if a = .X ∨ b = 0 then 1 else -1

private noncomputable def spinPhase : PauliAxis → ℂ
  | .Y => I
  | _ => 1

private theorem pauliMat_monomial (a : PauliAxis) (x y : Fin 2) :
    pauliMat a x y = if x = spinOutput a y then spinPhase a * (spinSign a y : ℂ) else 0 := by
  cases a <;> fin_cases x <;> fin_cases y <;>
    norm_num [pauliMat, pauliX, pauliY, pauliZ, spinOutput, spinPhase, spinSign]

private def siteOutput (p : Fin 7) (a : PauliAxis) (x : DataConfig) : DataConfig :=
  Function.update x p (spinOutput a (x p))

private theorem embedSite_monomial (p : Fin 7) (a : PauliAxis) :
    embedSite p (pauliMat a) =
      dataMonomial (siteOutput p a) (fun y => spinPhase a * (spinSign a (y p) : ℂ)) := by
  ext x y
  simp only [embedSite, localMatrix, Matrix.of_apply, dataMonomial, Finset.mem_singleton,
    pauliMat_monomial]
  by_cases hout : ∀ j, j ≠ p → x j = y j
  · by_cases hp : x p = spinOutput a (y p)
    · have hxy : x = siteOutput p a y :=
        Function.eq_update_iff.mpr ⟨hp, hout⟩
      rw [ite_eq_left hout, ite_eq_left hp, ite_eq_left hxy]
    · have hxy : x ≠ siteOutput p a y := fun h =>
        hp ((Function.eq_update_iff.mp h).1)
      rw [ite_eq_left hout, ite_eq_right hp, ite_eq_right hxy]
  · have hxy : x ≠ siteOutput p a y := fun h =>
      hout ((Function.eq_update_iff.mp h).2)
    rw [ite_eq_right hout, ite_eq_right hxy]

private def weightSum (output : DataConfig → DataConfig) (sgn : DataConfig → ℤ)
    (i j : Fin 8) : ℤ :=
  ∑ y : DataConfig, if configWeight y = j.val ∧ configWeight (output y) = i.val then sgn y else 0

private theorem physicalCompress_word (output : DataConfig → DataConfig)
    (sgn : DataConfig → ℤ) (phase : ℂ) (i j : Fin 8) :
    physicalCompress (dataMonomial output (fun y => phase * (sgn y : ℂ))) i j =
      (dickeScale i)⁻¹ * (dickeScale j)⁻¹ * phase * (weightSum output sgn i j : ℂ) := by
  rw [physicalCompress_eq]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dickeMatrix, Matrix.of_apply,
    dataMonomial, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  unfold weightSum
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : configWeight y = j.val <;> by_cases hx : configWeight (output y) = i.val <;>
    simp [dickeEntry, hy, hx, dickeScale]
  ring

private theorem configWeight_update (p : Fin 7) (y : DataConfig) (b : Fin 2) :
    configWeight (Function.update y p b) = configWeight y - (y p).val + b.val := by
  have hbit (v : Fin 2) : (if v = 1 then 1 else 0 : ℕ) = v.val := by
    fin_cases v <;> decide
  simp only [configWeight, Finset.card_filter, hbit]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ p),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ p), Function.update_self]
  have hrest : (∑ k ∈ Finset.univ.erase p, (Function.update y p b k).val) =
      ∑ k ∈ Finset.univ.erase p, (y k).val := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  rw [hrest, Nat.add_sub_cancel]

private def firstPair (x : DataConfig) : Fin 2 × Fin 2 := (x 0, x 1)

private def firstBondOutput (a : PauliAxis) (x : DataConfig) : DataConfig :=
  siteOutput 0 a (siteOutput 1 a x)

private def firstBondSign (a : PauliAxis) (x : DataConfig) : ℤ :=
  spinSign a (x 0) * spinSign a (x 1)

private theorem firstBondOutput_eq_iff (a : PauliAxis) (x y : DataConfig) :
    x = firstBondOutput a y ↔
      (∀ j, j ≠ 0 → j ≠ 1 → x j = y j) ∧
        x 0 = spinOutput a (y 0) ∧ x 1 = spinOutput a (y 1) := by
  have h01 : (0 : Fin 7) ≠ 1 := by decide
  have h10 : (1 : Fin 7) ≠ 0 := by decide
  constructor
  · intro h
    subst x
    refine ⟨fun j hj₀ hj₁ => ?_, ?_, ?_⟩
    · simp [firstBondOutput, siteOutput, Function.update_of_ne hj₀, Function.update_of_ne hj₁]
    · simp [firstBondOutput, siteOutput]
    · simp [firstBondOutput, siteOutput]
  · rintro ⟨hout, h₀, h₁⟩
    funext j
    by_cases hj₀ : j = 0
    · subst j
      simpa [firstBondOutput, siteOutput, Function.update_of_ne h01] using h₀
    · by_cases hj₁ : j = 1
      · subst j
        simpa [firstBondOutput, siteOutput, Function.update_of_ne h10] using h₁
      · simpa [firstBondOutput, siteOutput, Function.update_of_ne hj₀,
          Function.update_of_ne hj₁] using hout j hj₀ hj₁

private theorem firstBond_monomial (a : PauliAxis) :
    embedBond (d := 2) (n := 7) 0 (pauliMat a ⊗ₖ pauliMat a) =
      dataMonomial (firstBondOutput a) (fun y => spinPhase a ^ 2 * (firstBondSign a y : ℂ)) := by
  ext x y
  have hl : bondLeft (0 : Fin 6) = (0 : Fin 7) := rfl
  have hr : bondRight (0 : Fin 6) = (1 : Fin 7) := rfl
  simp only [embedBond, localMatrix, Matrix.of_apply, Finset.mem_insert, Finset.mem_singleton,
    not_or, and_imp, hl, hr, Matrix.kronecker_apply, pauliMat_monomial, dataMonomial,
    firstBondOutput_eq_iff, firstBondSign, Int.cast_mul, pow_two]
  by_cases hout : ∀ j : Fin 7, j ≠ 0 → j ≠ 1 → x j = y j <;>
    by_cases h₀ : x 0 = spinOutput a (y 0) <;> by_cases h₁ : x 1 = spinOutput a (y 1) <;>
    simp [hout, h₀, h₁, pow_two] <;> ring

private def pairCount (j : Fin 8) (b : Fin 2 × Fin 2) : ℕ :=
  (Finset.univ.filter fun y : DataConfig => configWeight y = j.val ∧ firstPair y = b).card

private def pairBinomial (j : Fin 8) (b : Fin 2 × Fin 2) : ℕ :=
  if b.1.val + b.2.val ≤ j.val then Nat.choose 5 (j.val - b.1.val - b.2.val) else 0

private theorem pairCount_eq : ∀ j b, pairCount j b = pairBinomial j b := by
  decide +kernel

private def firstBondWeight (a : PauliAxis) (k : ℕ) (b : Fin 2 × Fin 2) : ℕ :=
  k - b.2.val + (spinOutput a b.2).val - b.1.val + (spinOutput a b.1).val

private def firstBondNumerator (a : PauliAxis) (i j : Fin 8) : ℤ :=
  ∑ b : Fin 2 × Fin 2, if firstBondWeight a j.val b = i.val then
    (pairBinomial j b : ℤ) * (spinSign a b.1 * spinSign a b.2) else 0

private theorem configWeight_firstBondOutput (a : PauliAxis) (y : DataConfig) :
    configWeight (firstBondOutput a y) = firstBondWeight a (configWeight y) (firstPair y) := by
  simp [firstBondOutput, firstPair, firstBondWeight, siteOutput, configWeight_update]

private theorem weightSum_firstBond (a : PauliAxis) (i j : Fin 8) :
    weightSum (firstBondOutput a) (firstBondSign a) i j = firstBondNumerator a i j := by
  let term (y : DataConfig) : ℤ :=
    if configWeight y = j.val ∧ configWeight (firstBondOutput a y) = i.val then firstBondSign a y else 0
  change (∑ y, term y) = _
  have hpartition : (∑ y, term y) =
      ∑ b : Fin 2 × Fin 2, ∑ y : DataConfig, if firstPair y = b then term y else 0 := by
    rw [Finset.sum_comm]
    simp
  rw [hpartition, firstBondNumerator]
  refine Finset.sum_congr rfl fun b _ => ?_
  let c : ℤ := if firstBondWeight a j.val b = i.val then spinSign a b.1 * spinSign a b.2 else 0
  have hc : (∑ y : DataConfig, if firstPair y = b then term y else 0) =
      ∑ y : DataConfig, if configWeight y = j.val ∧ firstPair y = b then c else 0 := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hp : firstPair y = b
    · by_cases hj : configWeight y = j.val
      · have hb₀ : y 0 = b.1 := congrArg Prod.fst hp
        have hb₁ : y 1 = b.2 := congrArg Prod.snd hp
        simp [term, configWeight_firstBondOutput, hp, hj, firstBondSign, c, hb₀, hb₁]
      · simp [hp, hj, term]
    · simp [hp]
  rw [hc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← pairCount, pairCount_eq]
  by_cases hb : firstBondWeight a j.val b = i.val <;> simp [c, hb]

private theorem physicalCompress_firstBond (a : PauliAxis) (i j : Fin 8) :
    physicalCompress (embedBond (d := 2) (n := 7) 0 (pauliMat a ⊗ₖ pauliMat a)) i j =
      (dickeScale i)⁻¹ * (dickeScale j)⁻¹ * spinPhase a ^ 2 * (firstBondNumerator a i j : ℂ) := by
  rw [firstBond_monomial, physicalCompress_word, weightSum_firstBond]

private def pauliNumerator (a : PauliAxis) (i j : Fin 8) : ℤ :=
  match a with
  | .X => (dickeCount i : ℤ) * (dickeLower i j + dickeUpper i j)
  | .Y => (dickeCount i : ℤ) * (dickeUpper i j - dickeLower i j)
  | .Z => if i = j then (dickeCount i : ℤ) * (7 - 2 * (j.val : ℤ)) else 0

private def siteCount (p : Fin 7) (j : Fin 8) (b : Fin 2) : ℕ :=
  (Finset.univ.filter fun y : DataConfig => configWeight y = j.val ∧ y p = b).card

private theorem siteCount_first :
    ∀ (j : Fin 8) (b : Fin 2),
      siteCount 0 j b = if b.val ≤ j.val then Nat.choose 6 (j.val - b.val) else 0 := by
  decide +kernel

private theorem siteCount_exact (p : Fin 7) (j : Fin 8) (b : Fin 2) :
    siteCount p j b = if b.val ≤ j.val then Nat.choose 6 (j.val - b.val) else 0 := by
  rw [← siteCount_first j b]
  simp only [siteCount, Finset.card_filter]
  rw [← Equiv.sum_comp (configPerm (Equiv.swap p 0))
    (fun y : DataConfig => if configWeight y = j.val ∧ y p = b then (1 : ℕ) else 0)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [configWeight_perm]
  change (if configWeight y = j.val ∧ y (Equiv.swap p 0 p) = b then 1 else 0) = _
  rw [Equiv.swap_apply_left]

private theorem weightSum_site (p : Fin 7) (a : PauliAxis) (i j : Fin 8) :
    weightSum (siteOutput p a) (fun y => spinSign a (y p)) i j =
      ∑ b : Fin 2, if j.val - b.val + (spinOutput a b).val = i.val then
        (siteCount p j b : ℤ) * spinSign a b else 0 := by
  unfold weightSum
  have hpartition : (∑ y : DataConfig,
      if configWeight y = j.val ∧ configWeight (siteOutput p a y) = i.val then spinSign a (y p) else 0) =
      ∑ b : Fin 2, ∑ y : DataConfig,
        if y p = b then
          if configWeight y = j.val ∧ configWeight (siteOutput p a y) = i.val then spinSign a (y p) else 0
        else 0 := by
    rw [Finset.sum_comm]
    simp
  rw [hpartition]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : j.val - b.val + (spinOutput a b).val = i.val
  · rw [ite_eq_left hb]
    have hsum : (∑ y : DataConfig, if y p = b then
          if configWeight y = j.val ∧ configWeight (siteOutput p a y) = i.val then spinSign a (y p) else 0
        else 0) = ∑ y : DataConfig, if configWeight y = j.val ∧ y p = b then spinSign a b else 0 := by
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hp : y p = b
      · by_cases hj : configWeight y = j.val <;> simp [hp, hj, siteOutput, configWeight_update, hb]
      · simp [hp]
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, siteCount]
  · rw [ite_eq_right hb]
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases hp : y p = b
    · by_cases hj : configWeight y = j.val <;> simp [hp, hj, siteOutput, configWeight_update, hb]
    · simp [hp]

private theorem pauliCount_arithmetic :
    ∀ (a : PauliAxis) (i j : Fin 8),
      7 * (∑ b : Fin 2, if j.val - b.val + (spinOutput a b).val = i.val then
        (if b.val ≤ j.val then (Nat.choose 6 (j.val - b.val) : ℤ) else 0) * spinSign a b else 0) =
        pauliNumerator a i j := by
  decide +kernel

private theorem pauliNumerator_exact (p : Fin 7) (a : PauliAxis) (i j : Fin 8) :
      7 * weightSum (siteOutput p a) (fun y => spinSign a (y p)) i j =
        pauliNumerator a i j := by
  simpa only [weightSum_site, siteCount_exact, apply_ite, Nat.cast_zero] using
    pauliCount_arithmetic a i j

private theorem dickeScale_mul_self (i : Fin 8) :
    dickeScale i * dickeScale i = (dickeCount i : ℂ) := by
  rw [dickeScale, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]

/-- Every data qubit has the same Pauli compression in the Dicke basis. -/
theorem dataQubitPauli_compression (p : Fin 7) (a : PauliAxis) :
    compress W_data (dataQubitPauli p a) = compressedPauli a := by
  ext i j
  change physicalCompress (embedSite p (pauliMat a)) i j = _
  rw [embedSite_monomial, physicalCompress_word]
  have hcount : (7 : ℂ) * (weightSum (siteOutput p a) (fun y => spinSign a (y p)) i j : ℂ) =
      (pauliNumerator a i j : ℂ) := by
    exact_mod_cast pauliNumerator_exact p a i j
  have hdiv : (weightSum (siteOutput p a) (fun y => spinSign a (y p)) i j : ℂ) =
      (pauliNumerator a i j : ℂ) / 7 := by
    rw [eq_div_iff (by norm_num : (7 : ℂ) ≠ 0), mul_comm, hcount]
  rw [hdiv]
  have hsi := dickeScale_mul_self i
  cases a <;> simp only [compressedPauli, Matrix.of_apply, spinPhase, pauliNumerator,
    Int.cast_mul, Int.cast_natCast, Int.cast_add, Int.cast_sub, ← hsi]
  case X => field_simp [dickeScale_ne i, dickeScale_ne j]
  case Y => field_simp [dickeScale_ne i, dickeScale_ne j]
  case Z =>
    by_cases hij : i = j
    · subst j
      simp only [ite_true, Int.cast_mul, Int.cast_sub, Int.cast_ofNat, Int.cast_natCast, ← hsi]
      field_simp [dickeScale_ne i]
    · simp [hij]

/-- The two endpoint Pauli compressions used for the contact operator. -/
theorem endpoint_compression (a : PauliAxis) :
    compress W_data (dataQubitPauli 0 a) = compressedPauli a ∧
    compress W_data (dataQubitPauli 6 a) = compressedPauli a :=
  ⟨dataQubitPauli_compression 0 a, dataQubitPauli_compression 6 a⟩

private def dataSwap (e : Fin 6) : Equiv.Perm DataConfig :=
  configPerm (Equiv.swap (bondLeft e) (bondRight e))

private noncomputable def dataBondMap (e : Fin 6) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ →ₗ[ℂ] Matrix DataConfig DataConfig ℂ where
  toFun := embedBond e
  map_add' A B := by
    ext x y
    simp only [embedBond, localMatrix, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c A := by
    ext x y
    simp only [embedBond, localMatrix, Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply]
    split_ifs <;> simp

private theorem dataBondMap_one (e : Fin 6) :
    dataBondMap e 1 = 1 := by
  ext x y
  change embedBond e 1 x y = _
  simp only [embedBond, localMatrix, Matrix.of_apply, Matrix.one_apply, Finset.mem_insert,
    Finset.mem_singleton, not_or, and_imp, Prod.mk.injEq]
  by_cases h : x = y
  · subst y
    simp
  · by_cases hout : ∀ j : Fin 7, j ≠ bondLeft e → j ≠ bondRight e → x j = y j
    · have hpair : ¬ (x (bondLeft e) = y (bondLeft e) ∧ x (bondRight e) = y (bondRight e)) := by
        rintro ⟨hl, hr⟩
        apply h
        funext j
        by_cases hj : j = bondLeft e
        · simpa only [hj] using hl
        · by_cases hk : j = bondRight e
          · simpa only [hk] using hr
          · exact hout j hj hk
      rw [ite_eq_left hout, ite_eq_right hpair, ite_eq_right h]
    · rw [ite_eq_right hout, ite_eq_right h]

private noncomputable def swapPairMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun u v => if v = u.swap then 1 else 0

private theorem dataBondMap_swap (e : Fin 6) :
    dataBondMap e swapPairMatrix = QMA1D.permutationMatrix (dataSwap e) := by
  ext x y
  let l : Fin 7 := bondLeft e
  let r : Fin 7 := bondRight e
  have hiff : y = dataSwap e x ↔
      (∀ j, j ≠ l → j ≠ r → x j = y j) ∧ (y l = x r ∧ y r = x l) := by
    constructor
    · intro h
      subst y
      refine ⟨fun j hl hr => ?_, ?_, ?_⟩
      · change x j = x (Equiv.swap l r j)
        rw [Equiv.swap_apply_of_ne_of_ne hl hr]
      · change x (Equiv.swap l r l) = x r
        rw [Equiv.swap_apply_left]
      · change x (Equiv.swap l r r) = x l
        rw [Equiv.swap_apply_right]
    · rintro ⟨hout, hl, hr⟩
      funext j
      change y j = x (Equiv.swap l r j)
      by_cases hj : j = l
      · simpa only [hj, Equiv.swap_apply_left] using hl
      · by_cases hk : j = r
        · simpa only [hk, Equiv.swap_apply_right] using hr
        · rw [Equiv.swap_apply_of_ne_of_ne hj hk]
          exact (hout j hj hk).symm
  change embedBond e swapPairMatrix x y = _
  simp only [embedBond, localMatrix, Matrix.of_apply, swapPairMatrix, Finset.mem_insert,
    Finset.mem_singleton, not_or, and_imp, Prod.swap_prod_mk, Prod.mk.injEq, QMA1D.permutationMatrix]
  simp only [hiff, ite_and, l, r]

private noncomputable def dataBondPenalty (e : Fin 6) : Matrix DataConfig DataConfig ℂ :=
  (((1 / 2 : ℝ) : ℂ) • (1 - QMA1D.permutationMatrix (dataSwap e)))

private theorem dataBondPenalty_xyz (e : Fin 6) :
    dataBondPenalty e = (1 / 4 : ℂ) • 1 +
      ∑ a : PauliAxis, (-1 / 4 : ℂ) • embedBond e (pauliMat a ⊗ₖ pauliMat a) := by
  have hlocal :
      ((1 / 2 : ℝ) : ℂ) • (1 - swapPairMatrix) =
        (1 / 4 : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) +
          ∑ a : PauliAxis, (-1 / 4 : ℂ) • (pauliMat a ⊗ₖ pauliMat a) := by
    have huniv : (Finset.univ : Finset PauliAxis) = {.X, .Y, .Z} := rfl
    rw [huniv]
    ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
    fin_cases x₁ <;> fin_cases x₂ <;> fin_cases y₁ <;> fin_cases y₂ <;>
      norm_num [swapPairMatrix, pauliMat, pauliX, pauliY, pauliZ, Matrix.kronecker_apply,
        Matrix.one_apply, Finset.sum_insert]
  have h := congrArg (dataBondMap e) hlocal
  rw [map_smul, map_sub, dataBondMap_one, dataBondMap_swap, map_add, map_smul, dataBondMap_one,
    map_sum] at h
  simp only [map_smul] at h
  exact h

private theorem dataParent_eq_penalties :
    dataParentChain.toMatrix = Matrix.reindex (spinBasis 2 7) (spinBasis 2 7)
      (∑ e : Fin 6, dataBondPenalty e) := by
  simp only [XYZChain.toMatrix, dataParentChain, Complex.ofReal_div, Complex.ofReal_neg,
    Complex.ofReal_ofNat, Complex.ofReal_zero, Complex.ofReal_one, zero_smul, Finset.sum_const_zero,
    add_zero, dataBondPenalty_xyz, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← smul_assoc, neg_div]
  norm_num

private def weightConfig (k : ℕ) (j : Fin 7) : Fin 2 :=
  if j.val < k then 1 else 0

private theorem sortDesc_eq_weightConfig (x : DataConfig) :
    configPerm (Tuple.sortDesc x) x = weightConfig (configWeight x) := by
  have hone (b : Fin 2) : 1 ≤ b ↔ b = 1 := by fin_cases b <;> decide
  let sorted := configPerm (Tuple.sortDesc x) x
  have hanti : Antitone sorted := Tuple.antitone_sortDesc x
  funext j
  have h := Tuple.lt_card_ge_iff_apply_ge_of_antitone (j := j) (a := (1 : Fin 2)) hanti
  simp only [hone] at h
  change (j.val < configWeight sorted) ↔ sorted j = 1 at h
  have hwt : configWeight sorted = configWeight x := configWeight_perm _ _
  rw [hwt] at h
  change sorted j = if j.val < configWeight x then 1 else 0
  simp only [h]
  generalize sorted j = b
  fin_cases b <;> decide

private def adjacentSwap (e : Fin 6) : Equiv.Perm (Fin 7) :=
  Equiv.swap e.castSucc e.succ

private theorem dataSwap_eq (e : Fin 6) : dataSwap e = configPerm (adjacentSwap e) := rfl

private theorem dataSwap_list (steps : List (Fin 6)) (x : DataConfig) :
    steps.foldl (fun y e => dataSwap e y) x = configPerm ((steps.map adjacentSwap).prod) x := by
  induction steps generalizing x with
  | nil => rfl
  | cons e steps ih =>
    rw [List.foldl_cons, ih, dataSwap_eq, List.map_cons, List.prod_cons]
    rfl

private theorem exists_weight_path (x : DataConfig) :
    ∃ steps : List (Fin 6), steps.foldl (fun y e => dataSwap e y) x = weightConfig (configWeight x) := by
  have hmem : Tuple.sortDesc x ∈ Submonoid.closure (Set.range adjacentSwap) := by
    change Tuple.sortDesc x ∈ Submonoid.closure (Set.range fun e : Fin 6 => Equiv.swap e.castSucc e.succ)
    rw [Equiv.Perm.mclosure_swap_castSucc_succ]
    exact Submonoid.mem_top _
  obtain ⟨l, hl, hprod⟩ := Submonoid.exists_list_of_mem_closure hmem
  have hex : ∃ steps : List (Fin 6), steps.map adjacentSwap = l := by
    clear hprod
    induction l with
    | nil => exact ⟨[], rfl⟩
    | cons s l ih =>
      obtain ⟨e, he⟩ := hl s (List.mem_cons_self ..)
      obtain ⟨steps, hsteps⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      exact ⟨e :: steps, by simp only [List.map_cons, he, hsteps]⟩
  obtain ⟨steps, hsteps⟩ := hex
  exact ⟨steps, by rw [dataSwap_list, hsteps, hprod, sortDesc_eq_weightConfig]⟩

private noncomputable def dataWeightPath (x : DataConfig) : List (Fin 6) :=
  Classical.choose (exists_weight_path x)

private theorem dataWeightPath_spec (x : DataConfig) :
    (dataWeightPath x).foldl (fun y e => dataSwap e y) x = weightConfig (configWeight x) :=
  Classical.choose_spec (exists_weight_path x)

private noncomputable def dataPathLength : ℕ :=
  1 + Finset.univ.sup (fun x : DataConfig => (dataWeightPath x).length)

private theorem dataWeightPath_length (x : DataConfig) : (dataWeightPath x).length ≤ dataPathLength :=
  (Finset.le_sup (f := fun x : DataConfig => (dataWeightPath x).length) (Finset.mem_univ x)).trans
    (Nat.le_add_left _ _)

private theorem dataPathLength_pos : 0 < dataPathLength := by unfold dataPathLength; positivity

/-- A positive gap lower bound for the seven-qubit parent, obtained from paths of adjacent swaps. -/
noncomputable def γ_data : ℝ := ((128 : ℝ) * (2 * (dataPathLength : ℝ)) ^ 2)⁻¹

theorem γ_data_pos : 0 < γ_data := by unfold γ_data; positivity [dataPathLength_pos]

private theorem configParent_kills_dicke :
    (∑ e : Fin 6, dataBondPenalty e) * dickeMatrix = 0 := by
  have hperm (e : Fin 6) : QMA1D.permutationMatrix (dataSwap e) * dickeMatrix = dickeMatrix := by
    ext x j
    have h := congrFun (QMA1D.permutationMatrix_mulVec (dataSwap e)
      (fun y => dickeEntry y j)) x
    change (QMA1D.permutationMatrix (dataSwap e) * dickeMatrix) x j = dickeEntry (dataSwap e x) j at h
    rw [h]
    simp only [dataSwap, dickeMatrix, Matrix.of_apply, dickeEntry, configWeight_perm]
  rw [Matrix.sum_mul]
  apply Finset.sum_eq_zero
  intro e _
  simp [dataBondPenalty, Matrix.smul_mul, Matrix.sub_mul, hperm]

theorem dataParent_annihilates_data : dataParentChain.toMatrix * W_data.mat = 0 := by
  rw [dataParent_eq_penalties, Matrix.reindex_apply]
  let e := (spinBasis 2 7).symm
  change (∑ j : Fin 6, dataBondPenalty j).submatrix e e * dickeMatrix.submatrix e id = 0
  rw [Matrix.submatrix_mul_equiv _ _ _ e, configParent_kills_dicke, Matrix.submatrix_zero]
  rfl

private theorem dataParent_energy (ψ : Fin 128 → ℂ) :
    rayleigh dataParentChain.toMatrix ψ =
      ∑ e : Fin 6, (1 / 4) * ∑ x : DataConfig,
        Complex.normSq (ψ (spinBasis 2 7 x) - ψ (spinBasis 2 7 (dataSwap e x))) := by
  rw [dataParent_eq_penalties, QMA1D.rayleigh_reindex, QMA1D.rayleigh_finset_sum]
  exact Finset.sum_congr rfl fun e _ => QMA1D.rayleigh_swap_penalty _ _

private theorem dicke_approximation (ψ : Fin 128 → ℂ) :
    ∃ v : Fin 8 → ℂ, ∀ x : DataConfig,
      (W_data.mat.mulVec v) (spinBasis 2 7 x) = ψ (spinBasis 2 7 (weightConfig (configWeight x))) := by
  let v (k : Fin 8) := dickeScale k * ψ (spinBasis 2 7 (weightConfig k.val))
  refine ⟨v, fun x => ?_⟩
  have hweight : configWeight x ≤ 7 := (Finset.card_filter_le _ _).trans (by simp)
  let k : Fin 8 := ⟨configWeight x, Nat.lt_succ_of_le hweight⟩
  simp only [Matrix.mulVec, dotProduct, W_data, Matrix.of_apply, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single k]
  · simp [dickeEntry, k, v, dickeScale_ne]
  · intro j _ hj
    have hne : configWeight x ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [dickeEntry, hne]
  · simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem dataParent_kernel :
    compress W_data dataParentChain.toMatrix = 0 ∧
    matLe ((γ_data : ℂ) • W_data.perpProj) dataParentChain.toMatrix := by
  refine ⟨?_, ?_⟩
  · rw [compress, Matrix.mul_assoc, dataParent_annihilates_data, Matrix.mul_zero]
  · intro ψ
    let χ := ψ ∘ spinBasis 2 7
    let E := rayleigh dataParentChain.toMatrix ψ
    have hE : E = ∑ e : Fin 6, (1 / 4) * ∑ x : DataConfig,
        Complex.normSq (χ x - χ (dataSwap e x)) := dataParent_energy ψ
    have hpos (e : Fin 6) : 0 ≤ (1 / 4 : ℝ) * ∑ x : DataConfig,
        Complex.normSq (χ x - χ (dataSwap e x)) :=
      mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    have hEpos : 0 ≤ E := by
      rw [hE]
      exact Finset.sum_nonneg fun e _ => hpos e
    have hroot : 0 ≤ 2 * Real.sqrt E := mul_nonneg (by norm_num) (Real.sqrt_nonneg E)
    have hmove (e : Fin 6) (x : DataConfig) : ‖χ x - χ (dataSwap e x)‖ ≤ 2 * Real.sqrt E := by
      have hnd : Complex.normSq (χ x - χ (dataSwap e x)) ≤
          ∑ y : DataConfig, Complex.normSq (χ y - χ (dataSwap e y)) :=
        Finset.single_le_sum (f := fun y : DataConfig => Complex.normSq (χ y - χ (dataSwap e y)))
          (fun y _ => Complex.normSq_nonneg _) (Finset.mem_univ x)
      have hpart : (1 / 4 : ℝ) * ∑ y : DataConfig, Complex.normSq (χ y - χ (dataSwap e y)) ≤ E := by
        rw [hE]
        exact Finset.single_le_sum (fun k _ => hpos k) (Finset.mem_univ e)
      rw [← sq_le_sq₀ (norm_nonneg _) hroot, mul_pow,
        Real.sq_sqrt hEpos, Complex.sq_norm]
      linarith only [hnd, hpart]
    obtain ⟨v, hv⟩ := dicke_approximation ψ
    have hone (i : Fin 128) :
        Complex.normSq ((ψ - W_data.mat.mulVec v) i) ≤ (2 * (dataPathLength : ℝ)) ^ 2 * E := by
      let x : DataConfig := (spinBasis 2 7).symm i
      have hx : spinBasis 2 7 x = i := Equiv.apply_symm_apply _ _
      rw [← hx, Pi.sub_apply, hv x, ← show χ x = ψ (spinBasis 2 7 x) from rfl,
        ← show χ (weightConfig (configWeight x)) = ψ (spinBasis 2 7 (weightConfig (configWeight x))) from rfl]
      have hpath := QMA1D.move_list_bound (ι := DataConfig) (κ := Fin 6)
        (fun e y => dataSwap e y) χ (2 * Real.sqrt E) hmove (dataWeightPath x) x
      rw [dataWeightPath_spec] at hpath
      have hl := mul_le_mul_of_nonneg_right
        (by exact_mod_cast dataWeightPath_length x : ((dataWeightPath x).length : ℝ) ≤ dataPathLength)
        hroot
      have hnorm : ‖χ x - χ (weightConfig (configWeight x))‖ ≤
          (2 * (dataPathLength : ℝ)) * Real.sqrt E := by linarith only [hpath, hl]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      rwa [Complex.sq_norm, mul_pow, Real.sq_sqrt hEpos] at hsq
    have htotal : vecNormSq (ψ - W_data.mat.mulVec v) ≤
        128 * (2 * (dataPathLength : ℝ)) ^ 2 * E := by
      rw [QMA1D.vecNormSq_sum_normSq, mul_assoc]
      simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        using (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 128))) => hone i))
    have hbound : rayleigh W_data.perpProj ψ ≤ 128 * (2 * (dataPathLength : ℝ)) ^ 2 * E :=
      (QMA1D.rayleigh_perpProj_le W_data ψ v).trans htotal
    rw [QMA1D.rayleigh_real_smul]
    change γ_data * rayleigh W_data.perpProj ψ ≤ E
    unfold γ_data
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity [dataPathLength_pos])]
    simpa only [mul_comm E] using hbound

/-- The zero-energy space of the physical parent is exactly the image of the Dicke isometry. -/
theorem dataParent_zero_iff (ψ : Fin 128 → ℂ) :
    dataParentChain.toMatrix.mulVec ψ = 0 ↔ ∃ v, W_data.mat.mulVec v = ψ :=
  QMA1D.kernel_eq_range_of_gap W_data dataParentChain.toMatrix γ_data_pos
    dataParent_annihilates_data dataParent_kernel.2 ψ

end SingletAndParent

section ContactOperator

/-- The `8 × 8` boundary contact operator `A = (2 + i)I + (5/4) X̄ + i (3/4) Ȳ` (Eq. `eq:data-contact`). -/
noncomputable def contactA : Matrix (Fin 8) (Fin 8) ℂ :=
  ((2 + I : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ)) +
  ((5 / 4 : ℂ) • compressedPauli .X) +
  ((3 / 4 : ℂ) * I) • compressedPauli .Y

/-- The physical single-spin operator whose compression is the data contact. -/
noncomputable def dataContact (p : Fin 7) : Matrix (Fin 128) (Fin 128) ℂ :=
  (2 + I : ℂ) • 1 + (5 / 4 : ℂ) • dataQubitPauli p .X + ((3 / 4 : ℂ) * I) • dataQubitPauli p .Y

theorem dataContact_compression (p : Fin 7) :
    compress W_data (dataContact p) = contactA := by
  have hX := dataQubitPauli_compression p .X
  have hY := dataQubitPauli_compression p .Y
  unfold compress at hX hY
  simp only [dataContact, contactA, compress, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, W_data.is_iso, hX, hY]

/-- Single-qubit conjugation identity (Section 3.3, point 4):
`diag(2, 1) * X * diag(1/2, 1) = (5/4) X + i (3/4) Y`. -/
lemma single_qubit_tilt :
    (!![2, 0; 0, 1] : Matrix (Fin 2) (Fin 2) ℂ) * pauliX * !![1 / 2, 0; 0, 1] =
      (5 / 4 : ℂ) • pauliX + ((3 / 4 : ℂ) * I) • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliX, pauliY, mul_assoc]

/-- Single-qubit Gram matrix `D₁² = diag(4, 1)` in the `{|+_X⟩, |-_X⟩}` basis
has strictly positive entries `5/2` and `3/2` (proof of Lemma `lem:finite-block`). -/
lemma single_qubit_gram_X :
    let H_had : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 1, -1]
    ((1 / 2 : ℂ) • H_had) * !![4, 0; 0, 1] * H_had = !![5 / 2, 3 / 2; 3 / 2, 5 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- The 8 real eigenvalue parts `x_j = 2 + (7 - 2j)/7 ∈ [1, 3]` (`0 ≤ j ≤ 7`). -/
noncomputable def xEig (j : Fin 8) : ℝ :=
  2 + (7 - 2 * (j : ℝ)) / 7

/-- The 8 complex eigenvalues `λ_j = x_j + i` of `A`. -/
noncomputable def lambdaEig (j : Fin 8) : ℂ :=
  (xEig j : ℂ) + I

/-- The 64 complex moment nodes `z_{ij} = conj(λ_i) * λ_j`. -/
noncomputable def zNode (i j : Fin 8) : ℂ :=
  star (lambdaEig i) * lambdaEig j

lemma xEig_pos (j : Fin 8) : 0 < xEig j := by
  unfold xEig
  have hj : (j : ℝ) ≤ 7 := by exact_mod_cast Fin.is_le j
  linarith

lemma xEig_inj : Function.Injective xEig := by
  intro i j hij
  unfold xEig at hij
  have : (i : ℝ) = (j : ℝ) := by linarith
  exact Fin.ext (by exact_mod_cast this)

/-- All 64 complex numbers `z_{ij} = conj(λ_i) * λ_j` are pairwise distinct
(second step of Lemma `lem:finite-block`). -/
lemma zNode_injective : Function.Injective (fun p : Fin 8 × Fin 8 => zNode p.1 p.2) := by
  intro ⟨i, j⟩ ⟨i', j'⟩ h
  unfold zNode lambdaEig at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im] at hre him
  have hprod : xEig i * xEig j = xEig i' * xEig j' := by linarith
  have hdiff : xEig i - xEig j = xEig i' - xEig j' := by linarith
  have hsum_sq : (xEig i + xEig j) ^ 2 = (xEig i' + xEig j') ^ 2 := by
    calc (xEig i + xEig j) ^ 2
        = (xEig i - xEig j) ^ 2 + 4 * (xEig i * xEig j) := by ring
      _ = (xEig i' - xEig j') ^ 2 + 4 * (xEig i' * xEig j') := by rw [hdiff, hprod]
      _ = (xEig i' + xEig j') ^ 2 := by ring
  have hsum_pos1 : 0 < xEig i + xEig j := add_pos (xEig_pos i) (xEig_pos j)
  have hsum_pos2 : 0 < xEig i' + xEig j' := add_pos (xEig_pos i') (xEig_pos j')
  have hsum : xEig i + xEig j = xEig i' + xEig j' := by
    nlinarith
  have hi : xEig i = xEig i' := by linarith
  have hj : xEig j = xEig j' := by linarith
  exact Prod.ext (xEig_inj hi) (xEig_inj hj)

/-- The `s`-th Hermitian moment `N_s = (Aᴴ)^s * A^s`. -/
noncomputable def momentN (s : ℕ) : Matrix (Fin 8) (Fin 8) ℂ :=
  (contactAᴴ) ^ s * contactA ^ s

lemma momentN_hermitian (s : ℕ) : (momentN s).IsHermitian := by
  unfold momentN Matrix.IsHermitian
  rw [conjTranspose_mul, ← conjTranspose_pow, conjTranspose_conjTranspose]

/-- The integer right eigenvectors in Hamming-weight-sum coordinates. The
alternating binomial sum counts minus signs in the X-basis state of weight j. -/
private def tiltedCoord (r j : Fin 8) : ℤ :=
  2 ^ (7 - r.val) * ∑ s ∈ Finset.range (j.val + 1),
    (-1 : ℤ) ^ s * (Nat.choose r.val s : ℤ) * (Nat.choose (7 - r.val) (j.val - s) : ℤ)

private def contactInteger (r k : Fin 8) : ℤ :=
  8 * dickeLower r k + 2 * dickeUpper r k

private theorem tiltedCoord_eigen :
    ∀ i j : Fin 8, (∑ k : Fin 8, contactInteger i k * tiltedCoord k j) =
      (28 - 8 * (j.val : ℤ)) * tiltedCoord i j := by
  decide +kernel

private theorem tiltedCoord_gram_pos :
    ∀ i j : Fin 8, 0 <
      ∑ k : Fin 8, (dickeCount k : ℤ) * tiltedCoord k i * tiltedCoord k j := by
  decide +kernel

/-- Right eigenbasis of the contact matrix in the normalized Dicke coordinates. -/
noncomputable def contactEigenvec (j : Fin 8) (r : Fin 8) : ℂ :=
  dickeScale r * (tiltedCoord r j : ℂ)

private noncomputable def contactOffDiag : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j => (dickeScale i / dickeScale j) * (contactInteger i j : ℂ) / 28

private theorem contactA_eq : contactA =
    (2 + I : ℂ) • (1 : Matrix (Fin 8) (Fin 8) ℂ) + contactOffDiag := by
  ext i j
  simp only [contactA, contactOffDiag, contactInteger, compressedPauli, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
  push_cast
  have hi := Complex.I_mul_I
  linear_combination
    ((dickeScale i / dickeScale j) * ((dickeUpper i j : ℂ) - (dickeLower i j : ℂ)) *
      (3 / 28 : ℂ)) * hi

section ContactSquare

private def siteNumerator (a : PauliAxis) (i j : Fin 8) : ℤ :=
  ∑ b : Fin 2, if j.val - b.val + (spinOutput a b).val = i.val then
    (if b.val ≤ j.val then (Nat.choose 6 (j.val - b.val) : ℤ) else 0) * spinSign a b else 0

private theorem physicalCompress_site_entry (p : Fin 7) (a : PauliAxis) (i j : Fin 8) :
    physicalCompress (embedSite p (pauliMat a)) i j =
      (dickeScale i)⁻¹ * (dickeScale j)⁻¹ * spinPhase a * (siteNumerator a i j : ℂ) := by
  rw [embedSite_monomial, physicalCompress_word]
  simp only [weightSum_site, siteCount_exact, siteNumerator, apply_ite, Nat.cast_zero]

private noncomputable def physicalCompressLinear :
    Matrix DataConfig DataConfig ℂ →ₗ[ℂ] Matrix (Fin 8) (Fin 8) ℂ where
  toFun := physicalCompress
  map_add' A B := by simp [physicalCompress_eq, Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp [physicalCompress_eq, Matrix.mul_smul, Matrix.smul_mul]

private theorem physicalCompress_one : physicalCompress (1 : Matrix DataConfig DataConfig ℂ) = 1 := by
  unfold physicalCompress
  rw [Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  simp [compress, W_data.is_iso]

private def squareExchange : PauliAxis → ℝ
  | .X => 1050
  | .Y => 378
  | .Z => 0

private def squareField : PauliAxis → ℝ
  | .X => 3920
  | .Y => 1176
  | .Z => -210

/-- The AI-12 physical lift of the squared data contact. The exchange on the
first bond is (75/56, 27/56, 0), the first field is (5, 3/2, -15/56), and the
scalar is 297/56. The displayed coefficient integers use denominator 28². -/
noncomputable def dataContactSquareChain : XYZChain 7 where
  scalar := 4158 / 784
  exchange e a := if e = 0 then squareExchange a / 784 else 0
  field p a := if p = 0 then squareField a / 784 else 0

private noncomputable def firstBondAxis (a : PauliAxis) : Matrix DataConfig DataConfig ℂ :=
  embedBond 0 (pauliMat a ⊗ₖ pauliMat a)

private noncomputable def firstSiteAxis (a : PauliAxis) : Matrix DataConfig DataConfig ℂ :=
  embedSite 0 (pauliMat a)

private noncomputable def scaledDataSquare : Matrix DataConfig DataConfig ℂ :=
  (4158 : ℂ) • 1 + ((1050 : ℂ) • firstBondAxis .X + (378 : ℂ) • firstBondAxis .Y) +
    ((3920 : ℂ) • firstSiteAxis .X + (1176 : ℂ) • firstSiteAxis .Y + (-210 : ℂ) • firstSiteAxis .Z)

private theorem dataContactSquareChain_matrix :
    dataContactSquareChain.toMatrix =
      Matrix.reindex (spinBasis 2 7) (spinBasis 2 7) ((1 / 784 : ℂ) • scaledDataSquare) := by
  have haxes : (Finset.univ : Finset PauliAxis) = {.X, .Y, .Z} := rfl
  have hb : (∑ e : Fin 6, ∑ a : PauliAxis,
      (↑(if e = 0 then squareExchange a / 784 else 0) : ℂ) • embedBond e (pauliMat a ⊗ₖ pauliMat a)) =
      (1050 / 784 : ℂ) • firstBondAxis .X + (378 / 784 : ℂ) • firstBondAxis .Y := by
    rw [Finset.sum_eq_single (0 : Fin 6)]
    · rw [haxes]
      norm_num [squareExchange, firstBondAxis, Finset.sum_insert]
    · intro e _ he
      simp [he]
    · simp
  have hs : (∑ p : Fin 7, ∑ a : PauliAxis,
      (↑(if p = 0 then squareField a / 784 else 0) : ℂ) • embedSite p (pauliMat a)) =
      (3920 / 784 : ℂ) • firstSiteAxis .X + (1176 / 784 : ℂ) • firstSiteAxis .Y +
        (-210 / 784 : ℂ) • firstSiteAxis .Z := by
    rw [Finset.sum_eq_single (0 : Fin 7)]
    · rw [haxes]
      norm_num [squareField, firstSiteAxis, Finset.sum_insert, add_assoc]
    · intro p _ hp
      simp [hp]
    · simp
  simp only [XYZChain.toMatrix, dataContactSquareChain, hb, hs]
  apply congrArg (Matrix.reindex (spinBasis 2 7) (spinBasis 2 7))
  norm_num [scaledDataSquare, smul_add, smul_smul]

private def contactB (i j : Fin 8) : GaussianInt :=
  ⟨(if i = j then 56 else 0) + contactInteger i j, if i = j then 28 else 0⟩

private def contactSquareBilinear (i j : Fin 8) : GaussianInt :=
  ∑ k : Fin 8, (dickeCount k : GaussianInt) * star (contactB k i) * contactB k j

private def physicalSquareBilinear (i j : Fin 8) : GaussianInt :=
  ⟨(if i = j then 4158 * (dickeCount i : ℤ) else 0) +
      (1050 * firstBondNumerator .X i j - 378 * firstBondNumerator .Y i j) +
      (3920 * siteNumerator .X i j - 210 * siteNumerator .Z i j),
    1176 * siteNumerator .Y i j⟩

private theorem squareBilinear_exact :
    ∀ i j, physicalSquareBilinear i j = contactSquareBilinear i j := by
  decide +kernel

private theorem contactB_entry (i j : Fin 8) :
    (28 : ℂ) * contactA i j = dickeScale i * (dickeScale j)⁻¹ * (contactB i j : ℂ) := by
  rw [contactA_eq]
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_true,
      contactOffDiag, Matrix.of_apply, contactB, GaussianInt.toComplex_def', Int.cast_add,
      Int.cast_ofNat]
    field_simp [dickeScale_ne i]
    ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, ite_eq_right hij,
      mul_zero, zero_add, contactOffDiag, Matrix.of_apply, contactB, GaussianInt.toComplex_def',
      Int.cast_zero, zero_mul, add_zero, div_eq_mul_inv]
    ring

private theorem contactSquareBilinear_entry (i j : Fin 8) :
    (784 : ℂ) * ((contactA)ᴴ * contactA) i j =
      (dickeScale i)⁻¹ * (dickeScale j)⁻¹ * (contactSquareBilinear i j : ℂ) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, contactSquareBilinear]
  change (784 : ℂ) * (∑ k : Fin 8, star (contactA k i) * contactA k j) =
    (dickeScale i)⁻¹ * (dickeScale j)⁻¹ * GaussianInt.toComplex
      (∑ k : Fin 8, (dickeCount k : GaussianInt) * star (contactB k i) * contactB k j)
  rw [map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    _ = star ((28 : ℂ) * contactA k i) * ((28 : ℂ) * contactA k j) := by
      simp only [star_mul', star_ofNat]
      ring
    _ = _ := by
      have hstar (l : Fin 8) : star (dickeScale l) = dickeScale l := by simp [dickeScale]
      simp only [contactB_entry, star_mul', star_inv₀, map_mul, map_natCast]
      simp only [hstar, GaussianInt.toComplex_star, ← Complex.star_def]
      linear_combination ((dickeScale i)⁻¹ * (dickeScale j)⁻¹ *
        star (contactB k i : ℂ) * (contactB k j : ℂ)) * dickeScale_mul_self k

private theorem physicalSquareBilinear_entry (i j : Fin 8) :
    physicalCompress scaledDataSquare i j =
      (dickeScale i)⁻¹ * (dickeScale j)⁻¹ * (physicalSquareBilinear i j : ℂ) := by
  change physicalCompressLinear scaledDataSquare i j = _
  simp only [scaledDataSquare, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  change (4158 : ℂ) * physicalCompress 1 i j +
    ((1050 : ℂ) * physicalCompress (firstBondAxis .X) i j +
      (378 : ℂ) * physicalCompress (firstBondAxis .Y) i j) +
    ((3920 : ℂ) * physicalCompress (firstSiteAxis .X) i j +
      (1176 : ℂ) * physicalCompress (firstSiteAxis .Y) i j +
      (-210 : ℂ) * physicalCompress (firstSiteAxis .Z) i j) = _
  simp only [physicalCompress_one, firstBondAxis, firstSiteAxis, physicalCompress_firstBond,
    physicalCompress_site_entry, spinPhase, one_pow, mul_one, Complex.I_sq,
    physicalSquareBilinear, GaussianInt.toComplex_def', Int.cast_add, Int.cast_sub, Int.cast_mul,
    Int.cast_ofNat, Matrix.one_apply]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, mul_one]
    rw [← dickeScale_mul_self]
    field_simp [dickeScale_ne i]
    ring
  · simp only [ite_eq_right hij, Int.cast_zero, mul_zero, zero_add]
    ring

/-- The physical XYZ-plus-fields chain compresses exactly to A†A. -/
theorem dataContactSquare_compression :
    compress W_data dataContactSquareChain.toMatrix = contactAᴴ * contactA := by
  rw [dataContactSquareChain_matrix]
  change physicalCompressLinear ((1 / 784 : ℂ) • scaledDataSquare) = _
  rw [map_smul]
  ext i j
  change (1 / 784 : ℂ) * physicalCompress scaledDataSquare i j = _
  rw [physicalSquareBilinear_entry, squareBilinear_exact, ← contactSquareBilinear_entry]
  ring

end ContactSquare

theorem contactEigenvec_eig (j : Fin 8) :
    contactA.mulVec (contactEigenvec j) = lambdaEig j • contactEigenvec j := by
  ext i
  have hsum : (contactOffDiag.mulVec (contactEigenvec j)) i =
      dickeScale i / 28 * (↑(∑ k : Fin 8, contactInteger i k * tiltedCoord k j) : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, contactOffDiag, Matrix.of_apply, contactEigenvec,
      Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    field_simp [dickeScale_ne k]
  rw [contactA_eq, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, hsum,
    tiltedCoord_eigen i j]
  simp only [Pi.smul_apply, smul_eq_mul, contactEigenvec, lambdaEig, xEig]
  push_cast
  ring

theorem contactEigenvec_gram_ne_zero (i j : Fin 8) :
    innerVec (contactEigenvec i) (contactEigenvec j) ≠ 0 := by
  have h : innerVec (contactEigenvec i) (contactEigenvec j) =
      (↑(∑ k : Fin 8, (dickeCount k : ℤ) * tiltedCoord k i * tiltedCoord k j) : ℂ) := by
    simp only [innerVec, contactEigenvec, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro k _
    have hs : dickeScale k * dickeScale k = (dickeCount k : ℂ) := by
      rw [dickeScale, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
    simp only [star_mul', dickeScale, Complex.star_def, Complex.conj_ofReal, map_intCast]
    change (dickeScale k * (tiltedCoord k i : ℂ)) * (dickeScale k * (tiltedCoord k j : ℂ)) = _
    linear_combination (tiltedCoord k i : ℂ) * (tiltedCoord k j : ℂ) * hs
  rw [h]
  exact Int.cast_ne_zero.mpr (tiltedCoord_gram_pos i j).ne'

private lemma contactA_pow_mulVec (s : ℕ) (j : Fin 8) :
    (contactA ^ s).mulVec (contactEigenvec j) = (lambdaEig j) ^ s • contactEigenvec j := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, contactEigenvec_eig, Matrix.mulVec_smul, ih,
      smul_smul, ← pow_succ']

private lemma innerVec_momentN (s : ℕ) (i j : Fin 8) :
    innerVec (contactEigenvec i) ((momentN s).mulVec (contactEigenvec j)) =
      (zNode i j) ^ s * innerVec (contactEigenvec i) (contactEigenvec j) := by
  unfold momentN
  rw [← Matrix.mulVec_mulVec, innerVec_conjTranspose_mulVec, conjTranspose_pow,
    conjTranspose_conjTranspose, contactA_pow_mulVec, contactA_pow_mulVec]
  unfold innerVec zNode
  simp only [Pi.smul_apply, smul_eq_mul, star_mul', star_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- **Lemma `lem:finite-block` (Complete boundary moments):**
The 64 Hermitian matrices `N_s = (Aᴴ)^s A^s` (`0 ≤ s ≤ 63`) are linearly independent over `ℂ`
(and form a real basis of the 64-dimensional space `Herm(ℂ⁸)`). -/
theorem lem_finite_block :
    LinearIndependent ℂ (fun s : Fin 64 => momentN s.1) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  set P : Polynomial ℂ := ∑ k : Fin 64, Polynomial.C (c k) * Polynomial.X ^ k.1
  have hP_eval : ∀ i j : Fin 8, P.eval (zNode i j) = 0 := by
    intro i j
    have h0 : innerVec (contactEigenvec i) ((∑ k : Fin 64, c k • momentN k.1).mulVec (contactEigenvec j)) = 0 := by
      rw [hc, Matrix.zero_mulVec]
      simp [innerVec]
    have hsum : innerVec (contactEigenvec i) ((∑ k : Fin 64, c k • momentN k.1).mulVec (contactEigenvec j)) =
        (∑ k : Fin 64, c k * (zNode i j) ^ k.1) * innerVec (contactEigenvec i) (contactEigenvec j) := by
      simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
      have h_lin : ∀ (f : Fin 64 → (Fin 8 → ℂ)),
          innerVec (contactEigenvec i) (∑ k : Fin 64, f k) =
            ∑ k : Fin 64, innerVec (contactEigenvec i) (f k) := by
        intro f
        unfold innerVec
        simp only [Finset.sum_apply, Finset.mul_sum]
        exact Finset.sum_comm
      rw [h_lin]
      simp_rw [innerVec_smul_right, innerVec_momentN, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsum, mul_eq_zero] at h0
    rcases h0 with h0 | hgram
    · rw [← Polynomial.coe_evalRingHom, map_sum]
      simpa [P] using h0
    · exact absurd hgram (contactEigenvec_gram_ne_zero i j)
  have hP_zero : P = 0 := by
    by_contra hne
    set S : Finset ℂ := Finset.univ.image (fun p : Fin 8 × Fin 8 => zNode p.1 p.2)
    have hS_card : S.card = 64 := by
      rw [Finset.card_image_of_injective _ zNode_injective]
      simp
    have hS_sub : S.val ≤ P.roots := by
      rw [Multiset.le_iff_subset S.nodup]
      intro z hz
      rw [Finset.mem_val, Finset.mem_image] at hz
      rcases hz with ⟨⟨i, j⟩, _, rfl⟩
      exact (Polynomial.mem_roots hne).mpr (hP_eval i j)
    have h_card_le : S.card ≤ P.natDegree := by
      calc S.card = S.val.card := rfl
        _ ≤ P.roots.card := Multiset.card_le_card hS_sub
        _ ≤ P.natDegree := Polynomial.card_roots' P
    have h_deg_lt : P.natDegree < 64 := by
      refine (Polynomial.natDegree_sum_le _ _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by norm_num, fun k _ => ?_⟩
      exact (Polynomial.natDegree_C_mul_X_pow_le (c k) k.1).trans_lt k.2
    omega
  have hcoeff : P.coeff s.1 = c s := by
    simp [P]
    rw [Finset.sum_eq_single s]
    · simp
    · intro k _ hk
      have hne : s.1 ≠ k.1 := fun h => hk (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  rw [← hcoeff, hP_zero, Polynomial.coeff_zero]

/-- Every Hermitian 8-by-8 matrix admits a unique real expansion in the
64 contact moments. The coefficients of the complex expansion are real
because taking the adjoint leaves every basis matrix unchanged. -/
theorem momentN_real_expansion (M : Matrix (Fin 8) (Fin 8) ℂ) (hM : M.IsHermitian) :
    ∃! c : Fin 64 → ℝ, (∑ s : Fin 64, (c s : ℂ) • momentN s.val) = M := by
  have hspan := lem_finite_block.span_eq_top_of_card_eq_finrank' (by
    rw [Module.finrank_matrix]
    norm_num)
  have hmem : M ∈ Submodule.span ℂ (Set.range fun s : Fin 64 => momentN s.val) := by
    rw [hspan]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hstar : (∑ s : Fin 64, star (c s) • momentN s.val) = M := by
    simpa only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      (momentN_hermitian _).eq, hM.eq] using congrArg Matrix.conjTranspose hc
  have hunique (d : Fin 64 → ℂ) (hd : (∑ s : Fin 64, d s • momentN s.val) = M)
      (s : Fin 64) : d s = c s := by
    apply sub_eq_zero.mp
    apply (Fintype.linearIndependent_iff.mp lem_finite_block) (fun k => d k - c k) _ s
    simp only [sub_smul, Finset.sum_sub_distrib, hd, hc, sub_self]
  have hreal (s : Fin 64) : ((c s).re : ℂ) = c s :=
    Complex.conj_eq_iff_re.mp (hunique (fun k => star (c k)) hstar s)
  refine ⟨fun s => (c s).re, by simpa only [hreal] using hc, ?_⟩
  intro d hd
  funext s
  have hds := congrArg Complex.re (hunique (fun k => (d k : ℂ)) hd s)
  simpa only [Complex.ofReal_re] using hds

end ContactOperator

end QMA1D
