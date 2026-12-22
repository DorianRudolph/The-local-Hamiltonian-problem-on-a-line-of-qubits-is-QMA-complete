import Mathlib.Tactic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.TrackedRun
import QMA1D.Statement
import QMA1D.RationalComposedCompiler
import QMA1D.Part1Verifier

/-!
# Bridge for `QMA1D.Statement` and Part I Completeness

1. Proves exact matrix and Rayleigh-quotient equivalence between `QMA1D.Statement.xyzChainHam`
   and `QMA1D.XYZChain.toMatrix`, plus compactness attainment of `Emin`.
2. Proves `PromiseQMA (2/3) (1/3)` membership for both `QMA1D.Statement.xyzChain` (Part I)
   and `QMA1D.Statement.fixedExchangeChain` (Part II) by normalizing to `cslibOpenXYZ` and
   invoking `openXYZUniformVerifier`.
3. Proves `PromiseQMA (2/3) (1/3)`-hardness and completeness for Part I (`xyzChain_QMAComplete`).
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace QMA1D.Main

open scoped BigOperators Kronecker
open Matrix Finset
open Cslib.Quantum Cslib.Complexity Cslib.Circuits.Boolean Turing.MultiTapeTM
open QMA1D.Statement QMA1D.PromiseStatement QMA1D.Part1

/-! ## Section 1: Exact Equivalence Between `xyzChainHam` and `XYZChain.toMatrix` -/

/-- Canonical bijection between bit-string qubit configurations `Fin n → Bool` and
    `SpinConfig 2 n = Fin n → Fin 2` (`false ↔ 0`, `true ↔ 1`). -/
def boolToSpin (n : ℕ) : (Fin n → Bool) ≃ SpinConfig 2 n where
  toFun y i := if y i then 1 else 0
  invFun s i := decide (s i = 1)
  left_inv y := funext fun i => by cases h : y i <;> simp [h]
  right_inv s := funext fun i => by generalize h : s i = x; fin_cases x <;> simp [h]

/-- Canonical bijection `(Fin n → Bool) ≃ Fin (2 ^ n)` matching `XYZChain.toMatrix`. -/
noncomputable def boolToFinBasis (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  (boolToSpin n).trans (spinBasis 2 n)

/-- Convert a list of rational triples `(J, h)` to a `RationalXYZChain h.length` with zero scalar. -/
def listToRationalXYZ (J h : List (ℚ × ℚ × ℚ)) : RationalXYZChain h.length where
  scalar := 0
  exchange e a :=
    let c := J.getD e.val (0, 0, 0)
    match a with | .X => c.1 | .Y => c.2.1 | .Z => c.2.2
  field i a :=
    let f := h[i]
    match a with | .X => f.1 | .Y => f.2.1 | .Z => f.2.2

/-- Single-qubit Pauli operator on `Fin n → Bool` in the `Cslib.Quantum` basis. -/
noncomputable def cslibPauli {n : ℕ} (i : Fin n) : PauliAxis →
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ
  | .X => pauliXPow (Pi.single i true)
  | .Y => Complex.I • (pauliXPow (Pi.single i true) * pauliZPow (Pi.single i true))
  | .Z => pauliZPow (Pi.single i true)

private lemma single_dot_eq {n : ℕ} (i : Fin n) (z : Fin n → Bool) :
    (Pi.single i true : Fin n → Bool) ⬝ᵥ z = z i := by
  change ∑ k : Fin n, (Pi.single i true : Fin n → Bool) k * z k = z i
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same]; cases z i <;> decide
  · intro k _ hk; simp only [Pi.single_eq_of_ne hk]; cases z k <;> decide
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma add_single_iff {n : ℕ} (i : Fin n) (y z : Fin n → Bool) :
    z = y + (Pi.single i true : Fin n → Bool) ↔ (∀ j ≠ i, y j = z j) ∧ y i ≠ z i := by
  constructor
  · intro h; subst h
    refine ⟨fun j hj => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hj]; cases y j <;> decide
    · simp only [Pi.add_apply, Pi.single_eq_same]; cases y i <;> decide
  · rintro ⟨hoff, hne⟩
    funext j
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases hj : j = i
    · subst hj; simp only [↓reduceIte]
      cases h1 : y j <;> cases h2 : z j <;> simp only [h1, h2] at hne ⊢
      · exact absurd rfl hne
      · decide
      · decide
      · exact absurd rfl hne
    · simp only [hj, ↓reduceIte]; rw [hoff j hj]; cases z j <;> decide

private lemma boolToSpin_eq_iff {n : ℕ} (y z : Fin n → Bool) (j : Fin n) :
    boolToSpin n y j = boolToSpin n z j ↔ y j = z j := by
  simp only [boolToSpin, Equiv.coe_fn_mk]
  cases h1 : y j <;> cases h2 : z j <;> simp

lemma cslibPauli_eq_embedSite {n : ℕ} (i : Fin n) (a : PauliAxis) (y z : Fin n → Bool) :
    cslibPauli i a y z = embedSite i (pauliMat a) (boolToSpin n y) (boolToSpin n z) := by
  unfold embedSite localMatrix
  simp only [Matrix.of_apply, Finset.mem_singleton]
  have hoff : (∀ j : Fin n, j ≠ i → boolToSpin n y j = boolToSpin n z j) ↔
      (∀ j : Fin n, j ≠ i → y j = z j) :=
    forall_congr' fun j => imp_congr_right fun _ => boolToSpin_eq_iff y z j
  rw [if_congr hoff rfl rfl]
  cases a
  · -- X
    simp only [cslibPauli, pauliXPow, pauliMat, add_single_iff]
    by_cases h1 : ∀ j, j ≠ i → y j = z j
    · simp only [boolToSpin, Equiv.coe_fn_mk]
      cases h2 : y i <;> cases h3 : z i <;> simp [pauliX, h1, h2, h3]
    · simp [h1]
  · -- Y
    simp only [cslibPauli, pauliMat, Matrix.smul_apply, smul_eq_mul]
    have htm : ∀ b : Bool, true * b = b := by decide
    have hXZ : (pauliXPow (Pi.single i true) * pauliZPow (Pi.single i true)) y z =
        if z = y + (Pi.single i true : Fin n → Bool) then (Cslib.BitString.signVal (z i) : ℂ) else 0 := by
      rw [Matrix.mul_apply, Finset.sum_eq_single z]
      · simp [pauliXPow, pauliZPow, htm]
      · intro k _ hkz; simp [pauliZPow, hkz]
      · intro h; exact absurd (Finset.mem_univ z) h
    rw [hXZ]
    simp only [add_single_iff]
    by_cases h1 : ∀ j, j ≠ i → y j = z j
    · simp only [boolToSpin, Equiv.coe_fn_mk]
      cases h2 : y i <;> cases h3 : z i <;> simp [pauliY, Cslib.BitString.signVal, h1, h2, h3]
    · simp [h1]
  · -- Z
    simp only [cslibPauli, pauliZPow, pauliMat, Matrix.diagonal_apply, single_dot_eq]
    by_cases h1 : ∀ j, j ≠ i → y j = z j
    · have hyz : y = z ↔ y i = z i := by
        constructor
        · intro h; rw [h]
        · intro hi; funext j; by_cases hj : j = i
          · subst hj; exact hi
          · exact h1 j hj
      simp only [hyz, boolToSpin, Equiv.coe_fn_mk]
      rw [if_pos h1]
      cases y i <;> cases z i <;> simp [pauliZ, Cslib.BitString.signVal]
    · have hne : y ≠ z := fun h => h1 fun j _ => congrFun h j
      simp [h1, hne]

lemma cslibPauli_bond_eq_embedBond {n : ℕ} (e : Fin (n - 1)) (a : PauliAxis) (y z : Fin n → Bool) :
    (cslibPauli (bondLeft e) a * cslibPauli (bondRight e) a) y z =
      embedBond e (pauliMat a ⊗ₖ pauliMat a) (boolToSpin n y) (boolToSpin n z) := by
  have hne : bondLeft e ≠ bondRight e := by
    intro h; have := congrArg Fin.val h; simp [bondLeft, bondRight] at this
  rw [Matrix.mul_apply]
  simp_rw [cslibPauli_eq_embedSite]
  have hcomp := Equiv.sum_comp (boolToSpin n) (fun x : SpinConfig 2 n =>
    embedSite (bondLeft e) (pauliMat a) (boolToSpin n y) x *
      embedSite (bondRight e) (pauliMat a) x (boolToSpin n z))
  rw [hcomp]
  have hmul : (∑ x : SpinConfig 2 n,
      embedSite (bondLeft e) (pauliMat a) (boolToSpin n y) x *
        embedSite (bondRight e) (pauliMat a) x (boolToSpin n z)) =
      embedBond e (pauliMat a ⊗ₖ pauliMat a) (boolToSpin n y) (boolToSpin n z) := by
    let u := boolToSpin n y
    let v := boolToSpin n z
    let mid : SpinConfig 2 n := Function.update u (bondLeft e) (v (bondLeft e))
    rw [Finset.sum_eq_single mid]
    · unfold embedSite embedBond localMatrix
      simp only [Matrix.of_apply, Finset.mem_singleton, Finset.mem_insert, not_or,
        Matrix.kroneckerMap_apply]
      have hleft : ∀ j : Fin n, j ≠ bondLeft e → u j = mid j := fun j hj =>
        (Function.update_of_ne hj _ _).symm
      have hmid_l : mid (bondLeft e) = v (bondLeft e) := Function.update_self _ _ _
      have hmid_r : mid (bondRight e) = u (bondRight e) := Function.update_of_ne hne.symm _ _
      have hright_iff : (∀ j : Fin n, j ≠ bondRight e → mid j = v j) ↔
          (∀ j : Fin n, j ≠ bondLeft e ∧ j ≠ bondRight e → u j = v j) := by
        constructor
        · intro h j ⟨h1, h2⟩
          rw [← Function.update_of_ne h1 (v (bondLeft e)) u]; exact h j h2
        · intro h j h2
          by_cases h1 : j = bondLeft e
          · subst h1; exact hmid_l
          · dsimp only [mid]; rw [Function.update_of_ne h1]; exact h j ⟨h1, h2⟩
      rw [ite_eq_left hleft, if_congr hright_iff rfl rfl, hmid_l, hmid_r]
      split_ifs <;> ring
    · intro x _ hx
      unfold embedSite localMatrix
      simp only [Matrix.of_apply, Finset.mem_singleton]
      by_cases h1 : ∀ j, j ≠ bondLeft e → u j = x j
      · by_cases h2 : ∀ j, j ≠ bondRight e → x j = v j
        · exfalso; apply hx; funext j
          by_cases hj : j = bondLeft e
          · subst hj; dsimp only [mid]; rw [Function.update_self]; exact h2 _ hne
          · dsimp only [mid]; rw [Function.update_of_ne hj]; exact (h1 j hj).symm
        · dsimp only [u, v] at h2; rw [if_neg h2]; ring
      · dsimp only [u, v] at h1; rw [if_neg h1]; ring
    · intro h; exact absurd (Finset.mem_univ mid) h
  simpa only [Equiv.apply_symm_apply] using hmul

private lemma sum_pauliAxis (f : PauliAxis → ℂ) :
    (∑ a : PauliAxis, f a) = f .X + f .Y + f .Z := by
  change (∑ a ∈ ({.X, .Y, .Z} : Finset PauliAxis), f a) = f .X + f .Y + f .Z
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]

/-- Exact entrywise congruence between `QMA1D.Statement.xyzChainHam J h` and
    `(listToRationalXYZ J h).interpret.toMatrix`. -/
lemma xyzChainHam_eq_toMatrix (J h : List (ℚ × ℚ × ℚ)) (y z : Fin h.length → Bool) :
    xyzChainHam J h y z =
      (listToRationalXYZ J h).interpret.toMatrix (boolToFinBasis h.length y)
        (boolToFinBasis h.length z) := by
  unfold XYZChain.toMatrix RationalXYZChain.interpret boolToFinBasis
  simp only [Equiv.trans_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply]
  unfold xyzChainHam
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    listToRationalXYZ, Rat.cast_zero, Complex.ofReal_zero, zero_mul, zero_add]
  congr 1
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [sum_pauliAxis]
    simp only [Complex.ofReal_ratCast]
    have hX := cslibPauli_bond_eq_embedBond e .X y z
    have hY := cslibPauli_bond_eq_embedBond e .Y y z
    have hZ := cslibPauli_bond_eq_embedBond e .Z y z
    dsimp only [cslibPauli, bondLeft, bondRight] at hX hY hZ
    rw [← hX, ← hY, ← hZ]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [sum_pauliAxis]
    simp only [Complex.ofReal_ratCast]
    have hX := cslibPauli_eq_embedSite i .X y z
    have hY := cslibPauli_eq_embedSite i .Y y z
    have hZ := cslibPauli_eq_embedSite i .Z y z
    dsimp only [cslibPauli] at hX hY hZ
    rw [← hX, ← hY, ← hZ]
    simp only [Matrix.smul_apply, smul_eq_mul]

/-- Exact Rayleigh-quotient equality between `xyzChainHam` and `XYZChain.toMatrix`. -/
lemma rayleigh_xyzChainHam_eq (J h : List (ℚ × ℚ × ℚ)) (ψ : Qubits h.length) :
    (star ψ.ofLp ⬝ᵥ (xyzChainHam J h *ᵥ ψ.ofLp)).re =
      QMA1D.rayleigh (listToRationalXYZ J h).interpret.toMatrix
        (fun s => ψ.ofLp ((boolToFinBasis h.length).symm s)) := by
  unfold QMA1D.rayleigh QMA1D.innerVec
  congr 1
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  rw [← (boolToFinBasis h.length).sum_comp]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Equiv.symm_apply_apply]
  congr 1
  rw [← (boolToFinBasis h.length).sum_comp]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Equiv.symm_apply_apply, xyzChainHam_eq_toMatrix J h y z]

lemma vecNormSq_boolToFinBasis {m : ℕ} (ψ : Qubits m) :
    QMA1D.vecNormSq (fun s => ψ.ofLp ((boolToFinBasis m).symm s)) = ‖ψ‖ ^ 2 := by
  unfold QMA1D.vecNormSq QMA1D.innerVec
  rw [EuclideanSpace.norm_sq_eq, ← (boolToFinBasis m).sum_comp, Complex.re_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  dsimp only
  rw [Equiv.symm_apply_apply, RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re]

/-- Compactness attainment of `QMA1D.Emin` on `Fin d → ℂ` for `0 < d`. -/
lemma exists_Emin_attained {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ v : Fin d → ℂ, QMA1D.vecNormSq v = 1 ∧ QMA1D.rayleigh A v = QMA1D.Emin A := by
  let S : Set (Fin d → ℂ) := { v | QMA1D.vecNormSq v = 1 }
  have hcont_norm : Continuous (QMA1D.vecNormSq (ι := Fin d)) := by
    unfold QMA1D.vecNormSq QMA1D.innerVec
    simp only [RCLike.star_def]
    fun_prop
  have hclosed : IsClosed S := isClosed_eq hcont_norm continuous_const
  have hbound : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro x
    have hle : ‖v x‖ ^ 2 ≤ QMA1D.vecNormSq v := by
      unfold QMA1D.vecNormSq QMA1D.innerVec
      rw [Complex.re_sum]
      have hterm : ∀ y : Fin d, (star (v y) * v y).re = ‖v y‖ ^ 2 := fun y => by
        rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      simp_rw [hterm]
      exact Finset.single_le_sum (fun y _ => sq_nonneg ‖v y‖) (Finset.mem_univ x)
    rw [hv] at hle
    nlinarith [norm_nonneg (v x)]
  have hcomp : IsCompact S := Metric.isCompact_of_isClosed_isBounded hclosed hbound
  have hne : S.Nonempty := by
    let e0 : Fin d → ℂ := fun x => if x = ⟨0, hd⟩ then 1 else 0
    refine ⟨e0, ?_⟩
    show QMA1D.vecNormSq e0 = 1
    unfold QMA1D.vecNormSq QMA1D.innerVec
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp [e0]
    · intro x _ hx; simp [e0, hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hcont_ray : Continuous (QMA1D.rayleigh A) := by
    unfold QMA1D.rayleigh QMA1D.innerVec
    simp only [Matrix.mulVec, dotProduct, RCLike.star_def]
    fun_prop
  obtain ⟨v0, hv0_mem, hv0_min⟩ := hcomp.exists_isMinOn hne hcont_ray.continuousOn
  refine ⟨v0, hv0_mem, ?_⟩
  apply le_antisymm
  · refine le_csInf ⟨QMA1D.rayleigh A v0, v0, hv0_mem, rfl⟩ ?_
    rintro r ⟨v, hv, rfl⟩
    exact hv0_min hv
  · refine csInf_le ?_ ⟨v0, hv0_mem, rfl⟩
    refine ⟨QMA1D.rayleigh A v0, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    exact hv0_min hv

lemma Emin_le_iff_exists_qubit (J h : List (ℚ × ℚ × ℚ)) (a : ℝ) :
    QMA1D.Emin (listToRationalXYZ J h).interpret.toMatrix ≤ a ↔
      ∃ ψ : Qubits h.length, ‖ψ‖ = 1 ∧ (star ψ.ofLp ⬝ᵥ (xyzChainHam J h *ᵥ ψ.ofLp)).re ≤ a := by
  constructor
  · intro hle
    obtain ⟨v0, hv0_norm, hv0_min⟩ :=
      exists_Emin_attained (by positivity : 0 < 2 ^ h.length)
        (listToRationalXYZ J h).interpret.toMatrix
    let ψ : Qubits h.length := WithLp.toLp 2 (fun y => v0 (boolToFinBasis h.length y))
    have hψ_norm : ‖ψ‖ = 1 := by
      have hsq : ‖ψ‖ ^ 2 = 1 := by
        rw [← vecNormSq_boolToFinBasis ψ]
        have hfun : (fun s => ψ.ofLp ((boolToFinBasis h.length).symm s)) = v0 := by
          funext s; simp [ψ]
        rw [hfun, hv0_norm]
      nlinarith [norm_nonneg ψ]
    refine ⟨ψ, hψ_norm, ?_⟩
    rw [rayleigh_xyzChainHam_eq J h ψ]
    have hfun : (fun s => ψ.ofLp ((boolToFinBasis h.length).symm s)) = v0 := by
      funext s; simp [ψ]
    rw [hfun, hv0_min]
    exact hle
  · rintro ⟨ψ, hψ, hle⟩
    have hv_norm : QMA1D.vecNormSq (fun s => ψ.ofLp ((boolToFinBasis h.length).symm s)) = 1 := by
      rw [vecNormSq_boolToFinBasis, hψ, one_pow]
    have hmin : BddBelow { r : ℝ | ∃ v : Fin (2 ^ h.length) → ℂ,
        QMA1D.vecNormSq v = 1 ∧ r = QMA1D.rayleigh (listToRationalXYZ J h).interpret.toMatrix v } := by
      refine ⟨-(∑ x : Fin (2 ^ h.length), ∑ y : Fin (2 ^ h.length),
        ‖(listToRationalXYZ J h).interpret.toMatrix x y‖), ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      unfold QMA1D.rayleigh QMA1D.innerVec
      have hcomp : ∀ x : Fin (2 ^ h.length), ‖w x‖ ≤ 1 := fun x => by
        have h1 : ‖w x‖ ^ 2 ≤ QMA1D.vecNormSq w := by
          unfold QMA1D.vecNormSq QMA1D.innerVec
          rw [Complex.re_sum]
          have ht : ∀ y, (star (w y) * w y).re = ‖w y‖ ^ 2 := fun y => by
            rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
          simp_rw [ht]
          exact Finset.single_le_sum (fun y _ => sq_nonneg ‖w y‖) (Finset.mem_univ x)
        rw [hw] at h1
        nlinarith [norm_nonneg (w x)]
      have habs : |(∑ x, star (w x) * ((listToRationalXYZ J h).interpret.toMatrix *ᵥ w) x).re| ≤
          ∑ x, ∑ y, ‖(listToRationalXYZ J h).interpret.toMatrix x y‖ := by
        calc |(∑ x, star (w x) * ((listToRationalXYZ J h).interpret.toMatrix *ᵥ w) x).re|
            ≤ ‖∑ x, star (w x) * ((listToRationalXYZ J h).interpret.toMatrix *ᵥ w) x‖ :=
              Complex.abs_re_le_norm _
          _ ≤ ∑ x, ‖star (w x) * ∑ y, (listToRationalXYZ J h).interpret.toMatrix x y * w y‖ :=
              norm_sum_le _ _
          _ ≤ ∑ x, ∑ y, ‖(listToRationalXYZ J h).interpret.toMatrix x y‖ := by
              refine Finset.sum_le_sum fun x _ => ?_
              rw [norm_mul, RCLike.star_def, Complex.norm_conj]
              calc ‖w x‖ * ‖∑ y, (listToRationalXYZ J h).interpret.toMatrix x y * w y‖
                  ≤ 1 * ∑ y, ‖(listToRationalXYZ J h).interpret.toMatrix x y * w y‖ :=
                    mul_le_mul (hcomp x) (norm_sum_le _ _) (norm_nonneg _) zero_le_one
                _ = ∑ y, ‖(listToRationalXYZ J h).interpret.toMatrix x y‖ * ‖w y‖ := by
                    simp only [one_mul, norm_mul]
                _ ≤ ∑ y, ‖(listToRationalXYZ J h).interpret.toMatrix x y‖ :=
                    Finset.sum_le_sum fun y _ =>
                      mul_le_of_le_one_right (norm_nonneg _) (hcomp y)
      linarith [(abs_le.mp habs).1]
    have hcs : QMA1D.Emin (listToRationalXYZ J h).interpret.toMatrix ≤
        QMA1D.rayleigh (listToRationalXYZ J h).interpret.toMatrix
          (fun s => ψ.ofLp ((boolToFinBasis h.length).symm s)) :=
      csInf_le hmin ⟨_, hv_norm, rfl⟩
    rw [← rayleigh_xyzChainHam_eq J h ψ] at hcs
    exact hcs.trans hle

lemma le_Emin_iff_forall_qubit (J h : List (ℚ × ℚ × ℚ)) (b : ℝ) :
    b ≤ QMA1D.Emin (listToRationalXYZ J h).interpret.toMatrix ↔
      ∀ ψ : Qubits h.length, ‖ψ‖ = 1 → b ≤ (star ψ.ofLp ⬝ᵥ (xyzChainHam J h *ᵥ ψ.ofLp)).re := by
  constructor
  · intro hge ψ hψ
    have hle := (Emin_le_iff_exists_qubit J h
      (star ψ.ofLp ⬝ᵥ (xyzChainHam J h *ᵥ ψ.ofLp)).re).mpr ⟨ψ, hψ, le_rfl⟩
    exact hge.trans hle
  · intro hall
    obtain ⟨v0, hv0_norm, hv0_min⟩ :=
      exists_Emin_attained (by positivity : 0 < 2 ^ h.length)
        (listToRationalXYZ J h).interpret.toMatrix
    let ψ : Qubits h.length := WithLp.toLp 2 (fun y => v0 (boolToFinBasis h.length y))
    have hψ_norm : ‖ψ‖ = 1 := by
      have hsq : ‖ψ‖ ^ 2 = 1 := by
        rw [← vecNormSq_boolToFinBasis ψ]
        have hfun : (fun s => ψ.ofLp ((boolToFinBasis h.length).symm s)) = v0 := by
          funext s; simp [ψ]
        rw [hfun, hv0_norm]
      nlinarith [norm_nonneg ψ]
    have := hall ψ hψ_norm
    rw [rayleigh_xyzChainHam_eq J h ψ] at this
    have hfun : (fun s => ψ.ofLp ((boolToFinBasis h.length).symm s)) = v0 := by
      funext s; simp [ψ]
    rwa [hfun, hv0_min] at this

/-! ## Section 2: General `PromiseQMA (2/3) (1/3)` Membership via `openXYZUniformVerifier` -/

private def toBinaryRecord (q : ℚ) : BinaryRational :=
  ⟨⟨decide (q.num < 0), q.num.natAbs.bits⟩, q.den.bits⟩

private theorem toBinaryRecord_value (q : ℚ) : (toBinaryRecord q).value = q := by
  have hbits : ∀ n : ℕ, binaryValueLE n.bits = n := fun n => by
    have he : ∀ xs : List Bool, binaryValueLE xs = xs.foldr Nat.bit 0 := fun xs => by
      induction xs with
      | nil => rfl
      | cons x xs ih => simp only [binaryValueLE, List.foldr_cons, ih]; cases x <;> simp [Nat.bit] <;> omega
    rw [he, Nat.foldr_bit_bits]
  rw [BinaryRational.value]
  simp only [toBinaryRecord, BinaryInteger.value, hbits]
  rw [show (if decide (q.num < 0) then -(q.num.natAbs : ℤ) else q.num.natAbs) = q.num by
    cases h : q.num <;> simp <;> omega]
  exact Rat.num_div_den q

private def xyzCellBits (a : OpenXYZLetter) : List Bool :=
  [(letterBitPairs a).1.1, (letterBitPairs a).1.2, (letterBitPairs a).2.1, (letterBitPairs a).2.2]

private def xyzRecordBits (q : ℚ) : List Bool :=
  xyzCellBits (.inl (some (.inr (decide (q.num < 0))))) ++
  (q.num.natAbs.bits.flatMap fun b => xyzCellBits (.inl (some (.inl (.inl b))))) ++
  (q.den.bits.flatMap fun b => xyzCellBits (.inl (some (.inl (.inr b))))) ++
  xyzCellBits (.inl none)

private theorem xyzRecordBits_polytime : ComputableInPolyTime xyzRecordBits encRat encBits := by
  have hn := ComputableInPolyTime.rat_num
  have hd := ComputableInPolyTime.rat_den
  have hs := ComputableInPolyTime.intBin_lt' hn (ComputableInPolyTime.const 0)
  let flat (f : Bool → List Bool) (x : List Bool) := x.flatMap f
  have hf (f : Bool → List Bool) : ComputableInPolyTime (flat f) encBits encBits := by
    have hbit := ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits) f
    have hList := ComputableInPolyTime.bitsToList.comp hbit
    exact ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.bitsToList
        (hList.comp (ComputableInPolyTime.snd _ _)))
  have hSign := (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
    (fun b => xyzCellBits (.inl (some (.inr b))))).comp hs
  have hNum := (hf fun b => xyzCellBits (.inl (some (.inl (.inl b))))).comp
    (ComputableInPolyTime.natBits.comp (ComputableInPolyTime.intBin_natAbs.comp hn))
  have hDen := (hf fun b => xyzCellBits (.inl (some (.inl (.inr b))))).comp
    (ComputableInPolyTime.natBits.comp hd)
  exact ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend hSign hNum) hDen)
    (ComputableInPolyTime.const (xyzCellBits (.inl none)))

private theorem encodedCells_eq_flatMap (xs : List OpenXYZLetter) :
    xyzPairBits (xyzBitPairs xs) = xs.flatMap xyzCellBits := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [xyzBitPairs, List.flatMap_cons, xyzPairBits, List.flatMap_append,
      List.flatMap_nil, List.append_nil] at ih ⊢
    simp only [xyzCellBits, List.cons_append]
    exact congrArg (fun tail => (letterBitPairs a).1.1 :: (letterBitPairs a).1.2 ::
      (letterBitPairs a).2.1 :: (letterBitPairs a).2.2 :: tail) ih

private theorem encOpenXYZBits_of_records (rs : List ℚ) (k : ℕ) :
    encOpenXYZBits (rs.map toBinaryRecord, k) =
      rs.flatMap xyzRecordBits ++ (List.replicate k (xyzCellBits (.inr ()))).flatten := by
  change xyzPairBits (xyzBitPairs (encOpenXYZ (rs.map toBinaryRecord, k))) = _
  rw [encodedCells_eq_flatMap]
  have hBody (qs : List ℚ) :
      ((encodedRows binaryRationalWord (qs.map toBinaryRecord)).map Sum.inl).flatMap xyzCellBits =
        qs.flatMap xyzRecordBits := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      simp only [encodedRows, List.map_cons, List.flatMap_cons, List.map_append, List.map_map,
        List.flatMap_append, Function.comp_def] at ih ⊢
      rw [ih]
      simp [binaryRationalWord, toBinaryRecord, xyzRecordBits, List.flatMap_map,
        List.flatMap_append, List.append_assoc]
  rw [encOpenXYZ, List.flatMap_append, hBody]
  simp [List.map_replicate, List.flatMap_replicate]

private theorem xyzRecordBits_length_dvd4 (q : ℚ) : 4 ∣ (xyzRecordBits q).length := by
  simp only [xyzRecordBits, xyzCellBits, List.length_append, List.length_flatMap, List.length_cons,
    List.length_nil]
  have h4 (l : List Bool) : (l.map (fun _ => 4)).sum = 4 * l.length := by
    induction l with
    | nil => simp
    | cons _ _ ih => simp [ih]; omega
  rw [h4, h4]; omega

private theorem flatMap_xyzRecordBits_length_dvd4 (rs : List ℚ) :
    4 ∣ (rs.flatMap xyzRecordBits).length := by
  induction rs with
  | nil => simp
  | cons q qs ih =>
    rw [List.flatMap_cons, List.length_append]
    exact dvd_add (xyzRecordBits_length_dvd4 q) ih

private theorem polyEval_polytime (S : Polynomial ℕ) :
    ComputableInPolyTime S.eval encUnary encUnary := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [Polynomial.eval_add] using ComputableInPolyTime.unary_add' hp hq
  | monomial d a =>
    have hpow : ComputableInPolyTime (fun n : ℕ => n ^ d) encUnary encUnary := by
      induction d with
      | zero => simpa only [pow_zero] using ComputableInPolyTime.const 1
      | succ k ih =>
        simpa only [pow_succ] using ComputableInPolyTime.unary_mul' ih (ComputableInPolyTime.id' (encIn := encUnary))
    simpa only [Polynomial.eval_monomial] using
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const a) hpow

private lemma cast_qubits_norm {m n : ℕ} (h : m = n) (v : Qubits m) : ‖h ▸ v‖ = ‖v‖ := by
  subst h; rfl

private lemma cast_qubits_symm {m n : ℕ} (h : m = n) (v : Qubits m) : h.symm ▸ (h ▸ v) = v := by
  subst h; rfl

private lemma cast_qubits_congr {a b : ℕ} (f : ℕ → ℕ) (h : a = b) (v : Qubits (f a)) :
    (h ▸ v : Qubits (f b)) = congrArg f h ▸ v := by subst h; rfl

private lemma preprocessedVerifier_transfer (V : UniformVerifierFamily) (L : ℕ → ℕ)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (C : (n : ℕ) → Cslib.Circuits.Circuit signature n (L n))
    (hC : ComputableInPolyTime (fun n => (C n).code) encUnary encCode)
    (w y : List Bool) (hy_len : y.length = L w.length)
    (hc : ∀ i : Fin (L w.length),
      (C w.length).eval interpretation (fun j => w.getD j.val false) i = y.getD i.val false) :
    let W := preprocessedVerifier V L hL C hC
    ((∃ v : Qubits (V.witnessLength y.length), ‖v‖ = 1 ∧ (2 / 3 : ℝ) ≤ V.acceptProb y v) →
      ∃ v : Qubits (W.witnessLength w.length), ‖v‖ = 1 ∧ (2 / 3 : ℝ) ≤ W.acceptProb w v) ∧
    ((∀ v : Qubits (V.witnessLength y.length), ‖v‖ = 1 → V.acceptProb y v ≤ (1 / 3 : ℝ)) →
      ∀ v : Qubits (W.witnessLength w.length), ‖v‖ = 1 → W.acceptProb w v ≤ (1 / 3 : ℝ)) := by
  intro W
  have hAcc (v : Qubits (V.witnessLength (L w.length))) :
      W.acceptProb w v = V.acceptProb y (congrArg V.witnessLength hy_len.symm ▸ v) := by
    have h1 := preprocessedVerifier_acceptProb V hL hC w y hy_len hc v
    rwa [cast_qubits_congr V.witnessLength hy_len.symm v] at h1
  constructor
  · rintro ⟨v, hv_norm, hv_acc⟩
    let v' : Qubits (W.witnessLength w.length) := congrArg V.witnessLength hy_len ▸ v
    refine ⟨v', (cast_qubits_norm _ v).trans hv_norm, ?_⟩
    change (2 / 3 : ℝ) ≤ W.acceptProb w v'
    rw [hAcc v', cast_qubits_symm (congrArg V.witnessLength hy_len) v]
    exact hv_acc
  · intro hsound v hv
    change W.acceptProb w v ≤ (1 / 3 : ℝ)
    rw [hAcc v]
    exact hsound _ ((cast_qubits_norm _ v).trans hv)

/-- Any promise problem that reduces in polynomial time to rational records `(vals x, gapBound x)`
    satisfying `cslibOpenXYZ` (where `gapBound` depends only on input length) belongs to
    `PromiseQMA (2/3) (1/3)`. -/
theorem promiseQMA_of_openXYZ_records {α : Type} {enc : α ↪ List Bool}
    {P : Cslib.Complexity.PromiseProblem α}
    (vals : List Bool → List ℚ) (gap : ℕ → ℕ)
    (hvals : ComputableInPolyTime vals encBits (encList encRat))
    (hgap : ComputableInPolyTime gap encUnary encUnary)
    (hyes : ∀ x ∈ P.yes, ∀ k, gap (enc x).length ≤ k →
      ((vals (enc x)).map toBinaryRecord, k) ∈ cslibOpenXYZ.yes)
    (hno : ∀ x ∈ P.no, ∀ k, gap (enc x).length ≤ k →
      ((vals (enc x)).map toBinaryRecord, k) ∈ cslibOpenXYZ.no) :
    P ∈ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc := by
  let body (w : List Bool) : List Bool := (vals w).flatMap xyzRecordBits
  have hbody : ComputableInPolyTime body encBits encBits :=
    ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.flatMapWithInput hvals
        (ComputableInPolyTime.bitsToList.comp (xyzRecordBits_polytime.comp (ComputableInPolyTime.snd _ _))))
  obtain ⟨S, hS⟩ := hbody.polyBounded_length.exists_polynomial
  let L (l : ℕ) : ℕ := 4 * (S.eval l + gap l)
  let padCount (w : List Bool) : ℕ := S.eval w.length + gap w.length - (body w).length / 4
  let padded (w : List Bool) : List Bool :=
    body w ++ (List.replicate (padCount w) (xyzCellBits (.inr ()))).flatten
  have hL : ComputableInPolyTime L encUnary encUnary := by
    have hSp := polyEval_polytime S
    unfold L; fun_prop
  have hpadded : ComputableInPolyTime padded encBits encBits := by
    have hl := ComputableInPolyTime.length_bits
    have hcnt := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_add' ((polyEval_polytime S).comp hl) (hgap.comp hl))
      ((ComputableInPolyTime.unary_div_const 4).comp (hl.comp hbody))
    have hrep := ComputableInPolyTime.replicate hcnt
      (ComputableInPolyTime.const (encOut := encList encBool) (xyzCellBits (.inr ())))
    exact ComputableInPolyTime.bitsAppend hbody
      (ComputableInPolyTime.listToBits.comp ((ComputableInPolyTime.flatten encBool).comp hrep))
  have hF : ComputableInPolyTime (fun z : ℕ × List Bool => padded z.2)
      (encPair encUnary encBits) encBits := hpadded.comp (ComputableInPolyTime.snd _ _)
  obtain ⟨C, hC, hEval⟩ := CircuitValue.exists_uniformCircuitFamily
    (ComputableInPolyTime.id' (encIn := encUnary)) hL hF
  let V := openXYZUniformVerifier
  let W := preprocessedVerifier V L hL C hC
  refine ⟨W, fun x => ?_⟩
  let w := enc x
  let k := padCount w
  let z : OpenXYZInput := ((vals w).map toBinaryRecord, k)
  let y := padded w
  have hdvd : 4 ∣ (body w).length := flatMap_xyzRecordBits_length_dvd4 (vals w)
  have hleS : (body w).length ≤ S.eval w.length := hS w
  have hk_ge : gap w.length ≤ k := by dsimp [k, padCount]; omega
  have hy_len : y.length = L w.length := by
    dsimp [y, padded, L, padCount]
    rw [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate,
      smul_eq_mul]
    have h4 : (xyzCellBits (.inr ())).length = 4 := rfl
    rw [h4]
    obtain ⟨m, hm⟩ := hdvd
    omega
  have hz_eq : y = encOpenXYZBits z := (encOpenXYZBits_of_records (vals w) k).symm
  have hc' (i : Fin (L w.length)) :
      (C w.length).eval interpretation (fun j => w.getD j.val false) i = y.getD i.val false := by
    have hw : List.ofFn (fun j : Fin w.length => w.getD j.val false) = w := by
      apply List.ext_getElem (by simp)
      intro j hj _; simp [List.getD_eq_getElem?_getD]
    simpa only [hw] using hEval w.length (fun j => w.getD j.val false) i
  obtain ⟨hTrYes, hTrNo⟩ := preprocessedVerifier_transfer V L hL C hC w y hy_len hc'
  constructor
  · intro hx
    have hv := (openXYZUniformVerifier_isQMAVerifier z).1 (hyes x hx k hk_ge)
    rw [← hz_eq] at hv
    exact hTrYes hv
  · intro hx
    have hsound := (openXYZUniformVerifier_isQMAVerifier z).2 (hno x hx k hk_ge)
    rw [← hz_eq] at hsound
    exact hTrNo hsound

/-! ## Section 3: `PromiseQMA (2/3) (1/3)` Membership for `xyzChain` and `fixedExchangeChain` -/

/-- Flatten a list of rational triples into `[x₀, y₀, z₀, x₁, y₁, z₁, ...]`. -/
def flattenTriples (ts : List (ℚ × ℚ × ℚ)) : List ℚ :=
  ts.flatMap fun t => [t.1, t.2.1, t.2.2]

private lemma flattenTriples_polytime :
    ComputableInPolyTime flattenTriples (encList encRatTriple) (encList encRat) := by
  have ha : ComputableInPolyTime (fun t : ℚ × ℚ × ℚ => t.1) encRatTriple encRat :=
    ComputableInPolyTime.fst encRat (encPair encRat encRat)
  have hb : ComputableInPolyTime (fun t : ℚ × ℚ × ℚ => t.2.1) encRatTriple encRat :=
    (ComputableInPolyTime.fst encRat encRat).comp (ComputableInPolyTime.snd encRat (encPair encRat encRat))
  have hc : ComputableInPolyTime (fun t : ℚ × ℚ × ℚ => t.2.2) encRatTriple encRat :=
    (ComputableInPolyTime.snd encRat encRat).comp (ComputableInPolyTime.snd encRat (encPair encRat encRat))
  have hnil : ComputableInPolyTime (fun _ : ℚ × ℚ × ℚ => ([] : List ℚ)) encRatTriple (encList encRat) :=
    ComputableInPolyTime.const []
  have h1c : ComputableInPolyTime (fun t : ℚ × ℚ × ℚ => [t.2.2]) encRatTriple (encList encRat) :=
    ((ComputableInPolyTime.cons encRat).comp (hc.prod hnil)).of_enc_eq fun _ => rfl
  have h1b : ComputableInPolyTime (fun t : ℚ × ℚ × ℚ => [t.2.1, t.2.2]) encRatTriple (encList encRat) :=
    ((ComputableInPolyTime.cons encRat).comp (hb.prod h1c)).of_enc_eq fun _ => rfl
  have h1 : ComputableInPolyTime (fun t : ℚ × ℚ × ℚ => [t.1, t.2.1, t.2.2]) encRatTriple (encList encRat) :=
    ((ComputableInPolyTime.cons encRat).comp (ha.prod h1b)).of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.flatten encRat).comp (ComputableInPolyTime.map h1)).of_enc_eq fun ts =>
    congrArg (encList encRat) (by
      induction ts with
      | nil => rfl
      | cons x xs ih => exact congrArg (([x.1, x.2.1, x.2.2] : List ℚ) ++ ·) ih)

private lemma roundDyadicRat_polytime :
    ComputableInPolyTime (fun p : ℕ × ℚ => roundDyadicRat p.1 p.2) (encPair encUnary encRat) encRat := by
  have hPow := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const (2 : ℚ))
    (ComputableInPolyTime.fst encUnary encRat)
  have hMul := ComputableInPolyTime.rat_mul' hPow (ComputableInPolyTime.snd encUnary encRat)
  exact ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_intCast.comp (ComputableInPolyTime.rat_floor.comp hMul)) hPow

private def xyzNormScale (l : ℕ) : ℕ := 2 * (l + 1)
private def xyzNormGap (l : ℕ) : ℕ := 2 * (xyzNormScale l) ^ 2
private def xyzNormPrec (l : ℕ) : ℕ := 128 * (l + 1) * (xyzNormScale l) ^ 2

private def xyzNormCoeff (l : ℕ) (q : ℚ) : ℚ :=
  roundDyadicRat (xyzNormPrec l) ((1 / (xyzNormScale l : ℚ)) * q)

private def xyzNormLower (l : ℕ) (a : ℚ) : ℚ :=
  roundDyadicRat (xyzNormPrec l) (a / (xyzNormScale l : ℚ) + 1 / (8 * (xyzNormScale l : ℚ) ^ 2))

private def xyzNormUpper (l : ℕ) (b : ℚ) : ℚ :=
  roundDyadicRat (xyzNormPrec l) (b / (xyzNormScale l : ℚ) - 1 / (8 * (xyzNormScale l : ℚ) ^ 2))

private def xyzNormValues (inst : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ) : List ℚ :=
  let l := (encXYZChain inst).length
  0 :: ((flattenTriples inst.1 ++ flattenTriples inst.2.1).map (xyzNormCoeff l) ++
    [xyzNormLower l inst.2.2.1, xyzNormUpper l inst.2.2.2.1])

private lemma xyzNormValues_polytime :
    ComputableInPolyTime xyzNormValues encXYZChain (encList encRat) := by
  let E := encXYZChain
  have hJ : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ => x.1)
      E (encList encRatTriple) := ComputableInPolyTime.fst _ _
  have hH : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ => x.2.1)
      E (encList encRatTriple) := (ComputableInPolyTime.snd _ _).fst'
  have ha : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ => x.2.2.1)
      E encRat := (ComputableInPolyTime.snd _ _).snd'.fst'
  have hb : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ => x.2.2.2.1)
      E encRat := (ComputableInPolyTime.snd _ _).snd'.snd'.fst'
  have hl : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ => (encXYZChain x).length)
      E encUnary := ComputableInPolyTime.encoding_length encXYZChain
  have hscaleU : ComputableInPolyTime xyzNormScale encUnary encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
        (ComputableInPolyTime.const 1))
  have hprecU : ComputableInPolyTime xyzNormPrec encUnary encUnary := by
    have hsq : ComputableInPolyTime (fun l => (xyzNormScale l) ^ 2) encUnary encUnary := by
      simpa only [pow_two] using ComputableInPolyTime.unary_mul' hscaleU hscaleU
    exact ComputableInPolyTime.unary_mul'
      (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 128)
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
          (ComputableInPolyTime.const 1))) hsq
  have hcoeff : ComputableInPolyTime (fun p : ℕ × ℚ => xyzNormCoeff p.1 p.2) (encPair encUnary encRat) encRat := by
    have hf := ComputableInPolyTime.fst encUnary encRat
    have hwQ : ComputableInPolyTime (fun p : ℕ × ℚ => (xyzNormScale p.1 : ℚ)) (encPair encUnary encRat) encRat :=
      ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp (hscaleU.comp hf))
    have hmul : ComputableInPolyTime (fun p : ℕ × ℚ => (1 / (xyzNormScale p.1 : ℚ)) * p.2)
        (encPair encUnary encRat) encRat :=
      (ComputableInPolyTime.rat_mul'
        (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (1 : ℚ)) hwQ)
        (ComputableInPolyTime.snd encUnary encRat)).of_enc_eq fun _ => rfl
    exact (roundDyadicRat_polytime.comp ((hprecU.comp hf).prod hmul)).of_enc_eq fun _ => rfl
  have hflat : ComputableInPolyTime (fun x => flattenTriples x.1 ++ flattenTriples x.2.1) E (encList encRat) :=
    ((ComputableInPolyTime.listAppend encRat).comp
      ((flattenTriples_polytime.comp hJ).prod (flattenTriples_polytime.comp hH))).of_enc_eq fun _ => rfl
  have hmap : ComputableInPolyTime
      (fun x => (flattenTriples x.1 ++ flattenTriples x.2.1).map (xyzNormCoeff (encXYZChain x).length))
      E (encList encRat) :=
    ComputableInPolyTime.mapWith hcoeff hl hflat
  have hwQ : ComputableInPolyTime (fun x => (xyzNormScale (encXYZChain x).length : ℚ)) E encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp (hscaleU.comp hl))
  have hwSq : ComputableInPolyTime (fun x => (xyzNormScale (encXYZChain x).length : ℚ) ^ 2) E encRat :=
    (ComputableInPolyTime.rat_mul' hwQ hwQ).of_enc_eq fun _ => congrArg encRat (by ring)
  have hslack : ComputableInPolyTime (fun x => 1 / (8 * (xyzNormScale (encXYZChain x).length : ℚ) ^ 2)) E encRat :=
    (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (1 : ℚ))
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (8 : ℚ)) hwSq)).of_enc_eq fun _ => rfl
  have hA : ComputableInPolyTime (fun x => xyzNormLower (encXYZChain x).length x.2.2.1) E encRat :=
    (roundDyadicRat_polytime.comp ((hprecU.comp hl).prod
      (ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_div' ha hwQ) hslack))).of_enc_eq fun _ => rfl
  have hB : ComputableInPolyTime (fun x => xyzNormUpper (encXYZChain x).length x.2.2.2.1) E encRat :=
    (roundDyadicRat_polytime.comp ((hprecU.comp hl).prod
      (ComputableInPolyTime.rat_sub' (ComputableInPolyTime.rat_div' hb hwQ) hslack))).of_enc_eq fun _ => rfl
  have hnil : ComputableInPolyTime (fun _ : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ => ([] : List ℚ))
      E (encList encRat) := ComputableInPolyTime.const []
  have hB1 : ComputableInPolyTime (fun x => [xyzNormUpper (encXYZChain x).length x.2.2.2.1]) E (encList encRat) :=
    ((ComputableInPolyTime.cons encRat).comp (hB.prod hnil)).of_enc_eq fun _ => rfl
  have hpair : ComputableInPolyTime
      (fun x => [xyzNormLower (encXYZChain x).length x.2.2.1, xyzNormUpper (encXYZChain x).length x.2.2.2.1])
      E (encList encRat) :=
    ((ComputableInPolyTime.cons encRat).comp (hA.prod hB1)).of_enc_eq fun _ => rfl
  have happ := ((ComputableInPolyTime.listAppend encRat).comp (hmap.prod hpair)).of_enc_eq fun _ => rfl
  exact ((ComputableInPolyTime.cons encRat).comp
    ((ComputableInPolyTime.const (0 : ℚ)).prod happ)).of_enc_eq fun _ => rfl

private lemma length_bounds_encXYZChain (J h : List (ℚ × ℚ × ℚ)) (a b : ℚ) (k : ℕ) :
    h.length ≤ (encXYZChain (J, h, a, b, k)).length ∧
    k ≤ (encXYZChain (J, h, a, b, k)).length := by
  have hlist_len : ∀ l : List (ℚ × ℚ × ℚ), l.length ≤ (encList encRatTriple l).length := fun l => by
    induction l with
    | nil => simp
    | cons _ _ ih => rw [encList_cons, List.length_append, length_frame]; simp only [List.length_cons]; omega
  unfold encXYZChain
  have h1 := length_le_encPair_right (encList encRatTriple)
    (encPair (encList encRatTriple) (encPair encRat (encPair encRat encUnary))) (J, h, a, b, k)
  have h2 := length_le_encPair_left (encList encRatTriple)
    (encPair encRat (encPair encRat encUnary)) (h, a, b, k)
  have h3 := length_le_encPair_right (encList encRatTriple)
    (encPair encRat (encPair encRat encUnary)) (h, a, b, k)
  have h4 := length_le_encPair_right encRat (encPair encRat encUnary) (a, b, k)
  have h5 := length_le_encPair_right encRat encUnary (b, k)
  have h6 : (encUnary k).length = k := by simp
  dsimp only at h1 h2 h3 h4 h5
  exact ⟨(hlist_len h).trans (h2.trans h1), by omega⟩

lemma xyzValues_eq_explicit {n : ℕ} (H : RationalXYZChain n) (a b : ℚ) :
    xyzValues H a b =
      H.scalar ::
        (((List.ofFn fun e : Fin (n - 1) => [H.exchange e .X, H.exchange e .Y, H.exchange e .Z]).flatten ++
          (List.ofFn fun i : Fin n => [H.field i .X, H.field i .Y, H.field i .Z]).flatten) ++ [a, b]) := by
  have h1 : ∀ {m : ℕ} (f : Fin m → PauliAxis → ℚ),
      (List.ofFn fun i : Fin m => List.ofFn fun j : Fin 3 => f i (![.X, .Y, .Z] j)) =
      (List.ofFn fun i : Fin m => [f i .X, f i .Y, f i .Z]) := fun f => by
    apply congrArg List.ofFn; funext i; simp [List.ofFn_succ]
  change H.scalar :: (((List.ofFn fun e : Fin (n - 1) => List.ofFn fun j : Fin 3 => H.exchange e (![.X, .Y, .Z] j)).flatten ++
      (List.ofFn fun i : Fin n => List.ofFn fun j : Fin 3 => H.field i (![.X, .Y, .Z] j)).flatten) ++ [a, b]) = _
  rw [h1, h1]

lemma getD_flatten_triples {m : ℕ} (f : Fin m → PauliAxis → ℚ) :
    let l := (List.ofFn fun k : Fin m => [f k .X, f k .Y, f k .Z]).flatten
    l.length = 3 * m ∧
    ∀ i : Fin m, l.getD (3 * i.val) 0 = f i .X ∧
      l.getD (3 * i.val + 1) 0 = f i .Y ∧
      l.getD (3 * i.val + 2) 0 = f i .Z := by
  induction m with
  | zero => exact ⟨by simp, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨hlen, hget⟩ := ih (fun k => f k.succ)
    have hcons : (List.ofFn fun k : Fin (m + 1) => [f k .X, f k .Y, f k .Z]).flatten =
        f 0 .X :: f 0 .Y :: f 0 .Z :: (List.ofFn fun k : Fin m => [f k.succ .X, f k.succ .Y, f k.succ .Z]).flatten := by
      rw [List.ofFn_succ, List.flatten_cons]; rfl
    rw [hcons]
    refine ⟨by simp [hlen]; omega, fun i => ?_⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · obtain ⟨hx, hy, hz⟩ := hget j
      simp only [Fin.val_succ]
      rw [show 3 * (j.val + 1) = (3 * j.val) + 3 by omega,
        show 3 * j.val + 3 + 1 = (3 * j.val + 1) + 3 by omega,
        show 3 * j.val + 3 + 2 = (3 * j.val + 2) + 3 by omega]
      exact ⟨by simpa using hx, by simpa using hy, by simpa using hz⟩

private lemma xyzNormValues_eq_xyzValues (J h : List (ℚ × ℚ × ℚ)) (a b : ℚ) (k : ℕ)
    (hJlen : J.length + 1 = h.length) :
    let l := (encXYZChain (J, h, a, b, k)).length
    let H := listToRationalXYZ J h
    let Q : RationalXYZChain h.length :=
      (H.scale (1 / (xyzNormScale l : ℚ))).roundDown (xyzNormPrec l)
    xyzNormValues (J, h, a, b, k) = xyzValues Q (xyzNormLower l a) (xyzNormUpper l b) := by
  intro l H Q
  have hflatMap_eq : ∀ {α β : Type} (xs : List α) (f : α → List β),
      xs.flatMap f = (xs.map f).flatten := fun xs f => by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have hflat_ex : flattenTriples J =
      (List.ofFn fun e : Fin (h.length - 1) => [H.exchange e .X, H.exchange e .Y, H.exchange e .Z]).flatten := by
    have hlen : J.length = h.length - 1 := by omega
    rw [flattenTriples]
    have hJof : J = List.ofFn (fun e : Fin (h.length - 1) => J.getD e.val (0, 0, 0)) := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi _
      simp [List.getD_eq_getElem?_getD, hi]
    conv_lhs => rw [hJof]
    rw [hflatMap_eq, List.map_ofFn]
    rfl
  have hflat_f : flattenTriples h =
      (List.ofFn fun i : Fin h.length => [H.field i .X, H.field i .Y, H.field i .Z]).flatten := by
    rw [flattenTriples]
    have hHof : h = List.ofFn (fun i : Fin h.length => h[i]) := by
      apply List.ext_getElem (by simp)
      intro i hi _; simp
    conv_lhs => rw [hHof]
    rw [hflatMap_eq, List.map_ofFn]
    rfl
  have h0 : 0 :: (flattenTriples J ++ flattenTriples h ++ [a, b]) = xyzValues H a b := by
    rw [xyzValues_eq_explicit, ← hflat_ex, ← hflat_f]
    rfl
  have hmap := xyzValues_mapCoefficients H a b (xyzNormLower l a) (xyzNormUpper l b) (xyzNormCoeff l)
  rw [← h0] at hmap
  have hQeq : Q = ⟨xyzNormCoeff l H.scalar, fun e axis => xyzNormCoeff l (H.exchange e axis),
      fun i axis => xyzNormCoeff l (H.field i axis)⟩ := rfl
  rw [← hQeq] at hmap
  rw [← hmap]
  have hS : xyzNormCoeff l H.scalar = 0 := by simp [H, listToRationalXYZ, xyzNormCoeff, roundDyadicRat]
  rw [hS]
  unfold xyzNormValues
  dsimp only [l]
  congr 1
  have hlen : (flattenTriples J ++ flattenTriples h ++ [a, b]).length + 1 - 3 =
      (flattenTriples J ++ flattenTriples h).length := by simp; omega
  change (flattenTriples J ++ flattenTriples h).map (xyzNormCoeff l) ++ _ =
    ((flattenTriples J ++ flattenTriples h ++ [a, b]).take
      ((flattenTriples J ++ flattenTriples h ++ [a, b]).length + 1 - 3)).map (xyzNormCoeff l) ++ _
  rw [hlen, List.take_append_length]

private lemma xyzNorm_promises (J h : List (ℚ × ℚ × ℚ)) (a b : ℚ) (k : ℕ)
    (hn : 0 < h.length) (hJlen : J.length + 1 = h.length)
    (hk : 0 < k) (hgap : (a : ℝ) + (k : ℝ)⁻¹ ≤ b)
    (hJb : ∀ c ∈ J, |c.1| ≤ (k : ℚ) ∧ |c.2.1| ≤ (k : ℚ) ∧ |c.2.2| ≤ (k : ℚ))
    (hHb : ∀ f ∈ h, |f.1| ≤ (k : ℚ) ∧ |f.2.1| ≤ (k : ℚ) ∧ |f.2.2| ≤ (k : ℚ)) :
    let l := (encXYZChain (J, h, a, b, k)).length
    let H := listToRationalXYZ J h
    let Q : RationalXYZChain h.length :=
      (H.scale (1 / (xyzNormScale l : ℚ))).roundDown (xyzNormPrec l)
    let A := xyzNormLower l a
    let B := xyzNormUpper l b
    Q.scalar = 0 ∧ (∀ e axis, |(Q.exchange e axis : ℝ)| ≤ 1) ∧
    (∀ i axis, |(Q.field i axis : ℝ)| ≤ 1) ∧
    1 / (xyzNormGap l : ℚ) ≤ B - A ∧
    (QMA1D.Emin (xyzHam H) ≤ (a : ℝ) → QMA1D.Emin (xyzHam Q) ≤ (A : ℝ)) ∧
    ((b : ℝ) ≤ QMA1D.Emin (xyzHam H) → (B : ℝ) ≤ QMA1D.Emin (xyzHam Q)) := by
  intro l H Q A B
  -- Directly invoke `Part1.normalizedPromises` by showing the parameters coincide with `p = Polynomial.X`
  have ⟨hnl, hkl⟩ := length_bounds_encXYZChain J h a b k
  let w := xyzNormScale l
  let r := xyzNormPrec l
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by unfold w xyzNormScale; omega)
  have hw2_pos : (0 : ℝ) < (w : ℝ) ^ 2 := by positivity
  have hr_mesh : 1 / (2 : ℝ) ^ r ≤ 1 / (128 * ((l : ℝ) + 1) * (w : ℝ) ^ 2) := by
    have hpow : r ≤ 2 ^ r := Nat.le_of_lt (Nat.lt_two_pow_self)
    have hcast : (128 * ((l : ℝ) + 1) * (w : ℝ) ^ 2) ≤ (2 : ℝ) ^ r := by
      simpa only [r, xyzNormPrec, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
        (Nat.cast_le (α := ℝ)).mpr hpow
    exact one_div_le_one_div_of_le (by positivity) hcast
  have hfloor (q : ℚ) : (q : ℝ) - 1 / (2 : ℝ) ^ r ≤ (roundDyadicRat r q : ℝ) ∧
      (roundDyadicRat r q : ℝ) ≤ (q : ℝ) := by
    rw [roundDyadicRat_eq]
    have h1 := abs_le.mp (roundDyadic_error r (q : ℝ))
    refine ⟨by linarith [h1.1], ?_⟩
    unfold roundDyadic
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
    exact (div_le_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using Int.floor_le ((2 : ℝ) ^ r * (q : ℝ)))
  have hmesh_half : 1 / (2 : ℝ) ^ r ≤ 1 / 2 := by
    refine hr_mesh.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast (show 1 ≤ w by unfold w xyzNormScale; omega)
    have h1 : (1 : ℝ) ≤ (w : ℝ) ^ 2 := one_le_pow₀ hw1
    nlinarith [show (0 : ℝ) ≤ l by positivity]
  have hmesh_tau : 1 / (2 : ℝ) ^ r ≤ 1 / (64 * (w : ℝ) ^ 2) := by
    refine hr_mesh.trans (one_div_le_one_div_of_le (by positivity) ?_)
    nlinarith [show (0 : ℝ) ≤ l by positivity]
  have hS : Q.scalar = 0 := by
    simp [Q, H, listToRationalXYZ, RationalXYZChain.scale, RationalXYZChain.roundDown, roundDyadicRat]
  have hJ_bound : ∀ e axis, |(Q.exchange e axis : ℝ)| ≤ 1 := fun e axis => by
    have he : e.val < J.length := by omega
    have hmem : J.getD e.val (0, 0, 0) ∈ J := by
      rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he
    have hab : |(H.exchange e axis : ℝ)| ≤ (k : ℝ) := by
      have := hJb _ hmem
      cases axis <;> simp only [H, listToRationalXYZ] <;> exact_mod_cast (by tauto)
    have hdiv : |((1 / (w : ℚ) * H.exchange e axis : ℚ) : ℝ)| ≤ 1 / 2 := by
      simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, abs_mul, abs_div,
        abs_one, abs_of_pos hw_pos]
      rw [one_div_mul_eq_div, div_le_div_iff₀ hw_pos (by norm_num)]
      have hkw : 2 * (k : ℝ) ≤ w := by exact_mod_cast (show 2 * k ≤ w by unfold w xyzNormScale; omega)
      linarith
    obtain ⟨hl, hu⟩ := hfloor (1 / (w : ℚ) * H.exchange e axis)
    dsimp only [Q, RationalXYZChain.roundDown, RationalXYZChain.scale]
    rw [abs_le] at hdiv ⊢
    constructor <;> linarith
  have hF_bound : ∀ i axis, |(Q.field i axis : ℝ)| ≤ 1 := fun i axis => by
    have hmem : h[i] ∈ h := List.getElem_mem i.isLt
    have hab : |(H.field i axis : ℝ)| ≤ (k : ℝ) := by
      have := hHb _ hmem
      cases axis <;> simp only [H, listToRationalXYZ] <;> exact_mod_cast (by tauto)
    have hdiv : |((1 / (w : ℚ) * H.field i axis : ℚ) : ℝ)| ≤ 1 / 2 := by
      simp only [Rat.cast_mul, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, abs_mul, abs_div,
        abs_one, abs_of_pos hw_pos]
      rw [one_div_mul_eq_div, div_le_div_iff₀ hw_pos (by norm_num)]
      have hkw : 2 * (k : ℝ) ≤ w := by exact_mod_cast (show 2 * k ≤ w by unfold w xyzNormScale; omega)
      linarith
    obtain ⟨hl, hu⟩ := hfloor (1 / (w : ℚ) * H.field i axis)
    dsimp only [Q, RationalXYZChain.roundDown, RationalXYZChain.scale]
    rw [abs_le] at hdiv ⊢
    constructor <;> linarith
  have hba_real : 2 / (w : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
    have hkw : 2 * (k : ℝ) ≤ w := by exact_mod_cast (show 2 * k ≤ w by unfold w xyzNormScale; omega)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have h1 : 2 / (w : ℝ) ≤ (k : ℝ)⁻¹ := by
      rw [inv_eq_one_div, div_le_div_iff₀ hw_pos hk_pos]; linarith
    linarith
  have hBA_gap : 1 / (xyzNormGap l : ℚ) ≤ B - A := by
    rw [← Rat.cast_le (K := ℝ)]
    simp only [Rat.cast_div, Rat.cast_one, Rat.cast_sub, xyzNormGap, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_pow]
    obtain ⟨hAl, hAu⟩ := hfloor (a / (w : ℚ) + 1 / (8 * (w : ℚ) ^ 2))
    obtain ⟨hBl, hBu⟩ := hfloor (b / (w : ℚ) - 1 / (8 * (w : ℚ) ^ 2))
    have hba_w : 2 / (w : ℝ) ^ 2 ≤ (b : ℝ) / (w : ℝ) - (a : ℝ) / (w : ℝ) := by
      rw [← sub_div, show 2 / (w : ℝ) ^ 2 = (2 / (w : ℝ)) / (w : ℝ) by field_simp]
      exact div_le_div_of_nonneg_right hba_real hw_pos.le
    push_cast at hAu hBl
    have hgoal : 1 / (2 * (w : ℝ) ^ 2) ≤ (B : ℝ) - (A : ℝ) := by
      have hAeq : (A : ℝ) = (roundDyadicRat r (a / (w : ℚ) + 1 / (8 * (w : ℚ) ^ 2)) : ℝ) := rfl
      have hBeq : (B : ℝ) = (roundDyadicRat r (b / (w : ℚ) - 1 / (8 * (w : ℚ) ^ 2)) : ℝ) := rfl
      rw [hAeq, hBeq]
      have h1 : 2 / (w : ℝ) ^ 2 - 1 / (4 * (w : ℝ) ^ 2) - 1 / (64 * (w : ℝ) ^ 2) ≥ 1 / (2 * (w : ℝ) ^ 2) := by
        have := inv_pos.mpr hw2_pos
        rw [show (2 : ℝ) / (w : ℝ) ^ 2 = 2 * ((w : ℝ) ^ 2)⁻¹ by ring,
          show 1 / (4 * (w : ℝ) ^ 2) = (1 / 4) * ((w : ℝ) ^ 2)⁻¹ by ring,
          show 1 / (64 * (w : ℝ) ^ 2) = (1 / 64) * ((w : ℝ) ^ 2)⁻¹ by ring,
          show 1 / (2 * (w : ℝ) ^ 2) = (1 / 2) * ((w : ℝ) ^ 2)⁻¹ by ring]
        linarith
      have h84 : (1 : ℝ) / (8 * (w : ℝ) ^ 2) + 1 / (8 * (w : ℝ) ^ 2) = 1 / (4 * (w : ℝ) ^ 2) := by ring
      linarith
    push_cast
    exact hgoal
  -- Energy perturbation bound from scaling + rounding
  let R := H.scale (1 / (w : ℚ))
  have hR_emin : QMA1D.Emin (xyzHam R) = (1 / (w : ℝ)) * QMA1D.Emin (xyzHam H) := by
    have hH0 : H.scalar = 0 := rfl
    have hS_eq : H.scalarless = H := rfl
    have hR_eq : R = partIRationalNormalize H (w : ℚ) := by
      simp [R, partIRationalNormalize, hS_eq]
    rw [hR_eq]
    have hnorm := partIRationalNormalize_energy H (w : ℚ) (by exact_mod_cast hw_pos)
    simpa only [xyzHam, hH0, Rat.cast_zero, sub_zero, Rat.cast_natCast, one_div_mul_eq_div] using hnorm
  have hQR_diff : |QMA1D.Emin (xyzHam Q) - QMA1D.Emin (xyzHam R)| ≤ 1 / (16 * (w : ℝ) ^ 2) := by
    have hRaw := xyzChainRound_energy r R.interpret
    rw [← RationalXYZChain.interpret_roundDown, ← mul_one_div] at hRaw
    have hCount : xyzCoefficientCount h.length ≤ 6 * (l + 1) := by unfold xyzCoefficientCount; omega
    have hCount' : (xyzCoefficientCount h.length : ℝ) ≤ 6 * ((l : ℝ) + 1) := by exact_mod_cast hCount
    refine hRaw.trans ((mul_le_mul hCount' hr_mesh (by positivity) (by positivity)).trans ?_)
    calc 6 * ((l : ℝ) + 1) * (1 / (128 * ((l : ℝ) + 1) * (w : ℝ) ^ 2))
        = 6 / (128 * (w : ℝ) ^ 2) := by
          field_simp [show (l : ℝ) + 1 ≠ 0 by positivity]
      _ ≤ 1 / (16 * (w : ℝ) ^ 2) := by
          rw [show (1 : ℝ) / (16 * (w : ℝ) ^ 2) = 8 / (128 * (w : ℝ) ^ 2) by ring]
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  refine ⟨hS, hJ_bound, hF_bound, hBA_gap, ?_, ?_⟩
  · intro hYes
    have h1 : QMA1D.Emin (xyzHam R) ≤ (a : ℝ) / (w : ℝ) := by
      rw [hR_emin, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hYes hw_pos.le
    obtain ⟨hAl, _⟩ := hfloor (a / (w : ℚ) + 1 / (8 * (w : ℚ) ^ 2))
    push_cast at hAl
    have hdiff := (abs_le.mp hQR_diff).2
    have harith : (1 : ℝ) / (16 * (w : ℝ) ^ 2) + 1 / (64 * (w : ℝ) ^ 2) ≤ 1 / (8 * (w : ℝ) ^ 2) := by
      have := inv_pos.mpr hw2_pos
      rw [show (1 : ℝ) / (16 * (w : ℝ) ^ 2) = (1 / 16) * ((w : ℝ) ^ 2)⁻¹ by ring,
        show (1 : ℝ) / (64 * (w : ℝ) ^ 2) = (1 / 64) * ((w : ℝ) ^ 2)⁻¹ by ring,
        show (1 : ℝ) / (8 * (w : ℝ) ^ 2) = (1 / 8) * ((w : ℝ) ^ 2)⁻¹ by ring]
      linarith
    dsimp only [A, xyzNormLower]
    linarith
  · intro hNo
    have h1 : (b : ℝ) / (w : ℝ) ≤ QMA1D.Emin (xyzHam R) := by
      rw [hR_emin, one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hNo hw_pos.le
    obtain ⟨_, hBu⟩ := hfloor (b / (w : ℚ) - 1 / (8 * (w : ℚ) ^ 2))
    push_cast at hBu
    have hdiff := (abs_le.mp hQR_diff).1
    have harith : (1 : ℝ) / (16 * (w : ℝ) ^ 2) ≤ 1 / (8 * (w : ℝ) ^ 2) := by
      have := inv_pos.mpr hw2_pos
      rw [show (1 : ℝ) / (16 * (w : ℝ) ^ 2) = (1 / 16) * ((w : ℝ) ^ 2)⁻¹ by ring,
        show (1 : ℝ) / (8 * (w : ℝ) ^ 2) = (1 / 8) * ((w : ℝ) ^ 2)⁻¹ by ring]
      linarith
    dsimp only [B, xyzNormUpper]
    linarith

private theorem exists_bits_extension {α : Type} {enc : α ↪ List Bool}
    {f : α → List Bool} (hf : ComputableInPolyTime f enc encBits) :
    ∃ g : List Bool → List Bool, ComputableInPolyTime g encBits encBits ∧ ∀ a, g (enc a) = f a := by
  obtain ⟨t, _, ht, -, k, State, hfin, tm, htm⟩ := hf
  obtain ⟨c, d, ht⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  let p : Polynomial ℕ := Polynomial.C c * (Polynomial.X + 1) ^ d
  have hp (w : List Bool) : t w.length ≤ p.eval w.length := by
    simpa [p] using ht w.length
  refine ⟨fun w => (trackedRun tm (w, p.eval w.length)).1.output, ?_, fun a => ?_⟩
  · have hsteps : ComputableInPolyTime (fun w : List Bool => p.eval w.length) encBits encUnary :=
      (ComputableInPolyTime.unary_eval p).comp (ComputableInPolyTime.encoding_length encBits)
    have hrun := (computableInPolyTime_trackedRun tm).comp (ComputableInPolyTime.id'.prod hsteps)
    exact ComputableInPolyTime.finiteCfg_output.comp (.fst' hrun)
  · dsimp only
    rw [(trackedAgrees_trackedRun tm (enc a) (p.eval (enc a).length)).output,
      ((htm a).runFrom_of_le (hp (enc a))).2]
    rfl

/-- Generic `PromiseQMA (2/3) (1/3)` membership for any promise problem whose rational
    records are computable in polynomial time from an arbitrary encoding `enc : α ↪ List Bool`. -/
private theorem promiseQMA_of_openXYZ_records_enc {α : Type} {enc : α ↪ List Bool}
    {P : Cslib.Complexity.PromiseProblem α}
    (vals : α → List ℚ) (gap : ℕ → ℕ)
    (hvals : ComputableInPolyTime vals enc (encList encRat))
    (hgap : ComputableInPolyTime gap encUnary encUnary)
    (hyes : ∀ x ∈ P.yes, ∀ k, gap (enc x).length ≤ k →
      ((vals x).map toBinaryRecord, k) ∈ cslibOpenXYZ.yes)
    (hno : ∀ x ∈ P.no, ∀ k, gap (enc x).length ≤ k →
      ((vals x).map toBinaryRecord, k) ∈ cslibOpenXYZ.no) :
    P ∈ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc := by
  let body (x : α) : List Bool := (vals x).flatMap xyzRecordBits
  have hbody : ComputableInPolyTime body enc encBits :=
    (ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.flatMapWithInput hvals
        (ComputableInPolyTime.bitsToList.comp
          (xyzRecordBits_polytime.comp (ComputableInPolyTime.snd enc encRat))))).of_enc_eq
      fun _ => rfl
  obtain ⟨S, hS⟩ := hbody.polyBounded_length.exists_polynomial
  let L (l : ℕ) : ℕ := 4 * (S.eval l + gap l)
  let padCount (x : α) : ℕ := S.eval (enc x).length + gap (enc x).length - (body x).length / 4
  let padded (x : α) : List Bool :=
    body x ++ (List.replicate (padCount x) (xyzCellBits (.inr ()))).flatten
  have hL : ComputableInPolyTime L encUnary encUnary :=
    (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 4)
      (ComputableInPolyTime.unary_add' (polyEval_polytime S) hgap)).of_enc_eq fun _ => rfl
  have hpadded : ComputableInPolyTime padded enc encBits := by
    have hl := ComputableInPolyTime.encoding_length enc
    have hcnt : ComputableInPolyTime padCount enc encUnary :=
      (ComputableInPolyTime.unary_sub'
        (ComputableInPolyTime.unary_add' ((polyEval_polytime S).comp hl) (hgap.comp hl))
        ((ComputableInPolyTime.unary_div_const 4).comp (ComputableInPolyTime.length_bits.comp hbody))).of_enc_eq
        fun _ => rfl
    have hrep := ComputableInPolyTime.replicate hcnt
      (ComputableInPolyTime.const (encOut := encList encBool) (xyzCellBits (.inr ())))
    exact (ComputableInPolyTime.bitsAppend hbody
      (ComputableInPolyTime.listToBits.comp ((ComputableInPolyTime.flatten encBool).comp hrep))).of_enc_eq
      fun _ => rfl
  obtain ⟨paddedBits, hpaddedBits, hpaddedBits_eq⟩ := exists_bits_extension hpadded
  have hF : ComputableInPolyTime (fun z : ℕ × List Bool => paddedBits z.2)
      (encPair encUnary encBits) encBits :=
    (hpaddedBits.comp (ComputableInPolyTime.snd encUnary encBits)).of_enc_eq fun _ => rfl
  obtain ⟨C, hC, hEval⟩ := CircuitValue.exists_uniformCircuitFamily
    (ComputableInPolyTime.id' (encIn := encUnary)) hL hF
  let V := openXYZUniformVerifier
  let W := preprocessedVerifier V L hL C hC
  refine ⟨W, fun x => ?_⟩
  let w := enc x
  let k := padCount x
  let z : OpenXYZInput := ((vals x).map toBinaryRecord, k)
  let y := padded x
  have hdvd : 4 ∣ (body x).length := flatMap_xyzRecordBits_length_dvd4 (vals x)
  have hleS : (body x).length ≤ S.eval (enc x).length := hS x
  have hk_ge : gap w.length ≤ k := by dsimp only [w, k, padCount]; omega
  have hy_len : y.length = L w.length := by
    dsimp only [y, padded, L, k, padCount, w]
    rw [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    have h4 : (xyzCellBits (.inr ())).length = 4 := rfl
    rw [h4]
    obtain ⟨m, hm⟩ := hdvd
    omega
  have hz_eq : y = encOpenXYZBits z := (encOpenXYZBits_of_records (vals x) k).symm
  have hc' (i : Fin (L w.length)) :
      (C w.length).eval interpretation (fun j => w.getD j.val false) i = y.getD i.val false := by
    have hw : List.ofFn (fun j : Fin w.length => w.getD j.val false) = w := by
      apply List.ext_getElem (by simp)
      intro j hj _; simp [List.getD_eq_getElem?_getD]
    have hEq := hEval w.length (fun j => w.getD j.val false) i
    rw [hw, hpaddedBits_eq x] at hEq
    exact hEq
  obtain ⟨hTrYes, hTrNo⟩ := preprocessedVerifier_transfer V L hL C hC w y hy_len hc'
  constructor
  · intro hx
    have hv := (openXYZUniformVerifier_isQMAVerifier z).1 (hyes x hx k hk_ge)
    rw [← hz_eq] at hv
    exact hTrYes hv
  · intro hx
    have hsound := (openXYZUniformVerifier_isQMAVerifier z).2 (hno x hx k hk_ge)
    rw [← hz_eq] at hsound
    exact hTrNo hsound

/-- **`PromiseQMA (2/3) (1/3)` membership for Part I (`QMA1D.Statement.xyzChain`)**. -/
theorem xyzChain_mem_PromiseQMA :
    xyzChain ∈ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) encXYZChain := by
  have hgap : ComputableInPolyTime xyzNormGap encUnary encUnary := by
    have hs : ComputableInPolyTime xyzNormScale encUnary encUnary :=
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
        (ComputableInPolyTime.unary_add' (ComputableInPolyTime.id' (encIn := encUnary))
          (ComputableInPolyTime.const 1))
    have hsq : ComputableInPolyTime (fun l => (xyzNormScale l) ^ 2) encUnary encUnary :=
      (ComputableInPolyTime.unary_mul' hs hs).of_enc_eq fun _ => congrArg encUnary (by ring)
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hsq
  refine promiseQMA_of_openXYZ_records_enc xyzNormValues xyzNormGap xyzNormValues_polytime hgap ?_ ?_
  all_goals
    rintro ⟨J, h, a, b, k⟩ hx kPad hk_ge
    set l := (encXYZChain (J, h, a, b, k)).length
    have hk_pos : 0 < kPad :=
      (by unfold xyzNormGap xyzNormScale; positivity : 0 < xyzNormGap l).trans_le hk_ge
    have mkValid (hn : 0 < h.length) (hJlen : J.length + 1 = h.length) (hk0 : 0 < k)
        (hgap0 : (a : ℝ) + (k : ℝ)⁻¹ ≤ b)
        (hJb : ∀ c ∈ J, |c.1| ≤ (k : ℚ) ∧ |c.2.1| ≤ (k : ℚ) ∧ |c.2.2| ≤ (k : ℚ))
        (hHb : ∀ f ∈ h, |f.1| ≤ (k : ℚ) ∧ |f.2.1| ≤ (k : ℚ) ∧ |f.2.2| ≤ (k : ℚ)) :
        let Q : RationalXYZChain h.length :=
          ((listToRationalXYZ J h).scale (1 / (xyzNormScale l : ℚ))).roundDown (xyzNormPrec l)
        OpenXYZValid ((xyzNormValues (J, h, a, b, k)).map toBinaryRecord, kPad)
          Q (xyzNormLower l a) (xyzNormUpper l b) := by
      intro Q
      obtain ⟨hS0, hJ0, hF0, hG0, _, _⟩ := xyzNorm_promises J h a b k hn hJlen hk0 hgap0 hJb hHb
      have hvals_eq : ((xyzNormValues (J, h, a, b, k)).map toBinaryRecord).map BinaryRational.value =
          xyzValues Q (xyzNormLower l a) (xyzNormUpper l b) := by
        rw [List.map_map]
        have hcongr : (xyzNormValues (J, h, a, b, k)).map (BinaryRational.value ∘ toBinaryRecord) =
            xyzNormValues (J, h, a, b, k) := by
          simpa only [Function.comp_def] using
            (List.map_congr_left fun q _ => toBinaryRecord_value q).trans (List.map_id _)
        rw [hcongr]
        exact xyzNormValues_eq_xyzValues J h a b k hJlen
      have hdyadic : ∀ q ∈ xyzValues Q (xyzNormLower l a) (xyzNormUpper l b),
          ∃ (m : ℤ) (p : ℕ), q = (m : ℚ) / 2 ^ p := by
        intro q hq
        rw [← xyzNormValues_eq_xyzValues J h a b k hJlen] at hq
        simp only [xyzNormValues, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
          or_false] at hq
        rcases hq with rfl | ⟨_, _, rfl⟩ | rfl | rfl
        · exact ⟨0, 0, by norm_num⟩
        all_goals exact ⟨_, xyzNormPrec l, rfl⟩
      refine ⟨hn, hvals_eq, hdyadic, hS0, hJ0, hF0, hk_pos,
        (one_div_le_one_div_of_le (by unfold xyzNormGap xyzNormScale; positivity) (by exact_mod_cast hk_ge)).trans hG0⟩
    first
    | (rcases hx with ⟨hn, hJlen, hk0, hgap0, hJb, hHb, ψ, hψ, hle⟩
       have hEmin : QMA1D.Emin (xyzHam (listToRationalXYZ J h)) ≤ (a : ℝ) :=
         (Emin_le_iff_exists_qubit J h a).mpr ⟨ψ, hψ, hle⟩
       obtain ⟨_, _, _, _, hYes, _⟩ := xyzNorm_promises J h a b k hn hJlen hk0 hgap0 hJb hHb
       exact ⟨_, _, _, _, mkValid hn hJlen hk0 hgap0 hJb hHb, hYes hEmin⟩)
    | (rcases hx with ⟨hn, hJlen, hk0, hgap0, hJb, hHb, hge⟩
       have hEmin : (b : ℝ) ≤ QMA1D.Emin (xyzHam (listToRationalXYZ J h)) :=
         (le_Emin_iff_forall_qubit J h b).mpr hge
       obtain ⟨_, _, _, _, _, hNo⟩ := xyzNorm_promises J h a b k hn hJlen hk0 hgap0 hJb hHb
       exact ⟨_, _, _, _, mkValid hn hJlen hk0 hgap0 hJb hHb, hNo hEmin⟩)

/-- Polynomial-time reduction from `fixedExchangeChain` (Part II) to `xyzChain` (Part I). -/
def fixedExchangeToXYZ (inst : List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ) :
    List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ :=
  ((List.range (inst.1.length - 1)).map fixedExchangeBond, inst.1, inst.2.1, inst.2.2.1, max 2 inst.2.2.2)

private lemma fixedExchangeBond_polytime :
    ComputableInPolyTime fixedExchangeBond encUnary encRatTriple := by
  have hmod : ComputableInPolyTime (fun j : ℕ => j % 13) encUnary encUnary :=
    ComputableInPolyTime.unary_mod' (ComputableInPolyTime.id' (encIn := encUnary))
      (ComputableInPolyTime.const 13)
  have hcase (r : ℕ) : ComputableInPolyTime (fun j : ℕ => decide (j % 13 = r)) encUnary encBool :=
    ComputableInPolyTime.decide_eq' hmod (ComputableInPolyTime.const r)
  have c (x y z : ℚ) : ComputableInPolyTime (fun _ : ℕ => (x, y, z)) encUnary encRatTriple :=
    ComputableInPolyTime.const (x, y, z)
  have hite : ComputableInPolyTime (fun j : ℕ =>
      if decide (j % 13 = 0) then (-1, -1, -1)
      else if decide (j % 13 = 1) then (-1, -1, -1)
      else if decide (j % 13 = 2) then (0, 0, -1)
      else if decide (j % 13 = 3) then (-1, -1, -1)
      else if decide (j % 13 = 4) then (-1, 0, -1)
      else if decide (j % 13 = 5) then (-1, -1, -1)
      else if decide (j % 13 = 6) then (-1, -1, 0)
      else if decide (j % 13 = 7) then (-1, -1, -1)
      else if decide (j % 13 = 8) then (0, -1, -1)
      else if decide (j % 13 = 9) then (-1, -1, -1)
      else if decide (j % 13 = 10) then (-1, 0, -1)
      else if decide (j % 13 = 11) then (-1, -1, -1)
      else (-1, 0, 0)) encUnary encRatTriple :=
    ComputableInPolyTime.ite' (hcase 0) (c (-1) (-1) (-1))
    (ComputableInPolyTime.ite' (hcase 1) (c (-1) (-1) (-1))
    (ComputableInPolyTime.ite' (hcase 2) (c 0 0 (-1))
    (ComputableInPolyTime.ite' (hcase 3) (c (-1) (-1) (-1))
    (ComputableInPolyTime.ite' (hcase 4) (c (-1) 0 (-1))
    (ComputableInPolyTime.ite' (hcase 5) (c (-1) (-1) (-1))
    (ComputableInPolyTime.ite' (hcase 6) (c (-1) (-1) 0)
    (ComputableInPolyTime.ite' (hcase 7) (c (-1) (-1) (-1))
    (ComputableInPolyTime.ite' (hcase 8) (c 0 (-1) (-1))
    (ComputableInPolyTime.ite' (hcase 9) (c (-1) (-1) (-1))
    (ComputableInPolyTime.ite' (hcase 10) (c (-1) 0 (-1))
    (ComputableInPolyTime.ite' (hcase 11) (c (-1) (-1) (-1))
      (c (-1) 0 0))))))))))))
  refine hite.of_enc_eq fun j => congrArg encRatTriple ?_
  unfold fixedExchangeBond
  have hlt : j % 13 < 13 := Nat.mod_lt j (by decide)
  interval_cases (j % 13) <;> rfl

lemma fixedExchangeToXYZ_polytime :
    ComputableInPolyTime fixedExchangeToXYZ encFixedExchange encXYZChain := by
  let E := encFixedExchange
  have hH : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ => x.1) E (encList encRatTriple) :=
    ComputableInPolyTime.fst _ _
  have ha : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ => x.2.1) E encRat :=
    (ComputableInPolyTime.snd _ _).fst'
  have hb : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ => x.2.2.1) E encRat :=
    (ComputableInPolyTime.snd _ _).snd'.fst'
  have hk : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ => x.2.2.2) E encUnary :=
    (ComputableInPolyTime.snd _ _).snd'.snd'
  have hlen : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ => x.1.length - 1) E encUnary :=
    ComputableInPolyTime.unary_sub' ((ComputableInPolyTime.length_list encRatTriple).comp hH)
      (ComputableInPolyTime.const 1)
  have hJ : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ => (List.range (x.1.length - 1)).map fixedExchangeBond)
      E (encList encRatTriple) :=
    (ComputableInPolyTime.map fixedExchangeBond_polytime).comp
      (ComputableInPolyTime.range.comp hlen)
  have hmax : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ => max 2 x.2.2.2) E encUnary :=
    ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 2) hk) hk
      (ComputableInPolyTime.const 2) |>.of_enc_eq fun x => congrArg encUnary (by
        by_cases h : 2 ≤ x.2.2.2 <;> simp [h, max_eq_right, max_eq_left]; omega)
  exact hJ.prod (hH.prod (ha.prod (hb.prod hmax)))

/-- **`PromiseQMA (2/3) (1/3)` membership for Part II (`QMA1D.Statement.fixedExchangeChain`)**. -/
theorem fixedExchangeChain_mem_PromiseQMA :
    fixedExchangeChain ∈ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) encFixedExchange := by
  -- Compose `xyzChain_mem_PromiseQMA`'s verifier with `fixedExchangeToXYZ`
  -- Equivalently, run the same openXYZ normalization on `fixedExchangeToXYZ x`!
  have hgap : ComputableInPolyTime xyzNormGap encUnary encUnary := by
    have hs : ComputableInPolyTime xyzNormScale encUnary encUnary := by unfold xyzNormScale; fun_prop
    have hsq : ComputableInPolyTime (fun l => (xyzNormScale l) ^ 2) encUnary encUnary := by
      simpa only [pow_two] using ComputableInPolyTime.unary_mul' hs hs
    unfold xyzNormGap; fun_prop
  have hvals : ComputableInPolyTime (fun x => xyzNormValues (fixedExchangeToXYZ x))
      encFixedExchange (encList encRat) :=
    xyzNormValues_polytime.comp fixedExchangeToXYZ_polytime
  have hlenX : ComputableInPolyTime (fun x => (encXYZChain (fixedExchangeToXYZ x)).length)
      encFixedExchange encUnary :=
    (ComputableInPolyTime.encoding_length encXYZChain).comp fixedExchangeToXYZ_polytime
  obtain ⟨Slen, hSlen⟩ := hlenX.polyBounded_length.exists_polynomial
  -- Note: `fixedExchangeToXYZ x` has length bounded by `Slen (encFixedExchange x).length`
  let body (x : List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ) : List Bool :=
    (xyzNormValues (fixedExchangeToXYZ x)).flatMap xyzRecordBits
  have hbody : ComputableInPolyTime body encFixedExchange encBits :=
    ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.flatMapWithInput hvals
        (ComputableInPolyTime.bitsToList.comp (xyzRecordBits_polytime.comp (ComputableInPolyTime.snd _ _))))
  obtain ⟨Sbody, hSbody⟩ := hbody.polyBounded_length.exists_polynomial
  let maxGap (l : ℕ) : ℕ := xyzNormGap (Slen.eval l)
  let L (l : ℕ) : ℕ := 4 * (Sbody.eval l + maxGap l)
  let padCount (x : List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ) : ℕ :=
    Sbody.eval (encFixedExchange x).length + maxGap (encFixedExchange x).length - (body x).length / 4
  let padded (x : List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ) : List Bool :=
    body x ++ (List.replicate (padCount x) (xyzCellBits (.inr ()))).flatten
  have hmaxGap : ComputableInPolyTime maxGap encUnary encUnary := hgap.comp (polyEval_polytime Slen)
  have hL : ComputableInPolyTime L encUnary encUnary := by
    have hSp := polyEval_polytime Sbody
    unfold L; fun_prop
  have hpadded : ComputableInPolyTime padded encFixedExchange encBits := by
    have hl := ComputableInPolyTime.encoding_length encFixedExchange
    have hcnt := ComputableInPolyTime.unary_sub'
      (ComputableInPolyTime.unary_add' ((polyEval_polytime Sbody).comp hl) (hmaxGap.comp hl))
      ((ComputableInPolyTime.unary_div_const 4).comp (ComputableInPolyTime.length_bits.comp hbody))
    have hrep := ComputableInPolyTime.replicate hcnt
      (ComputableInPolyTime.const (encOut := encList encBool) (xyzCellBits (.inr ())))
    exact ComputableInPolyTime.bitsAppend hbody
      (ComputableInPolyTime.listToBits.comp ((ComputableInPolyTime.flatten encBool).comp hrep))
  obtain ⟨paddedBits, hpaddedBits, hpaddedBits_eq⟩ := exists_bits_extension hpadded
  have hF : ComputableInPolyTime (fun z : ℕ × List Bool => paddedBits z.2)
      (encPair encUnary encBits) encBits := hpaddedBits.comp (ComputableInPolyTime.snd _ _)
  obtain ⟨C, hC, hEval⟩ := CircuitValue.exists_uniformCircuitFamily
    (ComputableInPolyTime.id' (encIn := encUnary)) hL hF
  let V := openXYZUniformVerifier
  let W := preprocessedVerifier V L hL C hC
  refine ⟨W, fun inst => ?_⟩
  rcases inst with ⟨h, a, b, k⟩
  set w := encFixedExchange (h, a, b, k)
  set x := fixedExchangeToXYZ (h, a, b, k)
  set lx := (encXYZChain x).length
  let kPad := padCount (h, a, b, k)
  let z : OpenXYZInput := ((xyzNormValues x).map toBinaryRecord, kPad)
  let y := padded (h, a, b, k)
  have hdvd : 4 ∣ (body (h, a, b, k)).length := flatMap_xyzRecordBits_length_dvd4 _
  have hleSbody : (body (h, a, b, k)).length ≤ Sbody.eval w.length := hSbody (h, a, b, k)
  have hlx_le : lx ≤ Slen.eval w.length := by
    have := hSlen (h, a, b, k)
    simpa only [encUnary_apply, List.length_replicate] using this
  have hgap_mono : xyzNormGap lx ≤ maxGap w.length := by
    unfold maxGap xyzNormGap xyzNormScale
    gcongr
  have hk_ge : xyzNormGap lx ≤ kPad := by
    have : maxGap w.length ≤ kPad := by dsimp [kPad, padCount, w] at hleSbody ⊢; omega
    exact hgap_mono.trans this
  have hk_pos : 0 < kPad := (by unfold xyzNormGap xyzNormScale; positivity : 0 < xyzNormGap lx).trans_le hk_ge
  have hy_len : y.length = L w.length := by
    dsimp [y, padded, L, kPad, padCount, w] at hleSbody ⊢
    rw [List.length_append, List.length_flatten, List.map_replicate, List.sum_replicate, smul_eq_mul]
    have h4 : (xyzCellBits (.inr ())).length = 4 := rfl
    rw [h4]
    obtain ⟨m, hm⟩ := hdvd
    omega
  have hz_eq : y = encOpenXYZBits z := (encOpenXYZBits_of_records _ kPad).symm
  have hc' (i : Fin (L w.length)) :
      (C w.length).eval interpretation (fun j => w.getD j.val false) i = y.getD i.val false := by
    have hw : List.ofFn (fun j : Fin w.length => w.getD j.val false) = w := by
      apply List.ext_getElem (by simp)
      intro j hj _; simp [List.getD_eq_getElem?_getD]
    have hEq := hEval w.length (fun j => w.getD j.val false) i
    rw [hw, hpaddedBits_eq (h, a, b, k)] at hEq
    exact hEq
  obtain ⟨hTrYes, hTrNo⟩ := preprocessedVerifier_transfer V L hL C hC w y hy_len hc'
  have hJlen (hn : 0 < h.length) : x.1.length + 1 = h.length := by
    simp [x, fixedExchangeToXYZ]; omega
  have hJb : ∀ c ∈ x.1, |c.1| ≤ ((max 2 k : ℕ) : ℚ) ∧ |c.2.1| ≤ ((max 2 k : ℕ) : ℚ) ∧
      |c.2.2| ≤ ((max 2 k : ℕ) : ℚ) := by
    intro c hc
    simp only [x, fixedExchangeToXYZ, List.mem_map, List.mem_range] at hc
    obtain ⟨j, _, rfl⟩ := hc
    have h2 : (1 : ℚ) ≤ ((max 2 k : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ max 2 k by omega)
    unfold fixedExchangeBond
    have hlt : j % 13 < 13 := Nat.mod_lt j (by decide)
    interval_cases (j % 13) <;> simp <;> linarith
  have hHb (hf : ∀ f ∈ h, f.1 ^ 2 + f.2.1 ^ 2 + f.2.2 ^ 2 < 4) :
      ∀ f ∈ h, |f.1| ≤ ((max 2 k : ℕ) : ℚ) ∧ |f.2.1| ≤ ((max 2 k : ℕ) : ℚ) ∧
        |f.2.2| ≤ ((max 2 k : ℕ) : ℚ) := by
    intro f hfm
    have h4 := hf f hfm
    have h2 : (2 : ℚ) ≤ ((max 2 k : ℕ) : ℚ) := by exact_mod_cast (le_max_left 2 k)
    have hsq (t : ℚ) (ht : t ^ 2 < 4) : |t| ≤ 2 := by
      rw [abs_le]; constructor <;> nlinarith
    exact ⟨(hsq f.1 (by nlinarith [sq_nonneg f.2.1, sq_nonneg f.2.2])).trans h2,
      (hsq f.2.1 (by nlinarith [sq_nonneg f.1, sq_nonneg f.2.2])).trans h2,
      (hsq f.2.2 (by nlinarith [sq_nonneg f.1, sq_nonneg f.2.1])).trans h2⟩
  have hgap' (hk0 : 0 < k) (hg0 : (a : ℝ) + (k : ℝ)⁻¹ ≤ b) :
      (a : ℝ) + ((max 2 k : ℕ) : ℝ)⁻¹ ≤ b := by
    have hinv : ((max 2 k : ℕ) : ℝ)⁻¹ ≤ (k : ℝ)⁻¹ :=
      inv_anti₀ (Nat.cast_pos.mpr hk0) (by exact_mod_cast le_max_right 2 k)
    linarith
  have mkValid (hn : 0 < h.length) (hf : ∀ f ∈ h, f.1 ^ 2 + f.2.1 ^ 2 + f.2.2 ^ 2 < 4)
      (hk0 : 0 < k) (hg0 : (a : ℝ) + (k : ℝ)⁻¹ ≤ b) :
      let Q : RationalXYZChain h.length :=
        ((listToRationalXYZ x.1 h).scale (1 / (xyzNormScale lx : ℚ))).roundDown (xyzNormPrec lx)
      OpenXYZValid z Q (xyzNormLower lx a) (xyzNormUpper lx b) := by
    intro Q
    have hx_tuple : x = (x.1, h, a, b, max 2 k) := rfl
    obtain ⟨hS0, hJ0, hF0, hG0, _, _⟩ :=
      xyzNorm_promises x.1 h a b (max 2 k) hn (hJlen hn) (by omega) (hgap' hk0 hg0) hJb (hHb hf)
    have hvalEq := xyzNormValues_eq_xyzValues x.1 h a b (max 2 k) (hJlen hn)
    rw [← hx_tuple] at hvalEq
    have hvals_eq : z.1.map BinaryRational.value = xyzValues Q (xyzNormLower lx a) (xyzNormUpper lx b) := by
      dsimp only [z]
      rw [List.map_map]
      have hcongr : (xyzNormValues x).map (BinaryRational.value ∘ toBinaryRecord) = xyzNormValues x := by
        simpa only [Function.comp_def] using
          (List.map_congr_left fun q _ => toBinaryRecord_value q).trans (List.map_id _)
      rw [hcongr]
      exact hvalEq
    have hdyadic : ∀ q ∈ xyzValues Q (xyzNormLower lx a) (xyzNormUpper lx b),
        ∃ (m : ℤ) (p : ℕ), q = (m : ℚ) / 2 ^ p := by
      intro q hq
      rw [← hvalEq] at hq
      simp only [xyzNormValues, List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil,
        or_false] at hq
      rcases hq with rfl | ⟨_, _, rfl⟩ | rfl | rfl
      · exact ⟨0, 0, by norm_num⟩
      all_goals exact ⟨_, xyzNormPrec lx, rfl⟩
    refine ⟨hn, hvals_eq, hdyadic, hS0, hJ0, hF0, hk_pos,
      (one_div_le_one_div_of_le (by unfold xyzNormGap xyzNormScale; positivity) (by exact_mod_cast hk_ge)).trans hG0⟩
  constructor
  · rintro ⟨hn, hf, hk0, hg0, ψ, hψ, hle⟩
    have hEmin : QMA1D.Emin (xyzHam (listToRationalXYZ x.1 h)) ≤ (a : ℝ) :=
      (Emin_le_iff_exists_qubit x.1 h a).mpr ⟨ψ, hψ, hle⟩
    obtain ⟨_, _, _, _, hYes, _⟩ :=
      xyzNorm_promises x.1 h a b (max 2 k) hn (hJlen hn) (by omega) (hgap' hk0 hg0) hJb (hHb hf)
    have hv := (openXYZUniformVerifier_isQMAVerifier z).1
      ⟨_, _, _, _, mkValid hn hf hk0 hg0, hYes hEmin⟩
    rw [← hz_eq] at hv
    exact hTrYes hv
  · rintro ⟨hn, hf, hk0, hg0, hge⟩
    have hEmin : (b : ℝ) ≤ QMA1D.Emin (xyzHam (listToRationalXYZ x.1 h)) :=
      (le_Emin_iff_forall_qubit x.1 h b).mpr hge
    obtain ⟨_, _, _, _, _, hNo⟩ :=
      xyzNorm_promises x.1 h a b (max 2 k) hn (hJlen hn) (by omega) (hgap' hk0 hg0) hJb (hHb hf)
    have hsound := (openXYZUniformVerifier_isQMAVerifier z).2
      ⟨_, _, _, _, mkValid hn hf hk0 hg0, hNo hEmin⟩
    rw [← hz_eq] at hsound
    exact hTrNo hsound

/-! ## Section 4: Part I `PromiseQMA (2/3) (1/3)`-Hardness and Completeness -/

/-- Group a slice of `3 * m` rationals starting at `offset` into `m` triples. -/
def sliceTriples (rs : List ℚ) (offset m : ℕ) : List (ℚ × ℚ × ℚ) :=
  (List.range m).map fun i =>
    (rs.getD (offset + 3 * i) 0, rs.getD (offset + 3 * i + 1) 0, rs.getD (offset + 3 * i + 2) 0)

/-- Polynomial-time map from `cslibOpenXYZ` (`encOpenXYZBits`) to `xyzChain` (`encXYZChain`). -/
def openXYZBitsToXYZChain (bs : List Bool) :
    List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ :=
  let rs := xyzRuntimeValues bs
  let n := rs.length / 6
  let J := sliceTriples rs 1 (n - 1)
  let h := sliceTriples rs (1 + 3 * (n - 1)) n
  let a := rs.getD (rs.length - 2) 0
  let b := rs.getD (rs.length - 1) 0
  (J, h, a, b, max 1 bs.length)

private lemma sliceTriples_polytime {α : Type} {enc : α ↪ List Bool}
    {rs : α → List ℚ} {off m : α → ℕ}
    (hrs : ComputableInPolyTime rs enc (encList encRat))
    (hoff : ComputableInPolyTime off enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => sliceTriples (rs x) (off x) (m x)) enc (encList encRatTriple) := by
  let E := encPair (encPair (encList encRat) encUnary) encUnary
  have hL : ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℕ => p.1.1) E (encList encRat) :=
    (ComputableInPolyTime.fst _ _).fst'
  have hO : ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℕ => p.1.2) E encUnary :=
    (ComputableInPolyTime.fst _ _).snd'
  have hI : ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℕ => p.2) E encUnary :=
    ComputableInPolyTime.snd _ _
  have hidx0 : ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℕ => p.1.2 + 3 * p.2) E encUnary := by
    fun_prop
  have hidx1 : ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℕ => p.1.2 + 3 * p.2 + 1) E encUnary := by
    fun_prop
  have hidx2 : ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℕ => p.1.2 + 3 * p.2 + 2) E encUnary := by
    fun_prop
  have hg0 := ComputableInPolyTime.listGetDWithInput hL hidx0 0
  have hg1 := ComputableInPolyTime.listGetDWithInput hL hidx1 0
  have hg2 := ComputableInPolyTime.listGetDWithInput hL hidx2 0
  have hstep : ComputableInPolyTime
      (fun p : (List ℚ × ℕ) × ℕ =>
        (p.1.1.getD (p.1.2 + 3 * p.2) 0,
         p.1.1.getD (p.1.2 + 3 * p.2 + 1) 0,
         p.1.1.getD (p.1.2 + 3 * p.2 + 2) 0)) E encRatTriple :=
    hg0.prod (hg1.prod hg2)
  exact ComputableInPolyTime.mapWith hstep (hrs.prod hoff) (ComputableInPolyTime.range.comp hm)

private lemma openXYZBitsToXYZChain_polytime :
    ComputableInPolyTime openXYZBitsToXYZChain encBits encXYZChain := by
  have hrs := xyzRuntimeValues_polytime
  have hlen : ComputableInPolyTime (fun bs : List Bool => (xyzRuntimeValues bs).length) encBits encUnary :=
    (ComputableInPolyTime.length_list encRat).comp hrs
  have hn : ComputableInPolyTime (fun bs : List Bool => (xyzRuntimeValues bs).length / 6) encBits encUnary :=
    (ComputableInPolyTime.unary_div_const 6).comp hlen
  have hnm1 : ComputableInPolyTime (fun bs : List Bool => (xyzRuntimeValues bs).length / 6 - 1) encBits encUnary :=
    ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.const 1)
  have hoff : ComputableInPolyTime (fun bs : List Bool => 1 + 3 * ((xyzRuntimeValues bs).length / 6 - 1))
      encBits encUnary := by fun_prop
  have hJ := sliceTriples_polytime hrs (ComputableInPolyTime.const 1) hnm1
  have hH := sliceTriples_polytime hrs hoff hn
  have ha := ComputableInPolyTime.listGetDWithInput hrs
    (ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 2)) 0
  have hb := ComputableInPolyTime.listGetDWithInput hrs
    (ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 1)) 0
  have hbl := ComputableInPolyTime.length_bits
  have hk : ComputableInPolyTime (fun bs : List Bool => max 1 bs.length) encBits encUnary :=
    (ComputableInPolyTime.ite'
      (ComputableInPolyTime.unary_le' (ComputableInPolyTime.const 1) hbl) hbl
      (ComputableInPolyTime.const 1)).of_enc_eq fun bs => congrArg encUnary (by
        by_cases h : 1 ≤ bs.length <;> simp [h, max_eq_right, max_eq_left]; omega)
  exact hJ.prod (hH.prod (ha.prod (hb.prod hk)))

private lemma listToRationalXYZ_cast_eq {n : ℕ} (J h : List (ℚ × ℚ × ℚ)) (H : RationalXYZChain n)
    (hS : H.scalar = 0) (hHlen : h.length = n)
    (hrec_J : ∀ e : Fin (n - 1), J.getD e.val (0, 0, 0) = (H.exchange e .X, H.exchange e .Y, H.exchange e .Z))
    (hrec_H : ∀ i : Fin n, h.getD i.val (0, 0, 0) = (H.field i .X, H.field i .Y, H.field i .Z)) :
    (listToRationalXYZ J h).cast hHlen = H := by
  subst hHlen
  cases H with | mk s ex fi =>
  dsimp only at hS hrec_J hrec_H
  subst s
  simp only [RationalXYZChain.cast, listToRationalXYZ]
  congr 1
  · funext e ax
    have h1 := hrec_J e
    rw [h1]; cases ax <;> rfl
  · funext i ax
    have h1 := hrec_H i
    have hi : h[i] = h.getD i.val (0, 0, 0) := (List.getD_eq_getElem _ _ i.isLt).symm
    rw [hi, h1]; cases ax <;> rfl

lemma openXYZBitsToXYZChain_decode {n : ℕ} (bs : List Bool) (H : RationalXYZChain n) (a b : ℚ)
    (hn : 0 < n) (hrs : xyzRuntimeValues bs = xyzValues H a b) :
    let out := openXYZBitsToXYZChain bs
    out.1.length = n - 1 ∧ out.2.1.length = n ∧
    (∀ e : Fin (n - 1), out.1.getD e.val (0, 0, 0) = (H.exchange e .X, H.exchange e .Y, H.exchange e .Z)) ∧
    (∀ i : Fin n, out.2.1.getD i.val (0, 0, 0) = (H.field i .X, H.field i .Y, H.field i .Z)) ∧
    out.2.2.1 = a ∧ out.2.2.2.1 = b := by
  intro out
  have hlen : (xyzRuntimeValues bs).length = 6 * n := by rw [hrs, xyzValues_length H hn]
  have hn_eq : (xyzRuntimeValues bs).length / 6 = n := by rw [hlen]; omega
  obtain ⟨hlenEx, hgetEx⟩ := getD_flatten_triples H.exchange
  obtain ⟨hlenF, hgetF⟩ := getD_flatten_triples H.field
  set lEx := (List.ofFn fun e : Fin (n - 1) => [H.exchange e .X, H.exchange e .Y, H.exchange e .Z]).flatten
  set lF := (List.ofFn fun i : Fin n => [H.field i .X, H.field i .Y, H.field i .Z]).flatten
  have hrs' : xyzRuntimeValues bs = H.scalar :: ((lEx ++ lF) ++ [a, b]) := by
    rw [hrs, xyzValues_eq_explicit]
  have hJlen : out.1.length = n - 1 := by simp [out, openXYZBitsToXYZChain, sliceTriples, hn_eq]
  have hHlen : out.2.1.length = n := by simp [out, openXYZBitsToXYZChain, sliceTriples, hn_eq]
  have hrec_J : ∀ e : Fin (n - 1), out.1.getD e.val (0, 0, 0) =
      (H.exchange e .X, H.exchange e .Y, H.exchange e .Z) := by
    intro e
    dsimp only [out, openXYZBitsToXYZChain, sliceTriples]
    rw [List.getD_eq_getElem _ _ (by simp [hn_eq, e.isLt]), List.getElem_map, List.getElem_range]
    rw [hrs']
    obtain ⟨hX, hY, hZ⟩ := hgetEx e
    have hget (d : ℕ) (hd : d < 3) :
        (H.scalar :: ((lEx ++ lF) ++ [a, b])).getD (1 + 3 * e.val + d) 0 = lEx.getD (3 * e.val + d) 0 := by
      rw [show 1 + 3 * e.val + d = (3 * e.val + d) + 1 by omega, List.getD_cons_succ,
        List.append_assoc, List.getD_append _ _ _ _ (by omega)]
    have h0 := (hget 0 (by decide)).trans hX
    have h1 := (hget 1 (by decide)).trans hY
    have h2 := (hget 2 (by decide)).trans hZ
    exact Prod.ext (by simpa only [add_zero] using h0)
      (Prod.ext (by simpa only [add_assoc] using h1) (by simpa only [add_assoc] using h2))
  have hrec_H : ∀ i : Fin n, out.2.1.getD i.val (0, 0, 0) =
      (H.field i .X, H.field i .Y, H.field i .Z) := by
    intro i
    dsimp only [out, openXYZBitsToXYZChain, sliceTriples]
    rw [List.getD_eq_getElem _ _ (by simp [hn_eq, i.isLt]), List.getElem_map, List.getElem_range, hn_eq, hrs']
    obtain ⟨hX, hY, hZ⟩ := hgetF i
    have hget (d : ℕ) (hd : d < 3) :
        (H.scalar :: ((lEx ++ lF) ++ [a, b])).getD (1 + 3 * (n - 1) + 3 * i.val + d) 0 =
        lF.getD (3 * i.val + d) 0 := by
      rw [show 1 + 3 * (n - 1) + 3 * i.val + d = (3 * (n - 1) + (3 * i.val + d)) + 1 by omega,
        List.getD_cons_succ, List.append_assoc,
        List.getD_append_right _ _ _ _ (by omega), hlenEx, Nat.add_sub_cancel_left,
        List.getD_append _ _ _ _ (by omega)]
    have h0 := (hget 0 (by decide)).trans hX
    have h1 := (hget 1 (by decide)).trans hY
    have h2 := (hget 2 (by decide)).trans hZ
    exact Prod.ext (by simpa only [add_zero] using h0)
      (Prod.ext (by simpa only [add_assoc] using h1) (by simpa only [add_assoc] using h2))
  have ha_eq : out.2.2.1 = a := by
    change (xyzRuntimeValues bs).getD ((xyzRuntimeValues bs).length - 2) 0 = a
    rw [hlen, hrs']
    have hlenP : (lEx ++ lF).length = 6 * n - 3 := by rw [List.length_append, hlenEx, hlenF]; omega
    rw [show 6 * n - 2 = (6 * n - 3) + 1 by omega, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by omega), hlenP, Nat.sub_self]
    rfl
  have hb_eq : out.2.2.2.1 = b := by
    change (xyzRuntimeValues bs).getD ((xyzRuntimeValues bs).length - 1) 0 = b
    rw [hlen, hrs']
    have hlenP : (lEx ++ lF).length = 6 * n - 3 := by rw [List.length_append, hlenEx, hlenF]; omega
    rw [show 6 * n - 1 = (6 * n - 2) + 1 by omega, List.getD_cons_succ,
      List.getD_append_right _ _ _ _ (by omega), hlenP, show 6 * n - 2 - (6 * n - 3) = 1 by omega]
    rfl
  exact ⟨hJlen, hHlen, hrec_J, hrec_H, ha_eq, hb_eq⟩

lemma cslibOpenXYZ_reducible_xyzChain :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible encOpenXYZBits encXYZChain
      cslibOpenXYZ xyzChain := by
  refine ⟨fun z => openXYZBitsToXYZChain (encOpenXYZBits z),
    openXYZBitsToXYZChain_polytime.comp (ComputableInPolyTime.of_eq fun _ => rfl), ?_, ?_⟩
  all_goals
    intro z hz
    obtain ⟨n, H, a, b, hV, hSpec⟩ := hz
    obtain ⟨hn, hvals, _, hS, hJb, hFb, hkpos, hgap⟩ := hV
    have hrs : xyzRuntimeValues (encOpenXYZBits z) = xyzValues H a b := by
      rw [xyzRuntimeValues_exact, hvals]
    set out := openXYZBitsToXYZChain (encOpenXYZBits z)
    obtain ⟨hJlen, hHlen, hrec_J, hrec_H, ha_eq, hb_eq⟩ :=
      openXYZBitsToXYZChain_decode (encOpenXYZBits z) H a b hn hrs
    change out.1.length = n - 1 at hJlen
    change out.2.1.length = n at hHlen
    change ∀ e : Fin (n - 1), out.1.getD e.val (0, 0, 0) = (H.exchange e .X, H.exchange e .Y, H.exchange e .Z) at hrec_J
    change ∀ i : Fin n, out.2.1.getD i.val (0, 0, 0) = (H.field i .X, H.field i .Y, H.field i .Z) at hrec_H
    change out.2.2.1 = a at ha_eq
    change out.2.2.2.1 = b at hb_eq
    have hk_eq : out.2.2.2.2 = max 1 (encOpenXYZBits z).length := rfl
    have hH_eq : (listToRationalXYZ out.1 out.2.1).cast hHlen = H :=
      listToRationalXYZ_cast_eq out.1 out.2.1 H hS hHlen hrec_J hrec_H
    have hEmin_eq : QMA1D.Emin (listToRationalXYZ out.1 out.2.1).interpret.toMatrix =
        QMA1D.Emin (xyzHam H) := by
      rw [← hH_eq]
      exact (cast_rationalXYZ_energy hHlen (listToRationalXYZ out.1 out.2.1)).symm
    have hgap_out : (out.2.2.1 : ℝ) + (out.2.2.2.2 : ℝ)⁻¹ ≤ out.2.2.2.1 := by
      rw [ha_eq, hb_eq, hk_eq]
      have hlen_le : z.2 ≤ max 1 (encOpenXYZBits z).length := by
        have h1 : z.2 ≤ (encOpenXYZ z).length := by simp [encOpenXYZ]
        have h2 : (encOpenXYZBits z).length = 4 * (encOpenXYZ z).length := encOpenXYZBits_length z
        omega
      have hinv : ((max 1 (encOpenXYZBits z).length : ℕ) : ℝ)⁻¹ ≤ (z.2 : ℝ)⁻¹ :=
        inv_anti₀ (Nat.cast_pos.mpr hkpos) (by exact_mod_cast hlen_le)
      have hgapR : (z.2 : ℝ)⁻¹ ≤ (b : ℝ) - (a : ℝ) := by
        have := (Rat.cast_le (K := ℝ)).mpr hgap
        simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_inv, Rat.cast_natCast, Rat.cast_sub, one_div] using this
      linarith
    have hJ_mem : ∀ c ∈ out.1, |c.1| ≤ (out.2.2.2.2 : ℚ) ∧ |c.2.1| ≤ (out.2.2.2.2 : ℚ) ∧
        |c.2.2| ≤ (out.2.2.2.2 : ℚ) := by
      intro c hc
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hc
      have hget : out.1[idx] = out.1.getD idx (0, 0, 0) := (List.getD_eq_getElem _ _ hidx).symm
      rw [hget, hrec_J ⟨idx, by omega⟩]
      have h1 : (1 : ℚ) ≤ (out.2.2.2.2 : ℚ) := by exact_mod_cast (le_max_left 1 _)
      exact ⟨(by exact_mod_cast hJb _ .X : |H.exchange _ .X| ≤ 1).trans h1,
        (by exact_mod_cast hJb _ .Y : |H.exchange _ .Y| ≤ 1).trans h1,
        (by exact_mod_cast hJb _ .Z : |H.exchange _ .Z| ≤ 1).trans h1⟩
    have hH_mem : ∀ f ∈ out.2.1, |f.1| ≤ (out.2.2.2.2 : ℚ) ∧ |f.2.1| ≤ (out.2.2.2.2 : ℚ) ∧
        |f.2.2| ≤ (out.2.2.2.2 : ℚ) := by
      intro f hf
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hf
      have hget : out.2.1[idx] = out.2.1.getD idx (0, 0, 0) := (List.getD_eq_getElem _ _ hidx).symm
      rw [hget, hrec_H ⟨idx, by omega⟩]
      have h1 : (1 : ℚ) ≤ (out.2.2.2.2 : ℚ) := by exact_mod_cast (le_max_left 1 _)
      exact ⟨(by exact_mod_cast hFb _ .X : |H.field _ .X| ≤ 1).trans h1,
        (by exact_mod_cast hFb _ .Y : |H.field _ .Y| ≤ 1).trans h1,
        (by exact_mod_cast hFb _ .Z : |H.field _ .Z| ≤ 1).trans h1⟩
    have hbase : 0 < out.2.1.length ∧ out.1.length + 1 = out.2.1.length ∧ 0 < out.2.2.2.2 ∧
        (out.2.2.1 : ℝ) + (out.2.2.2.2 : ℝ)⁻¹ ≤ out.2.2.2.1 ∧
        (∀ c ∈ out.1, |c.1| ≤ (out.2.2.2.2 : ℚ) ∧ |c.2.1| ≤ (out.2.2.2.2 : ℚ) ∧ |c.2.2| ≤ (out.2.2.2.2 : ℚ)) ∧
        (∀ f ∈ out.2.1, |f.1| ≤ (out.2.2.2.2 : ℚ) ∧ |f.2.1| ≤ (out.2.2.2.2 : ℚ) ∧ |f.2.2| ≤ (out.2.2.2.2 : ℚ)) :=
      ⟨by omega, by omega, by simp [hk_eq], hgap_out, hJ_mem, hH_mem⟩
    exact ⟨hbase.1, hbase.2.1, hbase.2.2.1, hbase.2.2.2.1, hbase.2.2.2.2.1, hbase.2.2.2.2.2, by
      first
      | (change ∃ ψ : Qubits out.2.1.length, ‖ψ‖ = 1 ∧ (star ψ.ofLp ⬝ᵥ (xyzChainHam out.1 out.2.1 *ᵥ ψ.ofLp)).re ≤ (out.2.2.1 : ℝ)
         rw [ha_eq]; exact (Emin_le_iff_exists_qubit out.1 out.2.1 a).mp (hEmin_eq.trans_le hSpec))
      | (change ∀ ψ : Qubits out.2.1.length, ‖ψ‖ = 1 → (out.2.2.2.1 : ℝ) ≤ (star ψ.ofLp ⬝ᵥ (xyzChainHam out.1 out.2.1 *ᵥ ψ.ofLp)).re
         rw [hb_eq]; exact (le_Emin_iff_forall_qubit out.1 out.2.1 b).mp (hSpec.trans_eq hEmin_eq.symm))⟩

/-- **`PromiseQMA (2/3) (1/3)`-Hardness for Part I (`QMA1D.Statement.xyzChain`)**. -/
theorem xyzChain_QMAHard
    {α : Type} (enc : α ↪ List Bool) (P : Cslib.Complexity.PromiseProblem α)
    (hP : P ∈ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc) :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible enc encXYZChain P xyzChain :=
  (cslibOpenXYZ_hard enc P hP).trans cslibOpenXYZ_reducible_xyzChain

/-- **`PromiseQMA (2/3) (1/3)`-Completeness for Part I (`QMA1D.Statement.xyzChain`)**. -/
theorem xyzChain_QMAComplete : XYZChainIsQMAComplete :=
  ⟨xyzChain_mem_PromiseQMA, fun enc P hP => xyzChain_QMAHard enc P hP⟩

end QMA1D.Main
