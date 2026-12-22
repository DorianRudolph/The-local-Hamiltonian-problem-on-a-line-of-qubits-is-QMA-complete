import QMA1D.ParentGeometry
import QMA1D.WeightedCode
import QMA1D.AdjacentSwaps
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fin.Tuple.Sort

/-! The physical weighted nearest-neighbor parent from AI-12. -/

namespace QMA1D

open Matrix
open scoped Kronecker

private abbrev BitPair := Fin 2 × Fin 2

/-- The unnormalized vector √b |10⟩ − √a |01⟩ on a bond with weights a, b. -/
noncomputable def weightedSinglet (a b : ℝ) (u : BitPair) : ℝ :=
  if u = (1, 0) then Real.sqrt b else if u = (0, 1) then -Real.sqrt a else 0

/-- One local term of the weighted parent, in the two-qubit computational basis. -/
noncomputable def weightedParentPair (a b : ℝ) : Matrix BitPair BitPair ℂ :=
  Matrix.of fun u v => ((weightedSinglet a b u * weightedSinglet a b v / (a + b) : ℝ) : ℂ)

private noncomputable def weightedBond {q : ℕ} (w : Fin q → ℝ) (e : Fin (q - 1)) :
    Matrix (SpinConfig 2 q) (SpinConfig 2 q) ℂ :=
  embedBond e (weightedParentPair (w (bondLeft e)) (w (bondRight e)))

private noncomputable def weightedConfigParent {q : ℕ} (w : Fin q → ℝ) :
    Matrix (SpinConfig 2 q) (SpinConfig 2 q) ℂ :=
  ∑ e : Fin (q - 1), weightedBond w e

/-- The physical weighted parent as a sum of embedded two-qubit terms. -/
noncomputable def weightedParent {q : ℕ} (w : Fin q → ℝ) :
    Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ :=
  Matrix.reindex (spinBasis 2 q) (spinBasis 2 q) (weightedConfigParent w)

theorem weightedParentPair_xyz {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    weightedParentPair a b =
      (1 / 4 : ℂ) • (1 - pauliZ ⊗ₖ pauliZ) +
        (((b - a) / (4 * (a + b)) : ℝ) : ℂ) • (1 ⊗ₖ pauliZ - pauliZ ⊗ₖ 1) -
        (((Real.sqrt (a * b)) / (2 * (a + b)) : ℝ) : ℂ) •
          (pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY) := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  rw [Real.sqrt_mul ha.le]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [weightedParentPair, weightedSinglet, Matrix.kronecker_apply,
      Matrix.one_apply, pauliX, pauliY, pauliZ, Real.mul_self_sqrt ha.le,
      Real.mul_self_sqrt hb.le, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub] <;>
    field_simp [show ((a : ℂ) + (b : ℂ)) ≠ 0 by exact_mod_cast hab] <;> ring

private theorem bondEndpoints_ne {q : ℕ} (e : Fin (q - 1)) : bondLeft e ≠ bondRight e := by
  intro h
  have := congrArg Fin.val h
  simp only [bondLeft, bondRight] at this
  omega

private def sitePermutation {q : ℕ} (π : Equiv.Perm (Fin q)) :
    Equiv.Perm (SpinConfig 2 q) where
  toFun x := x ∘ π
  invFun x := x ∘ π.symm
  left_inv x := by funext j; simp
  right_inv x := by funext j; simp

private def swapConfig {q : ℕ} (e : Fin (q - 1)) : Equiv.Perm (SpinConfig 2 q) :=
  sitePermutation (Equiv.swap (bondLeft e) (bondRight e))

private theorem swapConfig_eq_iff {q : ℕ} (e : Fin (q - 1)) (x y : SpinConfig 2 q) :
    y = swapConfig e x ↔
      (∀ j, j ≠ bondLeft e → j ≠ bondRight e → x j = y j) ∧
      (y (bondLeft e) = x (bondRight e) ∧ y (bondRight e) = x (bondLeft e)) := by
  let l := bondLeft e
  let r := bondRight e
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

private noncomputable def spinFactor (a : ℝ) (b : Fin 2) : ℝ :=
  if b = 1 then Real.sqrt a else 1

private noncomputable def fullFactor {q : ℕ} (w : Fin q → ℝ) (x : SpinConfig 2 q) : ℝ :=
  ∏ j, spinFactor (w j) (x j)

private noncomputable def outsideFactor {q : ℕ} (w : Fin q → ℝ) (e : Fin (q - 1))
    (x : SpinConfig 2 q) : ℝ :=
  ∏ j ∈ (Finset.univ.erase (bondLeft e)).erase (bondRight e), spinFactor (w j) (x j)

private theorem fullFactor_split {q : ℕ} (w : Fin q → ℝ) (e : Fin (q - 1))
    (x : SpinConfig 2 q) :
    fullFactor w x = spinFactor (w (bondLeft e)) (x (bondLeft e)) *
      (spinFactor (w (bondRight e)) (x (bondRight e)) * outsideFactor w e x) := by
  let l := bondLeft e
  let r := bondRight e
  let f j := spinFactor (w j) (x j)
  unfold fullFactor outsideFactor
  change ∏ j, f j = f l * (f r * ∏ j ∈ (Finset.univ.erase l).erase r, f j)
  rw [Finset.mul_prod_erase (Finset.univ.erase l) f
    (Finset.mem_erase.mpr ⟨(bondEndpoints_ne e).symm, Finset.mem_univ _⟩),
    Finset.mul_prod_erase Finset.univ f (Finset.mem_univ l)]

private theorem outsideFactor_congr {q : ℕ} (w : Fin q → ℝ) (e : Fin (q - 1))
    {x y : SpinConfig 2 q} (h : ∀ j, j ≠ bondLeft e → j ≠ bondRight e → x j = y j) :
    outsideFactor w e x = outsideFactor w e y := by
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Finset.mem_erase.mp hj).1]

private theorem outsideFactor_swap {q : ℕ} (w : Fin q → ℝ) (e : Fin (q - 1))
    (x : SpinConfig 2 q) : outsideFactor w e (swapConfig e x) = outsideFactor w e x :=
  (outsideFactor_congr w e ((swapConfig_eq_iff e x (swapConfig e x)).mp rfl).1).symm

private theorem filteredPair_entry {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (u v : BitPair) :
    spinFactor a u.1 * spinFactor b u.2 *
        (weightedSinglet a b u * weightedSinglet a b v / (a + b)) *
        (spinFactor a v.1 * spinFactor b v.2) =
      a * b / (a + b) * ((if u = v then 1 else 0) - (if v = u.swap then 1 else 0)) := by
  have hab : a + b ≠ 0 := (add_pos ha hb).ne'
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  obtain ⟨i, j⟩ := u
  obtain ⟨k, l⟩ := v
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [spinFactor, weightedSinglet, Fin.isValue] <;> field_simp [hab] <;>
    first
    | linear_combination b * hsa + Real.sqrt a ^ 2 * hsb
    | linear_combination -(b * hsa + Real.sqrt a ^ 2 * hsb)

private noncomputable def filterMatrix {q : ℕ} (w : Fin q → ℝ) :
    Matrix (SpinConfig 2 q) (SpinConfig 2 q) ℂ :=
  Matrix.diagonal fun x => (fullFactor w x : ℂ)

private noncomputable def bondFilterFactor {q : ℕ} (w : Fin q → ℝ) (e : Fin (q - 1))
    (x : SpinConfig 2 q) : ℝ :=
  Real.sqrt (2 * w (bondLeft e) * w (bondRight e) / (w (bondLeft e) + w (bondRight e))) *
    outsideFactor w e x

private noncomputable def bondFilterMatrix {q : ℕ} (w : Fin q → ℝ) (e : Fin (q - 1)) :
    Matrix (SpinConfig 2 q) (SpinConfig 2 q) ℂ :=
  Matrix.diagonal fun x => (bondFilterFactor w e x : ℂ)

private noncomputable def unweightedBond {q : ℕ} (e : Fin (q - 1)) :
    Matrix (SpinConfig 2 q) (SpinConfig 2 q) ℂ :=
  (((1 / 2 : ℝ) : ℂ) • (1 - QMA1D.permutationMatrix (swapConfig e)))

private theorem filteredBond {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j) (e : Fin (q - 1)) :
    filterMatrix w * weightedBond w e * filterMatrix w =
      bondFilterMatrix w e * unweightedBond e * bondFilterMatrix w e := by
  let l := bondLeft e
  let r := bondRight e
  let a := w l
  let b := w r
  ext x y
  simp only [filterMatrix, bondFilterMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
    unweightedBond, QMA1D.permutationMatrix, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply,
    Matrix.of_apply, smul_eq_mul, weightedBond, embedBond, localMatrix, Finset.mem_insert, Finset.mem_singleton,
    not_or, and_imp]
  change ((fullFactor w x : ℂ) *
    (if ∀ j, j ≠ l → j ≠ r → x j = y j then
      weightedParentPair a b (x l, x r) (y l, y r) else 0)) * (fullFactor w y : ℂ) = _
  by_cases hout : ∀ j, j ≠ l → j ≠ r → x j = y j
  · rw [ite_eq_left hout]
    have hxy : x = y ↔ (x l, x r) = (y l, y r) := by
      constructor
      · rintro rfl
        rfl
      · intro h
        funext j
        by_cases hl : j = l
        · simpa only [hl] using congrArg Prod.fst h
        · by_cases hr : j = r
          · simpa only [hr] using congrArg Prod.snd h
          · exact hout j hl hr
    have hswap : y = swapConfig e x ↔ (y l, y r) = (x l, x r).swap := by
      rw [swapConfig_eq_iff]
      change ((∀ j, j ≠ l → j ≠ r → x j = y j) ∧ (y l = x r ∧ y r = x l)) ↔ _
      exact ⟨fun h => Prod.ext h.2.1 h.2.2, fun h => ⟨hout, Prod.mk.inj h⟩⟩
    have castIndicator (p : Prop) [Decidable p] :
        ((if p then (1 : ℝ) else 0 : ℝ) : ℂ) = if p then 1 else 0 := by split <;> simp
    simp only [weightedParentPair, Matrix.of_apply, ← Complex.ofReal_mul,
      hxy, hswap, ← castIndicator, ← Complex.ofReal_sub]
    apply congrArg Complex.ofReal
    rw [fullFactor_split w e x, fullFactor_split w e y]
    have hroot : Real.sqrt (2 * a * b / (a + b)) ^ 2 = 2 * a * b / (a + b) :=
      Real.sq_sqrt (by positivity [hw l, hw r])
    let c := Real.sqrt (2 * a * b / (a + b))
    let P := outsideFactor w e x
    let Q := outsideFactor w e y
    let u : BitPair := (x l, x r)
    let v : BitPair := (y l, y r)
    change (spinFactor a u.1 * (spinFactor b u.2 * P) *
      (weightedSinglet a b u * weightedSinglet a b v / (a + b))) *
      (spinFactor a v.1 * (spinFactor b v.2 * Q)) =
      c * P * (1 / 2 * ((if u = v then 1 else 0) - (if v = u.swap then 1 else 0))) * (c * Q)
    calc
      _ = (spinFactor a u.1 * spinFactor b u.2 *
          (weightedSinglet a b u * weightedSinglet a b v / (a + b)) *
          (spinFactor a v.1 * spinFactor b v.2)) * P * Q := by ring
      _ = _ := by
        rw [filteredPair_entry (hw l) (hw r) u v]
        change c ^ 2 = _ at hroot
        calc
          _ = (2 * a * b / (a + b)) * (1 / 2 *
              ((if u = v then (1 : ℝ) else 0) - (if v = u.swap then 1 else 0))) * P * Q := by ring
          _ = _ := by rw [← hroot]; ring
  · have hxy : x ≠ y := by rintro rfl; exact hout fun _ _ _ => rfl
    have hswap : y ≠ swapConfig e x := fun h => hout ((swapConfig_eq_iff e x y).mp h).1
    simp [hout, hxy, hswap]

private theorem rayleigh_diagonal_congr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℝ) (H : Matrix ι ι ℂ) (v : ι → ℂ) :
    rayleigh (Matrix.diagonal (fun x => (d x : ℂ)) * H * Matrix.diagonal (fun x => (d x : ℂ))) v =
      rayleigh H (fun x => (d x : ℂ) * v x) := by
  let D := Matrix.diagonal (fun x => (d x : ℂ))
  have hD : Dᴴ = D := by
    simp [D, Matrix.diagonal_conjTranspose]
  have hv : D.mulVec v = (fun x => (d x : ℂ) * v x) := funext (Matrix.mulVec_diagonal _ _)
  change (innerVec v ((D * H * D).mulVec v)).re = _
  rw [← hv, rayleigh, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h := innerVec_mulVec_conjTranspose D v (H.mulVec (D.mulVec v))
  rw [hD] at h
  rw [h]

private theorem weightedBond_energy {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (e : Fin (q - 1)) (v : SpinConfig 2 q → ℂ) :
    rayleigh (weightedBond w e) ((filterMatrix w).mulVec v) =
      (1 / 4) * ∑ x, bondFilterFactor w e x ^ 2 * Complex.normSq (v x - v (swapConfig e x)) := by
  have h := congrArg (fun M => rayleigh M v) (filteredBond w hw e)
  simp only [filterMatrix, bondFilterMatrix, rayleigh_diagonal_congr, unweightedBond,
    QMA1D.rayleigh_swap_penalty] at h
  rw [show (filterMatrix w).mulVec v = fun x => (fullFactor w x : ℂ) * v x from
    funext (Matrix.mulVec_diagonal _ _)]
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  have hfactor : bondFilterFactor w e (swapConfig e x) = bondFilterFactor w e x := by
    simp [bondFilterFactor, outsideFactor_swap]
  rw [hfactor, ← mul_sub, Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two]

private theorem spinFactor_pos {a : ℝ} (ha : 0 < a) (b : Fin 2) : 0 < spinFactor a b := by
  unfold spinFactor
  split <;> positivity

private theorem fullFactor_pos {q : ℕ} {w : Fin q → ℝ} (hw : ∀ j, 0 < w j) (x : SpinConfig 2 q) :
    0 < fullFactor w x :=
  Finset.prod_pos fun j _ => spinFactor_pos (hw j) (x j)

private theorem fullFactor_le_one_prod {q : ℕ} {w : Fin q → ℝ}
    (hw : ∀ j, 1 ≤ w j) (x : SpinConfig 2 q) :
    fullFactor w x ^ 2 ≤ ∏ j, w j := by
  simp only [fullFactor, ← Finset.prod_pow]
  refine Finset.prod_le_prod₀ (fun j _ => sq_nonneg _) fun j _ => ?_
  unfold spinFactor
  split
  · rw [Real.sq_sqrt (zero_le_one.trans (hw j))]
  · simpa using hw j

private theorem one_le_spinFactor {a : ℝ} (ha : 1 ≤ a) (b : Fin 2) : 1 ≤ spinFactor a b := by
  rw [spinFactor]
  split
  · simpa using Real.sqrt_le_sqrt ha
  · rfl

private theorem one_le_bondFilterFactor {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 1 ≤ w j)
    (e : Fin (q - 1)) (x : SpinConfig 2 q) : 1 ≤ bondFilterFactor w e x := by
  let a := w (bondLeft e)
  let b := w (bondRight e)
  have ha : 1 ≤ a := hw _
  have hb : 1 ≤ b := hw _
  have hsum : 0 < a + b := by linarith
  have hroot : 1 ≤ Real.sqrt (2 * a * b / (a + b)) := by
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    rw [le_div_iff₀ hsum, one_mul]
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  have hout : 1 ≤ outsideFactor w e x :=
    Finset.one_le_prod₀ fun j _ => one_le_spinFactor (hw j) (x j)
  exact one_le_mul_of_one_le_of_one_le hroot hout

/-- In the product filter's coordinates, the weighted energy is no smaller
than the unweighted adjacent-swap energy if every weight is at least one. -/
private theorem weightedParent_energy_domination {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 1 ≤ w j)
    (v : SpinConfig 2 q → ℂ) :
    (∑ e : Fin (q - 1), rayleigh (unweightedBond e) v) ≤
      rayleigh (weightedConfigParent w) ((filterMatrix w).mulVec v) := by
  rw [weightedConfigParent, QMA1D.rayleigh_finset_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [weightedBond_energy w (fun j => zero_lt_one.trans_le (hw j)), unweightedBond,
    QMA1D.rayleigh_swap_penalty]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine Finset.sum_le_sum fun x _ => ?_
  have h : 1 ≤ bondFilterFactor w e x := one_le_bondFilterFactor w hw e x
  have hsq : 1 ≤ bondFilterFactor w e x ^ 2 := by nlinarith
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq (Complex.normSq_nonneg _)

private theorem fullFactor_sqrt {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j) (x : SpinConfig 2 q) :
    fullFactor w x = Real.sqrt (∏ j ∈ occupationSupport x, w j) := by
  rw [Real.sqrt_prod _ (fun j _ => (hw j).le)]
  simp [fullFactor, occupationSupport, spinFactor, Finset.prod_filter]

private theorem occupationCard_perm {q : ℕ} (π : Equiv.Perm (Fin q)) (x : SpinConfig 2 q) :
    (occupationSupport (sitePermutation π x)).card = (occupationSupport x).card := by
  simp only [occupationSupport, Finset.card_filter]
  exact Equiv.sum_comp π (fun j => if x j = 1 then 1 else 0)

private theorem W_aux_config_apply {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (x : SpinConfig 2 q) (k : Fin (q + 1)) :
    (W_aux w hw).mat (spinBasis 2 q x) k = (fullFactor w x : ℂ) *
      (if (occupationSupport x).card = k.val then ((Real.sqrt (elemSymm q w k.val))⁻¹ : ℝ) else 0) := by
  have hidx : occupationBasis q (occupationSupport x) = spinBasis 2 q x :=
    congrArg (spinBasis 2 q) ((occupationEquiv q).symm_apply_apply x)
  rw [← hidx, W_aux_apply, weightedDickeEntry, fullFactor_sqrt w hw x]
  split <;> simp [div_eq_mul_inv]

private theorem filterMatrix_injective {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j) :
    Function.Injective (filterMatrix w).mulVec := by
  intro u v huv
  funext x
  have h := congrFun huv x
  simp only [filterMatrix, Matrix.mulVec_diagonal] at h
  exact mul_left_cancel₀ (by exact_mod_cast (fullFactor_pos hw x).ne') h

private theorem weightedBond_kills_invariant {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (e : Fin (q - 1)) (v : SpinConfig 2 q → ℂ) (hv : ∀ x, v (swapConfig e x) = v x) :
    (weightedBond w e).mulVec ((filterMatrix w).mulVec v) = 0 := by
  apply filterMatrix_injective w hw
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    filteredBond w hw e, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hsv : (unweightedBond e).mulVec ((bondFilterMatrix w e).mulVec v) = 0 := by
    rw [unweightedBond, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      QMA1D.permutationMatrix_mulVec]
    funext x
    simp [bondFilterMatrix, Matrix.mulVec_diagonal, bondFilterFactor, outsideFactor_swap, hv]
  rw [hsv, Matrix.mulVec_zero]

/-- Every weighted occupation state is annihilated by the full physical parent. -/
theorem weightedParent_annihilates {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j) :
    weightedParent w * (W_aux w hw).mat = 0 := by
  have hb (e : Fin (q - 1)) :
      weightedBond w e * (W_aux w hw).mat.submatrix (spinBasis 2 q) id = 0 := by
    ext x k
    let v : SpinConfig 2 q → ℂ := fun y => ((if (occupationSupport y).card = k.val then
      (Real.sqrt (elemSymm q w k.val))⁻¹ else (0 : ℝ)) : ℂ)
    have hv (y : SpinConfig 2 q) : v (swapConfig e y) = v y := by
      simp [v, swapConfig, occupationCard_perm]
    have hcol : (fun y => (W_aux w hw).mat (spinBasis 2 q y) k) = (filterMatrix w).mulVec v := by
      funext y
      simpa only [filterMatrix, Matrix.mulVec_diagonal, v, apply_ite, Complex.ofReal_inv,
        Complex.ofReal_zero] using W_aux_config_apply w hw y k
    change (weightedBond w e).mulVec (fun y => (W_aux w hw).mat (spinBasis 2 q y) k) x = 0
    rw [hcol, weightedBond_kills_invariant w hw e v hv]
    rfl
  have hz : weightedConfigParent w * (W_aux w hw).mat.submatrix (spinBasis 2 q) id = 0 := by
    simp [weightedConfigParent, Matrix.sum_mul, hb]
  let e := spinBasis 2 q
  have hW : ((W_aux w hw).mat.submatrix e id).submatrix e.symm id = (W_aux w hw).mat := by
    ext i j
    simp
  change (weightedConfigParent w).submatrix e.symm e.symm * (W_aux w hw).mat = 0
  rw [← hW, Matrix.submatrix_mul_equiv _ _ _ e.symm, hz]
  rfl

private noncomputable def unfilter {q : ℕ} (w : Fin q → ℝ) (ψ : Fin (2 ^ q) → ℂ)
    (x : SpinConfig 2 q) : ℂ :=
  ψ (spinBasis 2 q x) / (fullFactor w x : ℂ)

private theorem filter_unfilter_apply {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (ψ : Fin (2 ^ q) → ℂ) (x : SpinConfig 2 q) :
    (fullFactor w x : ℂ) * unfilter w ψ x = ψ (spinBasis 2 q x) := by
  have hx : (fullFactor w x : ℂ) ≠ 0 := by exact_mod_cast (fullFactor_pos hw x).ne'
  exact (mul_comm _ _).trans (div_mul_cancel₀ _ hx)

private theorem filter_unfilter {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (ψ : Fin (2 ^ q) → ℂ) :
    (filterMatrix w).mulVec (unfilter w ψ) = ψ ∘ spinBasis 2 q := by
  funext x
  rw [filterMatrix, Matrix.mulVec_diagonal]
  exact filter_unfilter_apply w hw ψ x

/-- The physical weighted parent is positive semidefinite for positive weights. -/
theorem weightedParent_nonneg {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j) :
    matLe 0 (weightedParent w) := by
  intro ψ
  rw [weightedParent, QMA1D.rayleigh_reindex, ← filter_unfilter w hw ψ, weightedConfigParent,
    QMA1D.rayleigh_finset_sum]
  have hzero : rayleigh (0 : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ) ψ = 0 := by
    simp [rayleigh, innerVec]
  rw [hzero]
  refine Finset.sum_nonneg fun e _ => ?_
  rw [weightedBond_energy w hw e]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _))

private noncomputable def swapEnergy {q : ℕ} (v : SpinConfig 2 q → ℂ) : ℝ :=
  ∑ e : Fin (q - 1), rayleigh (unweightedBond e) v

private theorem swapEnergy_nonneg {q : ℕ} (v : SpinConfig 2 q → ℂ) : 0 ≤ swapEnergy v := by
  refine Finset.sum_nonneg fun e _ => ?_
  rw [unweightedBond, QMA1D.rayleigh_swap_penalty]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _)

private theorem euclidean_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖ ^ 2 = ∑ x, Complex.normSq (v x) := by
  simp only [EuclideanSpace.norm_sq_eq, Complex.sq_norm]

private theorem euclidean_perm {ι : Type*} [Fintype ι] (π : Equiv.Perm ι) (v : ι → ℂ) :
    ‖(WithLp.toLp 2 (v ∘ π) : EuclideanSpace ℂ ι)‖ = ‖WithLp.toLp 2 v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [euclidean_sq, Function.comp_apply]
  exact Equiv.sum_comp π (Complex.normSq ∘ v)

private theorem adjacent_move_bound {q : ℕ} (e : Fin (q - 1)) (v : SpinConfig 2 q → ℂ) :
    ‖(WithLp.toLp 2 (v - v ∘ swapConfig e) : EuclideanSpace ℂ (SpinConfig 2 q))‖ ≤
      2 * Real.sqrt (swapEnergy v) := by
  have hl (f : Fin (q - 1)) : 0 ≤ rayleigh (unweightedBond f) v := by
    rw [unweightedBond, QMA1D.rayleigh_swap_penalty]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _)
  have he : rayleigh (unweightedBond e) v ≤ swapEnergy v :=
    Finset.single_le_sum (fun f _ => hl f) (Finset.mem_univ e)
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [euclidean_sq, mul_pow, Real.sq_sqrt (swapEnergy_nonneg v)]
  rw [unweightedBond, QMA1D.rayleigh_swap_penalty] at he
  simp only [Pi.sub_apply, Function.comp_apply]
  linarith

private theorem perm_product_move_bound {n : ℕ} (v : SpinConfig 2 (n + 1) → ℂ)
    (l : List (Fin n)) :
    ‖(WithLp.toLp 2 (v - v ∘ sitePermutation ((l.map QMA1D.adjacentSwap).prod)) :
      EuclideanSpace ℂ (SpinConfig 2 (n + 1)))‖ ≤ (l.length : ℝ) * (2 * Real.sqrt (swapEnergy v)) := by
  induction l with
  | nil =>
    have h : v ∘ sitePermutation (1 : Equiv.Perm (Fin (n + 1))) = v := by
      funext x
      rfl
    simp [h]
  | cons e l ih =>
    let π := sitePermutation (QMA1D.adjacentSwap e)
    let ρ := sitePermutation ((l.map QMA1D.adjacentSwap).prod)
    have he := adjacent_move_bound (q := n + 1) e v
    change ‖(WithLp.toLp 2 (v - v ∘ π) : EuclideanSpace ℂ (SpinConfig 2 (n + 1)))‖ ≤ _ at he
    rw [List.map_cons, List.prod_cons]
    have hsplit : v - v ∘ sitePermutation (QMA1D.adjacentSwap e * (l.map QMA1D.adjacentSwap).prod) =
        (v - v ∘ π) + (v - v ∘ ρ) ∘ π := by
      funext x
      change v x - v (ρ (π x)) = (v x - v (π x)) + (v (π x) - v (ρ (π x)))
      abel
    rw [hsplit, WithLp.toLp_add]
    refine (norm_add_le _ _).trans ?_
    rw [euclidean_perm π (v - v ∘ ρ), List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

private theorem perm_move_bound {n : ℕ} (v : SpinConfig 2 (n + 1) → ℂ)
    (π : Equiv.Perm (Fin (n + 1))) :
    ‖(WithLp.toLp 2 (v - v ∘ sitePermutation π) : EuclideanSpace ℂ (SpinConfig 2 (n + 1)))‖ ≤
      ((n + 1).choose 2 : ℝ) * (2 * Real.sqrt (swapEnergy v)) := by
  obtain ⟨l, hlen, rfl⟩ := QMA1D.adjacentSwap_factorization n π
  refine (perm_product_move_bound v l).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast hlen

private noncomputable def symmetricAverage {q : ℕ} (v : SpinConfig 2 q → ℂ) :
    SpinConfig 2 q → ℂ :=
  (Fintype.card (Equiv.Perm (Fin q)) : ℝ)⁻¹ • ∑ π : Equiv.Perm (Fin q), v ∘ sitePermutation π

private theorem symmetricAverage_invariant {q : ℕ} (v : SpinConfig 2 q → ℂ)
    (π : Equiv.Perm (Fin q)) (x : SpinConfig 2 q) :
    symmetricAverage v (sitePermutation π x) = symmetricAverage v x := by
  simp only [symmetricAverage, Pi.smul_apply, Finset.sum_apply, Function.comp_apply]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft π) (fun ρ => v (sitePermutation ρ x))

private theorem symmetricAverage_norm_bound {n : ℕ} (v : SpinConfig 2 (n + 1) → ℂ) :
    ‖(WithLp.toLp 2 (v - symmetricAverage v) : EuclideanSpace ℂ (SpinConfig 2 (n + 1)))‖ ≤
      ((n + 1).choose 2 : ℝ) * (2 * Real.sqrt (swapEnergy v)) := by
  let c : ℝ := Fintype.card (Equiv.Perm (Fin (n + 1)))
  let b : ℝ := ((n + 1).choose 2 : ℝ) * (2 * Real.sqrt (swapEnergy v))
  have hc : 0 < c := by
    change (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin (n + 1))) : ℝ)
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin (n + 1)))
  have hdiff : v - symmetricAverage v =
      c⁻¹ • ∑ π : Equiv.Perm (Fin (n + 1)), (v - v ∘ sitePermutation π) := by
    simp only [symmetricAverage, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul]
    let s := ∑ π : Equiv.Perm (Fin (n + 1)), v ∘ sitePermutation π
    change v - c⁻¹ • s = (c⁻¹ * c) • v - c⁻¹ • s
    rw [inv_mul_cancel₀ hc.ne', one_smul]
  rw [hdiff, WithLp.toLp_smul, WithLp.toLp_sum, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ c⁻¹ * ∑ π : Equiv.Perm (Fin (n + 1)),
        ‖(WithLp.toLp 2 (v - v ∘ sitePermutation π) : EuclideanSpace ℂ (SpinConfig 2 (n + 1)))‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ c⁻¹ * ∑ _π : Equiv.Perm (Fin (n + 1)), b :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun π _ => perm_move_bound v π) (by positivity)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      change c⁻¹ * (c * b) = b
      rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

private def initialOccupation (q k : ℕ) (j : Fin q) : Fin 2 :=
  if j.val < k then 1 else 0

private theorem sortDesc_eq_initialOccupation {q : ℕ} (x : SpinConfig 2 q) :
    sitePermutation (Tuple.sortDesc x) x = initialOccupation q (occupationSupport x).card := by
  have hone (b : Fin 2) : 1 ≤ b ↔ b = 1 := by fin_cases b <;> decide
  let sorted := sitePermutation (Tuple.sortDesc x) x
  have hanti : Antitone sorted := Tuple.antitone_sortDesc x
  funext j
  have h := Tuple.lt_card_ge_iff_apply_ge_of_antitone (j := j) (a := (1 : Fin 2)) hanti
  simp only [hone] at h
  change (j.val < (occupationSupport sorted).card) ↔ sorted j = 1 at h
  rw [show (occupationSupport sorted).card = (occupationSupport x).card from occupationCard_perm _ _]
    at h
  change sorted j = if j.val < (occupationSupport x).card then 1 else 0
  simp only [h]
  generalize sorted j = b
  fin_cases b <;> decide

private theorem filtered_symmetric_in_code {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (v : SpinConfig 2 q → ℂ) (hv : ∀ π : Equiv.Perm (Fin q), ∀ x, v (sitePermutation π x) = v x) :
    ∃ a : Fin (q + 1) → ℂ, ∀ x,
      (W_aux w hw).mat.mulVec a (spinBasis 2 q x) = (fullFactor w x : ℂ) * v x := by
  let a (k : Fin (q + 1)) :=
    (Real.sqrt (elemSymm q w k.val) : ℂ) * v (initialOccupation q k.val)
  refine ⟨a, fun x => ?_⟩
  have hcard : (occupationSupport x).card ≤ q := (Finset.card_filter_le _ _).trans (by simp)
  let k : Fin (q + 1) := ⟨(occupationSupport x).card, Nat.lt_succ_of_le hcard⟩
  simp only [Matrix.mulVec, dotProduct, W_aux_config_apply]
  rw [Finset.sum_eq_single k]
  · have hroot : (Real.sqrt (elemSymm q w k.val) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (elemSymm_pos hw k)).ne'
    have hsort := hv (Tuple.sortDesc x) x
    rw [sortDesc_eq_initialOccupation] at hsort
    have hk : (occupationSupport x).card = k.val := rfl
    simp only [hk, ite_true, Complex.ofReal_inv, a, mul_assoc]
    rw [← mul_assoc ((Real.sqrt (elemSymm q w k.val) : ℂ)⁻¹), inv_mul_cancel₀ hroot, one_mul]
    rw [hsort]
  · intro j _ hj
    have hne : (occupationSupport x).card ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [hne]
  · simp

/-- The paper's explicit lower bound on the gap of the physical weighted parent. -/
noncomputable def weightedParentGap {q : ℕ} (w : Fin q → ℝ) : ℝ :=
  (4 * (q.choose 2 : ℝ) ^ 2 * ∏ j, w j)⁻¹

theorem weightedParentGap_pos {q : ℕ} (hq : 2 ≤ q) {w : Fin q → ℝ} (hw : ∀ j, 0 < w j) :
    0 < weightedParentGap w := by
  have hc : (0 : ℝ) < q.choose 2 := by exact_mod_cast Nat.choose_pos hq
  have hwprod : 0 < ∏ j, w j := Finset.prod_pos fun j _ => hw j
  unfold weightedParentGap
  positivity

/-- The lower bound is measured above the actual orthogonal projector of the weighted code. -/
theorem weightedParent_gap {q : ℕ} (hq : 2 ≤ q) (w : Fin q → ℝ) (hw : ∀ j, 1 ≤ w j) :
    matLe ((weightedParentGap w : ℂ) • (W_aux w (fun j => zero_lt_one.trans_le (hw j))).perpProj)
      (weightedParent w) := by
  obtain _ | n := q
  · omega
  let hw' : ∀ j, 0 < w j := fun j => zero_lt_one.trans_le (hw j)
  intro ψ
  let v := unfilter w ψ
  let g := symmetricAverage v
  obtain ⟨a, ha⟩ := filtered_symmetric_in_code w hw' g (symmetricAverage_invariant v)
  have hdist := QMA1D.rayleigh_perpProj_le (W_aux w hw') ψ a
  have hnorm : vecNormSq (ψ - (W_aux w hw').mat.mulVec a) ≤
      (∏ j, w j) * ‖(WithLp.toLp 2 (v - g) : EuclideanSpace ℂ (SpinConfig 2 (n + 1)))‖ ^ 2 := by
    rw [QMA1D.vecNormSq_sum_normSq, euclidean_sq, Finset.mul_sum]
    rw [← (spinBasis 2 (n + 1)).sum_comp
      (fun i => Complex.normSq ((ψ - (W_aux w hw').mat.mulVec a) i))]
    refine Finset.sum_le_sum fun x _ => ?_
    simp only [Pi.sub_apply, ha]
    rw [← filter_unfilter_apply w hw' ψ x]
    change Complex.normSq ((fullFactor w x : ℂ) * v x - (fullFactor w x : ℂ) * g x) ≤ _
    rw [← mul_sub, Complex.normSq_mul, Complex.normSq_ofReal, ← pow_two]
    exact mul_le_mul_of_nonneg_right (fullFactor_le_one_prod hw x) (Complex.normSq_nonneg _)
  have hE : swapEnergy v ≤ rayleigh (weightedParent w) ψ := by
    rw [weightedParent, QMA1D.rayleigh_reindex, ← filter_unfilter w hw' ψ]
    exact weightedParent_energy_domination w hw v
  have hsq :
      ‖(WithLp.toLp 2 (v - g) : EuclideanSpace ℂ (SpinConfig 2 (n + 1)))‖ ^ 2 ≤
        4 * ((n + 1).choose 2 : ℝ) ^ 2 * rayleigh (weightedParent w) ψ := by
    calc
      _ ≤ (((n + 1).choose 2 : ℝ) * (2 * Real.sqrt (swapEnergy v))) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (symmetricAverage_norm_bound v)
      _ = 4 * ((n + 1).choose 2 : ℝ) ^ 2 * swapEnergy v := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (swapEnergy_nonneg v)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (by positivity)
  have hpos : 0 < 4 * ((n + 1).choose 2 : ℝ) ^ 2 * ∏ j, w j := by
    have hc : (0 : ℝ) < (n + 1).choose 2 := by exact_mod_cast Nat.choose_pos hq
    have hwprod : 0 < ∏ j, w j := Finset.prod_pos fun j _ => hw' j
    positivity
  rw [QMA1D.rayleigh_real_smul, weightedParentGap, inv_mul_eq_div]
  apply (div_le_iff₀ hpos).mpr
  refine hdist.trans (hnorm.trans ?_)
  exact (mul_le_mul_of_nonneg_left hsq (Finset.prod_nonneg fun j _ => (hw' j).le)).trans_eq (by ring)

/-- The kernel of the physical parent at weights at least one is the weighted occupation code. -/
theorem weightedParent_kernel_of_one_le {q : ℕ} (hq : 2 ≤ q) (w : Fin q → ℝ) (hw : ∀ j, 1 ≤ w j)
    (ψ : Fin (2 ^ q) → ℂ) :
    (weightedParent w).mulVec ψ = 0 ↔
      ∃ v, (W_aux w (fun j => zero_lt_one.trans_le (hw j))).mat.mulVec v = ψ := by
  let hw' : ∀ j, 0 < w j := fun j => zero_lt_one.trans_le (hw j)
  exact QMA1D.kernel_eq_range_of_gap (W_aux w hw') (weightedParent w) (weightedParentGap_pos hq hw')
    (weightedParent_annihilates w hw') (weightedParent_gap hq w hw) ψ

/-- Every zero-energy vector of the physical weighted parent is a weighted occupation vector. -/
theorem weightedParent_kernel {q : ℕ} (hq : 2 ≤ q) (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (ψ : Fin (2 ^ q) → ℂ) :
    (weightedParent w).mulVec ψ = 0 ↔ ∃ a, (W_aux w hw).mat.mulVec a = ψ := by
  constructor
  · intro hψ
    obtain _ | n := q
    · omega
    let v := unfilter w ψ
    have hE : rayleigh (weightedParent w) ψ = 0 := by simp [rayleigh, hψ, innerVec]
    rw [weightedParent, QMA1D.rayleigh_reindex, ← filter_unfilter w hw ψ,
      weightedConfigParent, QMA1D.rayleigh_finset_sum] at hE
    have hweight (e : Fin n) (x : SpinConfig 2 (n + 1)) : 0 < bondFilterFactor w e x := by
      have hout : 0 < outsideFactor w e x := Finset.prod_pos fun j _ => spinFactor_pos (hw j) (x j)
      unfold bondFilterFactor
      positivity [hw (bondLeft e), hw (bondRight e)]
    have hlocal (e : Fin n) (x : SpinConfig 2 (n + 1)) :
        0 ≤ bondFilterFactor w e x ^ 2 * Complex.normSq (v x - v (swapConfig (q := n + 1) e x)) :=
      mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
    have hterm (e : Fin n) :
        0 ≤ rayleigh (weightedBond w e) ((filterMatrix w).mulVec v) := by
      rw [weightedBond_energy w hw e]
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun x _ => hlocal e x)
    have hs (e : Fin n) (x : SpinConfig 2 (n + 1)) : v (swapConfig (q := n + 1) e x) = v x := by
      have h := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg hterm).mp hE) e
      rw [weightedBond_energy w hw e] at h
      have hsum := (mul_eq_zero.mp h).resolve_left (by norm_num)
      have hx := congrFun ((Fintype.sum_eq_zero_iff_of_nonneg (hlocal e)).mp hsum) x
      exact (sub_eq_zero.mp (Complex.normSq_eq_zero.mp
        ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ (hweight e x).ne')))).symm
    have hlist (l : List (Fin n)) (x : SpinConfig 2 (n + 1)) :
        v (sitePermutation (l.map QMA1D.adjacentSwap).prod x) = v x := by
      induction l generalizing x with
      | nil => rfl
      | cons e l ih =>
        change v (sitePermutation (l.map QMA1D.adjacentSwap).prod (swapConfig (q := n + 1) e x)) = v x
        exact (ih (swapConfig (q := n + 1) e x)).trans (hs e x)
    have hall (π : Equiv.Perm (Fin (n + 1))) (x : SpinConfig 2 (n + 1)) :
        v (sitePermutation π x) = v x := by
      obtain ⟨l, _, rfl⟩ := QMA1D.adjacentSwap_factorization n π
      exact hlist l x
    obtain ⟨a, ha⟩ := filtered_symmetric_in_code w hw v hall
    refine ⟨a, funext ((spinBasis 2 (n + 1)).surjective.forall.mpr fun x => ?_)⟩
    exact (ha x).trans (filter_unfilter_apply w hw ψ x)
  · rintro ⟨a, rfl⟩
    rw [Matrix.mulVec_mulVec, weightedParent_annihilates w hw, Matrix.zero_mulVec]

private noncomputable def bondMap {q : ℕ} (e : Fin (q - 1)) :
    Matrix BitPair BitPair ℂ →ₗ[ℂ] Matrix (SpinConfig 2 q) (SpinConfig 2 q) ℂ where
  toFun := embedBond e
  map_add' A B := by
    ext x y
    simp only [embedBond, localMatrix, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c A := by
    ext x y
    simp only [embedBond, localMatrix, Matrix.of_apply, RingHom.id_apply, Matrix.smul_apply]
    split_ifs <;> simp

private theorem outside_and_pair {q : ℕ} (l r : Fin q) (x y : SpinConfig 2 q) :
    (∀ j, j ≠ l → x j = y j) ↔
      (∀ j, j ≠ l → j ≠ r → x j = y j) ∧ (r ≠ l → x r = y r) := by
  constructor
  · intro h
    exact ⟨fun j hj _ => h j hj, h r⟩
  · rintro ⟨hout, hr⟩ j hj
    by_cases h : j = r
    · subst j
      exact hr hj
    · exact hout j hj h

private theorem bondMap_left {q : ℕ} (e : Fin (q - 1)) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    bondMap e (A ⊗ₖ 1) = embedSite (bondLeft e) A := by
  ext x y
  change embedBond e (A ⊗ₖ 1) x y = _
  simp only [embedBond, embedSite, localMatrix, Matrix.of_apply, Finset.mem_insert,
    Finset.mem_singleton, not_or, and_imp, Matrix.kronecker_apply, Matrix.one_apply]
  have hr : (bondRight e ≠ bondLeft e → x (bondRight e) = y (bondRight e)) ↔
      x (bondRight e) = y (bondRight e) := ⟨fun h => h (bondEndpoints_ne e).symm, fun h _ => h⟩
  simp only [outside_and_pair (bondLeft e) (bondRight e) x y, hr, ite_and, mul_ite, mul_one, mul_zero]

private theorem bondMap_right {q : ℕ} (e : Fin (q - 1)) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    bondMap e (1 ⊗ₖ A) = embedSite (bondRight e) A := by
  ext x y
  change embedBond e (1 ⊗ₖ A) x y = _
  simp only [embedBond, embedSite, localMatrix, Matrix.of_apply, Finset.mem_insert,
    Finset.mem_singleton, not_or, and_imp, Matrix.kronecker_apply, Matrix.one_apply]
  have h : (∀ j, j ≠ bondRight e → j ≠ bondLeft e → x j = y j) ↔
      (∀ j, j ≠ bondLeft e → j ≠ bondRight e → x j = y j) :=
    ⟨fun h j hl hr => h j hr hl, fun h j hr hl => h j hl hr⟩
  have hl : (bondLeft e ≠ bondRight e → x (bondLeft e) = y (bondLeft e)) ↔
      x (bondLeft e) = y (bondLeft e) := ⟨fun h => h (bondEndpoints_ne e), fun h _ => h⟩
  simp only [outside_and_pair (bondRight e) (bondLeft e) x y, h, hl, ite_and, ite_mul, one_mul,
    zero_mul]

private theorem bondMap_one {q : ℕ} (e : Fin (q - 1)) : bondMap e 1 = 1 := by
  rw [← Matrix.one_kronecker_one, bondMap_left]
  ext x y
  simp only [embedSite, localMatrix, Matrix.of_apply, Finset.mem_singleton,
    Matrix.one_apply, ← ite_and]
  exact if_congr ⟨fun ⟨hout, h⟩ => funext fun j => by
    by_cases hj : j = bondLeft e
    · simpa only [hj] using h
    · exact hout j hj, fun h => ⟨fun j _ => congrFun h j, congrFun h _⟩⟩ rfl rfl

private noncomputable def weightedShift {q : ℕ} (w : Fin q → ℝ) (e : Fin (q - 1)) : ℝ :=
  (w (bondRight e) - w (bondLeft e)) / (4 * (w (bondLeft e) + w (bondRight e)))

private noncomputable def weightedExchange {q : ℕ} (w : Fin q → ℝ)
    (e : Fin (q - 1)) : PauliAxis → ℝ
  | .X | .Y => -Real.sqrt (w (bondLeft e) * w (bondRight e)) / (2 * (w (bondLeft e) + w (bondRight e)))
  | .Z => -1 / 4

/-- The bond projectors realized by XXZ exchanges and single-site longitudinal fields. -/
noncomputable def weightedChainXYZ (q : ℕ) (w : Fin q → ℝ) : XYZChain q where
  scalar := ((q - 1 : ℕ) : ℝ) / 4
  exchange := weightedExchange w
  field j a := match a with
    | .X | .Y => 0
    | .Z =>
      let leftTerm := if h : 0 < j.val then
        let wPrev := w ⟨j.val - 1, by omega⟩
        (w j - wPrev) / (4 * (wPrev + w j))
      else 0
      let rightTerm := if h : j.val + 1 < q then
        (let wNext := w ⟨j.val + 1, h⟩; -(wNext - w j) / (4 * (w j + wNext)))
      else 0
      leftTerm + rightTerm

private theorem weightedBond_pauli_sum {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (e : Fin (q - 1)) :
    weightedBond w e = (1 / 4 : ℂ) • 1 +
      (∑ a : PauliAxis, (weightedExchange w e a : ℂ) • embedBond e (pauliMat a ⊗ₖ pauliMat a)) +
      ((weightedShift w e : ℂ) • embedSite (bondRight e) pauliZ -
        (weightedShift w e : ℂ) • embedSite (bondLeft e) pauliZ) := by
  let l := bondLeft e
  let r := bondRight e
  let c : ℂ := (weightedShift w e : ℂ)
  let t : ℂ := ((Real.sqrt (w l * w r) / (2 * (w l + w r)) : ℝ) : ℂ)
  have h := congrArg (bondMap e) (weightedParentPair_xyz (hw l) (hw r))
  change weightedBond w e = bondMap e ((1 / 4 : ℂ) • (1 - pauliZ ⊗ₖ pauliZ) +
    c • (1 ⊗ₖ pauliZ - pauliZ ⊗ₖ 1) - t • (pauliX ⊗ₖ pauliX + pauliY ⊗ₖ pauliY)) at h
  rw [h]
  have huniv : (Finset.univ : Finset PauliAxis) = {.X, .Y, .Z} := rfl
  simp only [map_sub, map_smul, map_add, bondMap_one, bondMap_left, bondMap_right, huniv,
    Finset.sum_insert (by decide : PauliAxis.X ∉ ({.Y, .Z} : Finset PauliAxis)),
    Finset.sum_insert (by decide : PauliAxis.Y ∉ ({.Z} : Finset PauliAxis)), Finset.sum_singleton,
    weightedExchange, pauliMat, neg_div, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, smul_sub, smul_add]
  simp only [← Complex.ofReal_div]
  change (1 / 4 : ℂ) • 1 - (1 / 4 : ℂ) • embedBond e (pauliZ ⊗ₖ pauliZ) +
      (c • embedSite r pauliZ - c • embedSite l pauliZ) -
      (t • embedBond e (pauliX ⊗ₖ pauliX) + t • embedBond e (pauliY ⊗ₖ pauliY)) = _
  change _ = (1 / 4 : ℂ) • 1 +
    (-t • embedBond e (pauliX ⊗ₖ pauliX) +
      (-t • embedBond e (pauliY ⊗ₖ pauliY) + -(1 / 4 : ℂ) • embedBond e (pauliZ ⊗ₖ pauliZ))) +
    (c • embedSite r pauliZ - c • embedSite l pauliZ)
  simp only [neg_smul]
  abel

private theorem weighted_right_shift_sum {q : ℕ} (w : Fin q → ℝ) (j : Fin q) :
    (∑ e : Fin (q - 1), if bondRight e = j then weightedShift w e else 0) =
      if h : 0 < j.val then
        let wPrev := w ⟨j.val - 1, by omega⟩
        (w j - wPrev) / (4 * (wPrev + w j))
      else 0 := by
  split_ifs with hj
  · let e : Fin (q - 1) := ⟨j.val - 1, by omega⟩
    have he : bondRight e = j := by
      apply Fin.ext
      change j.val - 1 + 1 = j.val
      omega
    rw [Finset.sum_eq_single e, ite_eq_left he]
    · rw [weightedShift, he]
      rfl
    · intro k _ hne
      apply ite_eq_right
      intro h
      apply hne
      apply Fin.ext
      have hval := congrArg Fin.val h
      change k.val + 1 = j.val at hval
      change k.val = j.val - 1
      omega
    · simp
  · refine Finset.sum_eq_zero fun e _ => ite_eq_right fun h => ?_
    have hval := congrArg Fin.val h
    change e.val + 1 = j.val at hval
    omega

private theorem weighted_left_shift_sum {q : ℕ} (w : Fin q → ℝ) (j : Fin q) :
    (∑ e : Fin (q - 1), if bondLeft e = j then weightedShift w e else 0) =
      if h : j.val + 1 < q then
        let wNext := w ⟨j.val + 1, h⟩
        (wNext - w j) / (4 * (w j + wNext))
      else 0 := by
  split_ifs with hj
  · let e : Fin (q - 1) := ⟨j.val, by omega⟩
    have he : bondLeft e = j := Fin.ext rfl
    rw [Finset.sum_eq_single e, ite_eq_left he]
    · rfl
    · intro k _ hne
      apply ite_eq_right
      intro h
      apply hne
      have hval : k.val = j.val := congrArg (fun z : Fin q => z.val) h
      exact Fin.ext hval
    · simp
  · refine Finset.sum_eq_zero fun e _ => ite_eq_right fun h => ?_
    have hval := congrArg Fin.val h
    have hlt := (bondRight e).isLt
    change e.val = j.val at hval
    change e.val + 1 < q at hlt
    omega

private theorem sum_weighted_fields {q : ℕ} (w : Fin q → ℝ) :
    (∑ e : Fin (q - 1), ((weightedShift w e : ℂ) • embedSite (bondRight e) pauliZ -
      (weightedShift w e : ℂ) • embedSite (bondLeft e) pauliZ)) =
    ∑ j : Fin q, ((weightedChainXYZ q w).field j .Z : ℂ) • embedSite j pauliZ := by
  have hmove (p : Fin (q - 1) → Fin q) :
      (∑ e : Fin (q - 1), (weightedShift w e : ℂ) • embedSite (p e) pauliZ) =
        ∑ j : Fin q, ((∑ e : Fin (q - 1), if p e = j then weightedShift w e else 0 : ℝ) : ℂ) •
          embedSite j pauliZ := by
    calc
      _ = ∑ e : Fin (q - 1), ∑ j : Fin q, ((if p e = j then weightedShift w e else (0 : ℝ)) : ℂ) •
          embedSite j pauliZ := by
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [Finset.sum_eq_single (p e), ite_eq_left rfl]
        · intro j _ hj
          rw [ite_eq_right hj.symm, Complex.ofReal_zero, zero_smul]
        · simp
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        change _ = Complex.ofRealHom (∑ e : Fin (q - 1), if p e = j then weightedShift w e else 0) •
          embedSite j pauliZ
        rw [map_sum, Finset.sum_smul]
        simp only [Complex.ofRealHom_eq_coe, apply_ite]
  rw [Finset.sum_sub_distrib, hmove bondRight, hmove bondLeft, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [weighted_right_shift_sum, weighted_left_shift_sum, ← sub_smul, ← Complex.ofReal_sub]
  congr 2
  dsimp only [weightedChainXYZ]
  split_ifs <;> ring

/-- The two-qubit projector realization is exactly the chain's XYZ-plus-fields matrix. -/
theorem weightedChainXYZ_toMatrix {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j) :
    (weightedChainXYZ q w).toMatrix = weightedParent w := by
  unfold XYZChain.toMatrix weightedParent
  congr 1
  unfold weightedConfigParent
  simp only [weightedBond_pauli_sum w hw, Finset.sum_add_distrib, sum_weighted_fields]
  have haxes : (Finset.univ : Finset PauliAxis) = {.Z, .X, .Y} := by
    decide
  have hfields (j : Fin q) :
      (∑ a : PauliAxis, ((weightedChainXYZ q w).field j a : ℂ) • embedSite j (pauliMat a)) =
        ((weightedChainXYZ q w).field j .Z : ℂ) • embedSite j pauliZ := by
    have hX : (weightedChainXYZ q w).field j .X = 0 := rfl
    have hY : (weightedChainXYZ q w).field j .Y = 0 := rfl
    rw [haxes]
    simp [Finset.sum_insert, hX, hY, pauliMat]
  simp only [hfields]
  change (((((q - 1 : ℕ) : ℝ) / 4 : ℝ) : ℂ) • 1 + _ + _) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
  rw [div_eq_mul_inv, one_div]
  rfl

end QMA1D
