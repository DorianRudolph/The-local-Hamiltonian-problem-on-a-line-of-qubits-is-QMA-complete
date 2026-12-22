import QMA1D.Basic
import Mathlib.Data.Finset.Powerset

/-! Weighted occupation states and their diagonal compression. -/

namespace QMA1D

open Matrix Complex

/-- Subsets of occupied sites label the binary computational basis. -/
def occupationSupport {q : ℕ} (x : SpinConfig 2 q) : Finset (Fin q) :=
  Finset.univ.filter fun p => x p = 1

def occupationEquiv (q : ℕ) : SpinConfig 2 q ≃ Finset (Fin q) where
  toFun := occupationSupport
  invFun s p := if p ∈ s then 1 else 0
  left_inv x := by
    funext p
    change (if p ∈ occupationSupport x then (1 : Fin 2) else 0) = x p
    simp only [occupationSupport, Finset.mem_filter, Finset.mem_univ, true_and]
    generalize x p = b
    fin_cases b <;> decide
  right_inv s := by
    ext p
    by_cases h : p ∈ s <;> simp [occupationSupport, h]

/-- The computational-basis index of an occupied subset. -/
noncomputable def occupationBasis (q : ℕ) : Finset (Fin q) ≃ Fin (2 ^ q) :=
  (occupationEquiv q).symm.trans (spinBasis 2 q)

/-- The occupation normalization e_k(w). -/
noncomputable def elemSymm (q : ℕ) (w : Fin q → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ Finset.univ.powersetCard k, ∏ j ∈ s, w j

theorem elemSymm_pos {q : ℕ} {w : Fin q → ℝ} (hw : ∀ j, 0 < w j) (k : Fin (q + 1)) :
    0 < elemSymm q w k.val := by
  have hnonempty : (Finset.univ.powersetCard k.val : Finset (Finset (Fin q))).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa using Nat.lt_succ_iff.mp k.isLt)
  exact Finset.sum_pos (fun s _ => Finset.prod_pos fun p _ => hw p) hnonempty

/-- The amplitude of subset s in normalized weighted occupation state k. -/
noncomputable def weightedDickeEntry {q : ℕ} (w : Fin q → ℝ) (s : Finset (Fin q))
    (k : Fin (q + 1)) : ℂ :=
  if s.card = k.val then ((Real.sqrt (∏ j ∈ s, w j) / Real.sqrt (elemSymm q w k.val) : ℝ) : ℂ)
  else 0

private noncomputable def weightedDickeMatrix {q : ℕ} (w : Fin q → ℝ) :
    Matrix (Finset (Fin q)) (Fin (q + 1)) ℂ := Matrix.of (weightedDickeEntry w)

/-- Weighted expectation of a diagonal physical observable at occupation k. -/
noncomputable def occupationExpectation {q : ℕ} (w : Fin q → ℝ)
    (d : Finset (Fin q) → ℝ) (k : Fin (q + 1)) : ℝ :=
  (∑ s ∈ Finset.univ.powersetCard k.val, (∏ j ∈ s, w j) * d s) / elemSymm q w k.val

private theorem weightedDickeMatrix_diagonal {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (d : Finset (Fin q) → ℝ) :
    (weightedDickeMatrix w)ᴴ * Matrix.diagonal (fun s => (d s : ℂ)) * weightedDickeMatrix w =
      Matrix.diagonal (fun k => (occupationExpectation w d k : ℂ)) := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
    weightedDickeMatrix, Matrix.of_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    have hfilter : (Finset.univ.filter (fun s : Finset (Fin q) => s.card = i.val)) =
        Finset.univ.powersetCard i.val := by ext s; simp
    have hsum : (∑ s : Finset (Fin q),
          star (weightedDickeEntry w s i) * (d s : ℂ) * weightedDickeEntry w s i) =
        ∑ s : Finset (Fin q), if s.card = i.val then
          (((∏ p ∈ s, w p) * d s / elemSymm q w i.val : ℝ) : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s.card = i.val
      · simp only [weightedDickeEntry, hs, ite_true, Complex.star_def, Complex.conj_ofReal,
          ← Complex.ofReal_mul]
        congr 1
        let r := ∏ p ∈ s, w p
        let e := elemSymm q w i.val
        have hr : 0 ≤ r := Finset.prod_nonneg fun p _ => (hw p).le
        have he : 0 ≤ e := (elemSymm_pos hw i).le
        change (Real.sqrt r / Real.sqrt e * d s) * (Real.sqrt r / Real.sqrt e) = r * d s / e
        calc
          _ = (Real.sqrt r * Real.sqrt r * d s) / (Real.sqrt e * Real.sqrt e) := by ring
          _ = _ := by rw [Real.mul_self_sqrt hr, Real.mul_self_sqrt he]
      · simp [weightedDickeEntry, hs]
    rw [hsum, ← Finset.sum_filter, hfilter]
    change (∑ s ∈ Finset.univ.powersetCard i.val,
      Complex.ofRealHom ((∏ p ∈ s, w p) * d s / elemSymm q w i.val)) = _
    rw [← map_sum Complex.ofRealHom]
    simp only [Complex.ofRealHom_eq_coe, occupationExpectation, div_eq_mul_inv, Finset.sum_mul]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun s _ => ?_
    by_cases hi : s.card = i.val
    · have hj : s.card ≠ j.val := fun hj => hij (Fin.ext (hi.symm.trans hj))
      simp [weightedDickeEntry, hj]
    · simp [weightedDickeEntry, hi]

private theorem weightedDickeMatrix_isometry {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j) :
    (weightedDickeMatrix w)ᴴ * weightedDickeMatrix w = 1 := by
  have h := weightedDickeMatrix_diagonal w hw (fun _ => 1)
  have he (k : Fin (q + 1)) : elemSymm q w k.val / elemSymm q w k.val = 1 :=
    div_self (elemSymm_pos hw k).ne'
  simp only [Complex.ofReal_one, Matrix.diagonal_one, Matrix.mul_one, occupationExpectation, mul_one]
    at h
  change _ = Matrix.diagonal (fun k : Fin (q + 1) =>
    ((elemSymm q w k.val / elemSymm q w k.val : ℝ) : ℂ)) at h
  simpa only [he, Complex.ofReal_one, Matrix.diagonal_one] using h

/-- The columns of the physical auxiliary encoding are the weighted occupation states. -/
noncomputable def W_aux {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j) :
    Isometry (2 ^ q) (q + 1) where
  mat := (weightedDickeMatrix w).submatrix (occupationBasis q).symm id
  is_iso := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ (occupationBasis q).symm,
      Matrix.submatrix_id_id, weightedDickeMatrix_isometry w hw]

theorem W_aux_apply {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (s : Finset (Fin q)) (k : Fin (q + 1)) :
    (W_aux w hw).mat (occupationBasis q s) k = weightedDickeEntry w s k := by
  simp [W_aux, weightedDickeMatrix]

/-- Compression of a diagonal physical operator in the weighted occupation basis. -/
theorem W_aux_diagonal_compression {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (d : Finset (Fin q) → ℝ) :
    compress (W_aux w hw)
      (Matrix.reindex (occupationBasis q) (occupationBasis q)
        (Matrix.diagonal (fun s => (d s : ℂ)))) =
      Matrix.diagonal (fun k => (occupationExpectation w d k : ℂ)) := by
  let e := (occupationBasis q).symm
  change ((weightedDickeMatrix w).submatrix e id)ᴴ *
    (Matrix.diagonal (fun s => (d s : ℂ))).submatrix e e * (weightedDickeMatrix w).submatrix e id = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e,
    Matrix.submatrix_mul_equiv _ _ _ e, Matrix.submatrix_id_id, weightedDickeMatrix_diagonal w hw]

/-- The two-level number operator `|1⟩⟨1|`. -/
noncomputable def qubitNumber : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun b => if b = 1 then 1 else 0

theorem qubitNumber_eq : qubitNumber = (1 / 2 : ℂ) • (1 - pauliZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [qubitNumber, pauliZ, Matrix.one_apply]

private theorem embedSite_diagonal {q : ℕ} (p : Fin q) (d : Fin 2 → ℂ) :
    embedSite p (Matrix.diagonal d) = Matrix.diagonal (fun x : SpinConfig 2 q => d (x p)) := by
  ext x y
  have hxy : ((∀ j, j ≠ p → x j = y j) ∧ x p = y p) ↔ x = y := by
    constructor
    · rintro ⟨hout, hp⟩
      funext j
      by_cases hj : j = p
      · simpa only [hj] using hp
      · exact hout j hj
    · rintro rfl
      exact ⟨fun _ _ => rfl, rfl⟩
  simp only [embedSite, localMatrix, Matrix.of_apply, Matrix.diagonal_apply, Finset.mem_singleton,
    ← ite_and, hxy]

/-- Insert a single-qubit operator on a physical auxiliary chain. -/
noncomputable def physicalQubitOperator {q : ℕ} (p : Fin q) :
    Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ where
  toFun M := Matrix.reindex (spinBasis 2 q) (spinBasis 2 q) (embedSite p M)
  map_add' A B := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, embedSite, localMatrix, Matrix.of_apply,
      Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c A := by
    ext i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, embedSite, localMatrix, Matrix.of_apply,
      RingHom.id_apply, Matrix.smul_apply]
    split_ifs <;> simp

theorem physicalQubitOperator_one {q : ℕ} (p : Fin q) :
    physicalQubitOperator p 1 = 1 := by
  have h : embedSite p (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
    simpa only [Matrix.diagonal_one] using embedSite_diagonal p (fun _ => (1 : ℂ))
  change Matrix.reindex (spinBasis 2 q) (spinBasis 2 q) (embedSite p 1) = 1
  simp [h]

theorem physicalQubitOperator_adjoint {q : ℕ} (p : Fin q) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    physicalQubitOperator p Aᴴ = (physicalQubitOperator p A)ᴴ := by
  ext i j
  let e := (spinBasis 2 q).symm
  have hs : (∀ k ∉ ({p} : Finset (Fin q)), e i k = e j k) ↔
      ∀ k ∉ ({p} : Finset (Fin q)), e j k = e i k :=
    ⟨fun h k hk => (h k hk).symm, fun h k hk => (h k hk).symm⟩
  simp only [physicalQubitOperator, LinearMap.coe_mk, AddHom.coe_mk, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.conjTranspose_apply, embedSite, localMatrix, Matrix.of_apply]
  change (if ∀ k ∉ ({p} : Finset (Fin q)), e i k = e j k then star (A (e j p) (e i p)) else 0) =
    star (if ∀ k ∉ ({p} : Finset (Fin q)), e j k = e i k then A (e j p) (e i p) else 0)
  by_cases h : ∀ k ∉ ({p} : Finset (Fin q)), e i k = e j k
  · rw [ite_eq_left h, ite_eq_left (hs.mp h)]
  · rw [ite_eq_right h, ite_eq_right (h ∘ hs.mpr), star_zero]

/-- Number operator on a specified physical auxiliary qubit. -/
noncomputable def physicalAuxNumber {q : ℕ} (p : Fin q) : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ :=
  physicalQubitOperator p qubitNumber

theorem physicalAuxNumber_subsets {q : ℕ} (p : Fin q) :
    physicalAuxNumber p =
      Matrix.reindex (occupationBasis q) (occupationBasis q)
        (Matrix.diagonal fun s : Finset (Fin q) => ((if p ∈ s then (1 : ℝ) else 0) : ℂ)) := by
  change Matrix.reindex (spinBasis 2 q) (spinBasis 2 q) (embedSite p qubitNumber) = _
  rw [qubitNumber, embedSite_diagonal]
  simp only [Matrix.reindex_apply, Matrix.submatrix_diagonal_equiv]
  congr 1
  funext i
  change (if (spinBasis 2 q).symm i p = 1 then (1 : ℂ) else 0) =
    ((if p ∈ occupationSupport ((spinBasis 2 q).symm i) then (1 : ℝ) else 0) : ℂ)
  simp [occupationSupport, apply_ite]

/-- The physical number operator is diagonal in the weighted occupation code. -/
theorem W_aux_number_compression {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j) (p : Fin q) :
    compress (W_aux w hw) (physicalAuxNumber p) =
      Matrix.diagonal (fun k => (occupationExpectation w (fun s => if p ∈ s then 1 else 0) k : ℂ)) := by
  rw [physicalAuxNumber_subsets]
  simpa only [apply_ite, Complex.ofReal_zero] using
    W_aux_diagonal_compression w hw (fun s => if p ∈ s then 1 else 0)

/-- The elementary symmetric polynomial after omitting a specified site. -/
noncomputable def elemSymmOff {q : ℕ} (w : Fin q → ℝ) (p : Fin q) (k : ℕ) : ℝ :=
  ∑ s ∈ (Finset.univ.erase p).powersetCard k, ∏ j ∈ s, w j

private theorem occupiedSubsets_image {q : ℕ} (p : Fin q) (k : ℕ) :
    (Finset.univ.powersetCard (k + 1)).filter (fun s : Finset (Fin q) => p ∈ s) =
      ((Finset.univ.erase p).powersetCard k).image (insert p) := by
  ext s
  constructor
  · intro hs
    obtain ⟨hsCard, hp⟩ := Finset.mem_filter.mp hs
    refine Finset.mem_image.mpr ⟨s.erase p, Finset.mem_powersetCard.mpr ⟨?_, ?_⟩,
      Finset.insert_erase hp⟩
    · intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
    · rw [Finset.card_erase_of_mem hp, (Finset.mem_powersetCard.mp hsCard).2, Nat.add_sub_cancel]
  · intro hs
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
    have h := Finset.mem_powersetCard.mp ht
    have hp : p ∉ t := fun hp => Finset.notMem_erase p _ (h.1 hp)
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hp, h.2]⟩,
        Finset.mem_insert_self _ _⟩

theorem occupationExpectation_number_succ {q : ℕ} (w : Fin q → ℝ)
    (p : Fin q) (k : Fin (q + 1)) (l : ℕ) (hk : k.val = l + 1) :
    occupationExpectation w (fun s => if p ∈ s then 1 else 0) k =
      w p * elemSymmOff w p l / elemSymm q w k.val := by
  have hoff (s : Finset (Fin q)) (hs : s ∈ (Finset.univ.erase p).powersetCard l) :
      p ∉ s := fun hp => Finset.notMem_erase p _ ((Finset.mem_powersetCard.mp hs).1 hp)
  unfold occupationExpectation
  simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter, hk]
  rw [occupiedSubsets_image, Finset.sum_image]
  · unfold elemSymmOff
    rw [Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun s hs => Finset.prod_insert (hoff s hs)
  · intro s hs t ht heq
    exact (Finset.erase_insert (hoff s hs)).symm.trans
      ((congrArg (fun u : Finset (Fin q) => u.erase p) heq).trans (Finset.erase_insert (hoff t ht)))

theorem occupationExpectation_number_zero {q : ℕ} (w : Fin q → ℝ)
    (p : Fin q) (k : Fin (q + 1)) (hk : k.val = 0) :
    occupationExpectation w (fun s => if p ∈ s then 1 else 0) k = 0 := by
  simp [occupationExpectation, hk]

/-- The auxiliary lowering matrix as the exact compression of the physical lowering operator. -/
noncomputable def auxLadderF {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j) (p : Fin q) :
    Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ :=
  compress (W_aux w hw) (physicalQubitOperator p σMinus)

private noncomputable def subsetLowering {q : ℕ} (p : Fin q) :
    Matrix (Finset (Fin q)) (Finset (Fin q)) ℂ :=
  Matrix.of fun s t => if p ∈ t then if s = t.erase p then 1 else 0 else 0

private theorem physicalLowering_subsets {q : ℕ} (p : Fin q) :
    physicalQubitOperator p σMinus =
      Matrix.reindex (occupationBasis q) (occupationBasis q) (subsetLowering p) := by
  have hminus (b c : Fin 2) : σMinus b c = if b = 0 ∧ c = 1 then 1 else 0 := by
    fin_cases b <;> fin_cases c <;> simp [σMinus]
  have hsub : (embedSite p σMinus).submatrix (occupationEquiv q).symm (occupationEquiv q).symm =
      subsetLowering p := by
    ext s t
    have hbit (j : Fin q) :
        (occupationEquiv q).symm s j = (occupationEquiv q).symm t j ↔ (j ∈ s ↔ j ∈ t) := by
      change ((if j ∈ s then 1 else 0 : Fin 2) = (if j ∈ t then 1 else 0)) ↔ _
      by_cases hs : j ∈ s <;> by_cases ht : j ∈ t <;> simp [hs, ht]
    have hzero : (occupationEquiv q).symm s p = 0 ↔ p ∉ s := by
      change ((if p ∈ s then 1 else 0 : Fin 2) = 0) ↔ _
      by_cases h : p ∈ s <;> simp [h]
    have hone : (occupationEquiv q).symm t p = 1 ↔ p ∈ t := by
      change ((if p ∈ t then 1 else 0 : Fin 2) = 1) ↔ _
      by_cases h : p ∈ t <;> simp [h]
    have hcond : ((∀ j, j ≠ p → (j ∈ s ↔ j ∈ t)) ∧ p ∉ s ∧ p ∈ t) ↔
        (p ∈ t ∧ s = t.erase p) := by
      constructor
      · rintro ⟨hout, hs, ht⟩
        refine ⟨ht, ?_⟩
        ext j
        by_cases hj : j = p
        · subst j
          simp [hs]
        · rw [Finset.mem_erase, and_iff_right hj]
          exact hout j hj
      · rintro ⟨ht, rfl⟩
        refine ⟨fun j hj => ?_, Finset.notMem_erase _ _, ht⟩
        simp [Finset.mem_erase, hj]
    simp only [Matrix.submatrix_apply, embedSite, localMatrix, Matrix.of_apply, subsetLowering,
      hminus, Finset.mem_singleton, hbit, hzero, hone, ← ite_and, hcond]
  rw [← hsub]
  change Matrix.reindex (spinBasis 2 q) (spinBasis 2 q) (embedSite p σMinus) = _
  simp [Matrix.reindex_apply, Matrix.submatrix_submatrix, occupationBasis, Function.comp_def]

/-- Every entry of the compressed lowering operator, including the zero
entries away from its superdiagonal. -/
theorem auxLadderF_entry {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (p : Fin q) (i j : Fin (q + 1)) :
    auxLadderF w hw p i j = if j.val = i.val + 1 then
      ((Real.sqrt (w p) * elemSymmOff w p i.val /
        (Real.sqrt (elemSymm q w i.val) * Real.sqrt (elemSymm q w j.val)) : ℝ) : ℂ)
      else 0 := by
  unfold auxLadderF
  rw [physicalLowering_subsets]
  let e := (occupationBasis q).symm
  change (((weightedDickeMatrix w).submatrix e id)ᴴ *
    (subsetLowering p).submatrix e e * (weightedDickeMatrix w).submatrix e id) i j = _
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e,
    Matrix.submatrix_mul_equiv _ _ _ e, Matrix.submatrix_id_id, Matrix.mul_apply]
  have hrow (t : Finset (Fin q)) : ((weightedDickeMatrix w)ᴴ * subsetLowering p) i t =
      if p ∈ t then star (weightedDickeEntry w (t.erase p) i) else 0 := by
    rw [Matrix.mul_apply]
    by_cases ht : p ∈ t
    · simp [subsetLowering, weightedDickeMatrix, ht, mul_ite]
    · simp [subsetLowering, ht]
  simp only [hrow, ite_mul, zero_mul]
  simp only [weightedDickeMatrix, Matrix.of_apply]
  by_cases hij : j.val = i.val + 1
  · rw [ite_eq_left hij]
    let c := Real.sqrt (w p) /
      (Real.sqrt (elemSymm q w i.val) * Real.sqrt (elemSymm q w j.val))
    have hsum : (∑ t : Finset (Fin q), if p ∈ t then
          star (weightedDickeEntry w (t.erase p) i) * weightedDickeEntry w t j else 0) =
        ∑ t : Finset (Fin q), if t.card = j.val ∧ p ∈ t then
          Complex.ofRealHom ((∏ x ∈ t.erase p, w x) * c) else 0 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hp : p ∈ t
      · by_cases ht : t.card = j.val
        · have hi : (t.erase p).card = i.val := by
            rw [Finset.card_erase_of_mem hp, ht, hij, Nat.add_sub_cancel]
          simp only [hp, ht, hi, weightedDickeEntry, ite_true, and_self, Complex.star_def,
            Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofRealHom_eq_coe]
          congr 1
          let r := ∏ x ∈ t.erase p, w x
          have hr : 0 ≤ r := Finset.prod_nonneg fun x _ => (hw x).le
          have he : (∏ x ∈ t, w x) = w p * r := (Finset.mul_prod_erase t w hp).symm
          rw [he, Real.sqrt_mul (hw p).le]
          calc
            _ = (Real.sqrt r * Real.sqrt r) * c := by dsimp only [c]; ring
            _ = _ := by rw [Real.mul_self_sqrt hr]
        · simp [hp, ht, weightedDickeEntry]
      · simp [hp]
    have hfilter : Finset.univ.filter (fun t : Finset (Fin q) => t.card = j.val ∧ p ∈ t) =
        (Finset.univ.powersetCard (i.val + 1)).filter (fun t => p ∈ t) := by
      ext t
      simp [Finset.mem_powersetCard, hij]
    rw [hsum, ← Finset.sum_filter, hfilter, occupiedSubsets_image, Finset.sum_image]
    · simp only [← map_sum Complex.ofRealHom]
      have hnot (s : Finset (Fin q)) (hs : s ∈ (Finset.univ.erase p).powersetCard i.val) :
          p ∉ s := fun hp => Finset.notMem_erase p _ ((Finset.mem_powersetCard.mp hs).1 hp)
      have hinner : (∑ s ∈ (Finset.univ.erase p).powersetCard i.val,
           (∏ x ∈ (insert p s).erase p, w x) * c) = elemSymmOff w p i.val * c := by
        rw [elemSymmOff, Finset.sum_mul]
        exact Finset.sum_congr rfl fun s hs => by rw [Finset.erase_insert (hnot s hs)]
      rw [hinner, Complex.ofRealHom_eq_coe]
      congr 1
      dsimp only [c]
      ring
    · intro s hs t ht heq
      have hs' : p ∉ s := fun hp => Finset.notMem_erase p _ ((Finset.mem_powersetCard.mp hs).1 hp)
      have ht' : p ∉ t := fun hp => Finset.notMem_erase p _ ((Finset.mem_powersetCard.mp ht).1 hp)
      exact (Finset.erase_insert hs').symm.trans
        ((congrArg (fun u : Finset (Fin q) => u.erase p) heq).trans (Finset.erase_insert ht'))
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hp : p ∈ t
    · by_cases ht : t.card = j.val
      · have hi : (t.erase p).card ≠ i.val := by
          intro h
          exact hij (ht.symm.trans ((Finset.card_erase_add_one hp).symm.trans (congrArg (· + 1) h)))
        have hz : weightedDickeEntry w (t.erase p) i = 0 := ite_eq_right hi
        rw [ite_eq_left hp, hz, star_zero, zero_mul]
      · simp [hp, ht, weightedDickeEntry]
    · simp [hp]

private theorem elemSymmOff_eq_of_weight_eq {q : ℕ} (w : Fin q → ℝ) (p p' : Fin q)
    (hp : w p = w p') (k : ℕ) :
    elemSymmOff w p k = elemSymmOff w p' k := by
  let e := (Equiv.swap p p').toEmbedding
  have he : (Finset.univ.erase p).map e = Finset.univ.erase p' := by
    rw [Finset.map_erase, show Finset.univ.map e = Finset.univ from Finset.map_univ_equiv _]
    change Finset.univ.erase (Equiv.swap p p' p) = Finset.univ.erase p'
    rw [Equiv.swap_apply_left]
  unfold elemSymmOff
  rw [← he, Finset.powersetCard_map, Finset.sum_map]
  refine Finset.sum_congr rfl fun s _ => ?_
  change (∏ j ∈ s, w j) = ∏ j ∈ s.map e, w j
  rw [Finset.prod_map]
  refine Finset.prod_congr rfl fun j _ => ?_
  change w j = w (Equiv.swap p p' j)
  by_cases hj : j = p
  · rw [hj, Equiv.swap_apply_left, hp]
  · by_cases hj' : j = p'
    · rw [hj', Equiv.swap_apply_right, hp]
    · rw [Equiv.swap_apply_of_ne_of_ne hj hj']

/-- In particular, two unit-weight endpoints have the same compressed lowering matrix. -/
theorem auxLadderF_eq_of_weight_eq {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    {p p' : Fin q} (hp : w p = w p') :
    auxLadderF w hw p = auxLadderF w hw p' := by
  ext i j
  rw [auxLadderF_entry, auxLadderF_entry, elemSymmOff_eq_of_weight_eq w p p' hp, hp]

/-- The auxiliary diagonal term of the site square. It vanishes on the vacuum. -/
noncomputable def auxLadderSquareDiag {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (p : Fin q) (k : Fin (q + 1)) : ℝ :=
  if 0 < k.val then Complex.normSq (auxLadderF w hw p ⟨k.val - 1, by omega⟩ k) else 0

theorem auxLadderF_square_eq {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j) (p : Fin q) :
    (auxLadderF w hw p)ᴴ * auxLadderF w hw p =
      Matrix.diagonal (fun k => (auxLadderSquareDiag w hw p k : ℂ)) := by
  let F := auxLadderF w hw p
  have hzero (r c : Fin (q + 1)) (h : c.val ≠ r.val + 1) : F r c = 0 := by
    change auxLadderF w hw p r c = 0
    rw [auxLadderF_entry, ite_eq_right h]
  ext i j
  change (Fᴴ * F) i j = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    by_cases hi : 0 < i.val
    · let r : Fin (q + 1) := ⟨i.val - 1, by omega⟩
      rw [Finset.sum_eq_single r]
      · simp only [auxLadderSquareDiag, hi, ite_true]
        exact (Complex.normSq_eq_conj_mul_self (z := F r i)).symm
      · intro k _ hkr
        have hne : i.val ≠ k.val + 1 := fun hv => hkr (Fin.ext (by dsimp only [r]; omega))
        simp [hzero k i hne]
      · simp
    · simp only [auxLadderSquareDiag, hi, ite_false, Complex.ofReal_zero]
      exact Finset.sum_eq_zero fun k _ => by simp [hzero k i (by omega)]
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hi : i.val = k.val + 1
    · have hne : j.val ≠ k.val + 1 := fun hj => hij (Fin.ext (hi.trans hj.symm))
      simp [hzero k j hne]
    · simp [hzero k i hi]

end QMA1D
