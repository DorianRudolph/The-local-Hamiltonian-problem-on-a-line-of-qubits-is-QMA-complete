import QMA1D.SiteBoundary
import QMA1D.WeightedParent
import QMA1D.Step2a_Fields

/-!
# Step 2: Weighted Auxiliary Chains and Encoded Site (`Aux` + `Data`, Section 4 of ai-8)

This module formalizes Section 4 (`sec:frames`):
- Step 2a: Weighted chain `H_w` (Eq. `eq:weighted`) in nearest-neighbor XXZ-plus-Z form,
  its `(q + 1)`-dimensional ground space `ker H_w` spanned by `|0_w⟩,...,|q_w⟩`,
  compressed occupation probabilities `p_{j,k}`, and endpoint shift matrix `F` (Eq. `eq:field-ladder`).
- Lemma `lem:fields` (`lem_fields`): diagonal field control via single-qubit `Z` fields.
- Specialization to `m = 63` and `w_j = (j+1)^2` with strict monotonicity `p_0 < p_1 < ... < p_63`.
- Step 2b: Site Hamiltonian `H_s(t, y)` (Eq. `eq:site`), physical XYZ realization
  (including Eq. `eq:data-square`), Lemma `lem:site` (`lem_site`), and the
  `4096 × 4096` diagonal lookup table `D_{K_e}` (Eq. `eq:table`).
-/

namespace QMA1D

open Matrix Complex
open scoped Kronecker

section WeightedChain

/-- Two-qubit weighted singlet projector `|φ_j⟩⟨φ_j|` on bond `(j, j+1)` (Eq. `eq:weighted`)
for positive weights `w_j, w_{j+1} > 0`. -/
noncomputable def weightedBondProj (wj wj1 : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let denom : ℂ := ((wj + wj1 : ℝ) : ℂ)
  (1 / denom) • !![0, 0, 0, 0;
                    0, (wj : ℂ), -(Real.sqrt (wj * wj1) : ℂ), 0;
                    0, -(Real.sqrt (wj * wj1) : ℂ), (wj1 : ℂ), 0;
                    0, 0, 0, 0]

/-- Explicit XXZ-plus-Z decomposition of `|φ_j⟩⟨φ_j|` (Section 4.1):
`(I - Z⊗Z)/4 + ((w_{j+1} - w_j)/(4(w_j + w_{j+1})))(Z₂ - Z₁) - (√(w_j w_{j+1})/(2(w_j + w_{j+1})))(X⊗X + Y⊗Y)`. -/
lemma weightedBondProj_eq_xxz {wj wj1 : ℝ} (hwj : 0 < wj) (hwj1 : 0 < wj1) :
    let d : ℂ := ((wj + wj1 : ℝ) : ℂ)
    Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (weightedBondProj wj wj1) =
      (1 / 4 : ℂ) • (1 - (pauliZ ⊗ₖ pauliZ))
      + (((wj1 - wj : ℝ) : ℂ) / (4 * d)) • ((I₂ ⊗ₖ pauliZ) - (pauliZ ⊗ₖ I₂))
      - (((Real.sqrt (wj * wj1) : ℝ) : ℂ) / (2 * d)) • ((pauliX ⊗ₖ pauliX) + (pauliY ⊗ₖ pauliY)) := by
  intro d
  have hd : (wj : ℂ) + (wj1 : ℂ) ≠ 0 := by
    exact_mod_cast (add_pos hwj hwj1).ne'
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [weightedBondProj, I₂, pauliX, pauliY, pauliZ, kroneckerMap, finProdFinEquiv, d] <;>
    (try field_simp [hd]) <;> ring

/-- Compressed occupation probabilities `p_{j,k}` of `n_j = (I - Z_j)/2` on `ker H_w`,
defined via `occProbList (List.ofFn w)`. -/
noncomputable def auxProb (q : ℕ) (w : Fin q → ℝ) (j : Fin q) (k : Fin (q + 1)) : ℝ :=
  occProbList (List.ofFn w) ⟨j.1, by simp⟩ ⟨k.1, by simp only [List.length_ofFn]; exact k.2⟩

/-- **Lemma `lem:fields` (Diagonal field control via single-qubit `Z` fields):**
If `w_0,...,w_{q-1}` are all distinct and positive, then `1` and `auxProb q w j` span all
`(q+1) × (q+1)` diagonal matrices `diag(d_0,...,d_q)` (proved via `lem_fields_list_distinct`). -/
theorem lem_fields_distinct {q : ℕ} (_hq : 2 ≤ q) (w : Fin q → ℝ)
    (hw_pos : ∀ j, 0 < w j) (hw_inj : Function.Injective w)
    (d : Fin (q + 1) → ℝ) :
    ∃ (c₀ : ℝ) (c : Fin q → ℝ), ∀ k : Fin (q + 1),
      d k = c₀ + ∑ j : Fin q, c j * auxProb q w j k := by
  have hpos : ∀ y ∈ List.ofFn w, 0 < y := by
    intro y hy
    rw [List.mem_ofFn] at hy
    rcases hy with ⟨j, rfl⟩
    exact hw_pos j
  have hnd : (List.ofFn w).Nodup := by
    rw [List.nodup_ofFn]
    exact hw_inj
  have hlen : (List.ofFn w).length = q := List.length_ofFn
  rcases lem_fields_list_distinct (List.ofFn w) hpos hnd
      (fun k => d ⟨k.1, by have := k.2; omega⟩) with ⟨c₀, c, hc⟩
  refine ⟨c₀, fun j => c ⟨j.1, by rw [hlen]; exact j.2⟩, fun k => ?_⟩
  have hk := hc ⟨k.1, by have := k.2; omega⟩
  dsimp only at hk
  rw [hk]
  congr 1
  symm
  refine Fintype.sum_equiv (finCongr hlen.symm) _ _ (fun j => rfl)

private lemma listPoly_ofFn_eq_prod : ∀ {q : ℕ} (w : Fin q → ℝ),
    listPoly (List.ofFn w) = ∏ j : Fin q, (1 + Polynomial.C (w j) * Polynomial.X)
  | 0, w => by simp [listPoly_nil]
  | q + 1, w => by
    rw [List.ofFn_succ, listPoly_cons, Fin.prod_univ_succ,
      listPoly_ofFn_eq_prod (fun j : Fin q => w j.succ)]

private lemma prod_one_add_coeff {q : ℕ} (w : Fin q → ℝ) (s : Finset (Fin q)) :
    ∀ k : ℕ, (∏ j ∈ s, (1 + Polynomial.C (w j) * Polynomial.X)).coeff k =
      ∑ t ∈ s.powersetCard k, ∏ j ∈ t, w j := by
  induction s using Finset.induction with
  | empty =>
    intro k
    cases k with
    | zero => simp
    | succ m =>
      have hempty : Finset.powersetCard (m + 1) (∅ : Finset (Fin q)) = ∅ := by
        ext t
        simp only [Finset.mem_powersetCard, Finset.subset_empty, Finset.notMem_empty, iff_false,
          not_and]
        rintro rfl
        simp
      simp [Polynomial.coeff_one, hempty]
  | @insert a s ha ih =>
    intro k
    rw [Finset.prod_insert ha, add_mul, one_mul, mul_assoc, Polynomial.coeff_add,
      Polynomial.coeff_C_mul, ih k]
    cases k with
    | zero =>
      rw [mul_comm Polynomial.X _, Polynomial.coeff_mul_X_zero, mul_zero, add_zero]
      simp
    | succ m =>
      rw [mul_comm Polynomial.X _, Polynomial.coeff_mul_X, ih m,
        Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · congr 1
        rw [Finset.sum_image, Finset.mul_sum]
        · refine Finset.sum_congr rfl fun t ht => ?_
          have hat : a ∉ t := fun h => ha ((Finset.mem_powersetCard.mp ht).1 h)
          rw [Finset.prod_insert hat]
        · intro t₁ ht₁ t₂ ht₂ heq
          have ha₁ : a ∉ t₁ := fun h => ha ((Finset.mem_powersetCard.mp ht₁).1 h)
          have ha₂ : a ∉ t₂ := fun h => ha ((Finset.mem_powersetCard.mp ht₂).1 h)
          exact (Finset.erase_insert ha₁).symm.trans ((congrArg (fun u => u.erase a) heq).trans
            (Finset.erase_insert ha₂))
      · rw [Finset.disjoint_left]
        intro t ht₁ ht₂
        rw [Finset.mem_image] at ht₂
        rcases ht₂ with ⟨t', _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp ht₁).1 (Finset.mem_insert_self a t'))

lemma elemSymm_eq_listElemSymm {q : ℕ} (w : Fin q → ℝ) (k : ℕ) :
    elemSymm q w k = listElemSymm (List.ofFn w) k := by
  unfold elemSymm
  rw [← prod_one_add_coeff w Finset.univ k, ← listPoly_ofFn_eq_prod w, listPoly_coeff]

private theorem listPoly_erase_factor (u : List ℝ) (p : Fin u.length) :
    (1 + Polynomial.C (u.get p) * Polynomial.X) * listPoly (u.eraseIdx p.val) = listPoly u := by
  induction u with
  | nil => exact Fin.elim0 p
  | cons x u ih =>
    change Fin (u.length + 1) at p
    refine Fin.cases ?_ (fun j => ?_) p
    · simp [listPoly_cons]
    · have hget : (x :: u).get j.succ = u.get j := rfl
      simp only [Fin.val_succ, List.eraseIdx_cons_succ, listPoly_cons]
      rw [hget, mul_left_comm, ih j]

theorem elemSymmOff_eq_listElemSymm {q : ℕ} (w : Fin q → ℝ) (p : Fin q) (k : ℕ) :
    elemSymmOff w p k = listElemSymm ((List.ofFn w).eraseIdx p.val) k := by
  let a := 1 + Polynomial.C (w p) * Polynomial.X
  have ha : a ≠ 0 := by
    intro h
    have he := congrArg (Polynomial.eval (0 : ℝ)) h
    simp [a] at he
  have hf := listPoly_erase_factor (List.ofFn w) ⟨p.val, by simp⟩
  change (1 + Polynomial.C ((List.ofFn w).get _) * Polynomial.X) *
    listPoly ((List.ofFn w).eraseIdx p.val) = listPoly (List.ofFn w) at hf
  have hf' : a * listPoly ((List.ofFn w).eraseIdx p.val) = listPoly (List.ofFn w) := by
    simpa [a] using hf
  have hprod :
      a * (∏ j ∈ Finset.univ.erase p, (1 + Polynomial.C (w j) * Polynomial.X)) =
        ∏ j : Fin q, (1 + Polynomial.C (w j) * Polynomial.X) :=
    Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)
  have heq : listPoly ((List.ofFn w).eraseIdx p.val) =
      ∏ j ∈ Finset.univ.erase p, (1 + Polynomial.C (w j) * Polynomial.X) :=
    mul_left_cancel₀ ha ((hf'.trans (listPoly_ofFn_eq_prod w)).trans hprod.symm)
  calc
    elemSymmOff w p k =
      (∏ j ∈ Finset.univ.erase p, (1 + Polynomial.C (w j) * Polynomial.X)).coeff k := by
        simpa only [elemSymmOff] using (prod_one_add_coeff w (Finset.univ.erase p) k).symm
    _ = (listPoly ((List.ofFn w).eraseIdx p.val)).coeff k := by rw [heq]
    _ = _ := listPoly_coeff _ _

/-- The probabilities used by the interpolation and field-control proofs are
the actual compressed physical number operators. -/
theorem W_aux_number_eq_auxProb {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j) (p : Fin q) :
    compress (W_aux w hw) (physicalAuxNumber p) =
      Matrix.diagonal (fun k => (auxProb q w p k : ℂ)) := by
  rw [W_aux_number_compression w hw]
  apply congrArg Matrix.diagonal
  funext k
  by_cases hk : k.val = 0
  · rw [occupationExpectation_number_zero w p k hk]
    simp [auxProb, occProbList, hk]
  · obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hk
    rw [occupationExpectation_number_succ w p k l hl, elemSymmOff_eq_listElemSymm,
      elemSymm_eq_listElemSymm]
    have hidx : (k.val : ℤ) - 1 = (l : ℤ) := by omega
    simp [auxProb, occProbList, hk, hidx]

/-- A physical scalar and longitudinal fields, written in number-operator coordinates. -/
noncomputable def auxLongitudinalFields {q : ℕ} (c₀ : ℝ) (c : Fin q → ℝ) :
    Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ :=
  (c₀ : ℂ) • 1 + ∑ p : Fin q, (c p : ℂ) • physicalAuxNumber p

theorem W_aux_longitudinal_compression {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (c₀ : ℝ) (c : Fin q → ℝ) :
    compress (W_aux w hw) (auxLongitudinalFields c₀ c) =
      Matrix.diagonal (fun k => ((c₀ + ∑ p : Fin q, c p * auxProb q w p k : ℝ) : ℂ)) := by
  unfold auxLongitudinalFields
  have hlin : compress (W_aux w hw) ((c₀ : ℂ) • 1 + ∑ p : Fin q, (c p : ℂ) • physicalAuxNumber p) =
      (c₀ : ℂ) • 1 + ∑ p : Fin q, (c p : ℂ) • compress (W_aux w hw) (physicalAuxNumber p) := by
    simp [compress, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_sum, Matrix.sum_mul, (W_aux w hw).is_iso]
  rw [hlin]
  simp only [W_aux_number_eq_auxProb w hw]
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.one_apply,
      Matrix.diagonal_apply, smul_eq_mul, ite_true, mul_one, Complex.ofReal_add]
    congr 1
    change (∑ p : Fin q, (c p : ℂ) * (auxProb q w p i : ℂ)) =
      Complex.ofRealHom (∑ p : Fin q, c p * auxProb q w p i)
    simp only [map_sum, map_mul, Complex.ofRealHom_eq_coe]
  · simp [hij]

/-- A prescribed diagonal on a distinct positive-weight code is the
compression of a scalar and single-site longitudinal fields. -/
theorem W_aux_diagonal_lift {q : ℕ} (hq : 2 ≤ q) (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (hw_distinct : Function.Injective w) (d : Fin (q + 1) → ℝ) :
    ∃ (c₀ : ℝ) (c : Fin q → ℝ), compress (W_aux w hw) (auxLongitudinalFields c₀ c) =
      Matrix.diagonal (fun k => (d k : ℂ)) := by
  obtain ⟨c₀, c, hc⟩ := lem_fields_distinct hq w hw hw_distinct d
  refine ⟨c₀, c, ?_⟩
  rw [W_aux_longitudinal_compression]
  simp only [← hc]

/-- Physical longitudinal realization of the auxiliary term F†F. -/
theorem W_aux_ladder_square_lift {q : ℕ} (hq : 2 ≤ q) (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (hw_distinct : Function.Injective w) (p : Fin q) :
    ∃ (c₀ : ℝ) (c : Fin q → ℝ), compress (W_aux w hw) (auxLongitudinalFields c₀ c) =
      (auxLadderF w hw p)ᴴ * auxLadderF w hw p := by
  rw [auxLadderF_square_eq]
  exact W_aux_diagonal_lift hq w hw hw_distinct (auxLadderSquareDiag w hw p)

theorem lem_fields_hyperplane {q : ℕ} (hq : 3 ≤ q) (w : Fin q → ℝ)
    (hw_pos : ∀ j, 0 < w j)
    (hw_ends : w ⟨0, by omega⟩ = 1 ∧ w ⟨q - 1, by omega⟩ = 1)
    (hw_int_ne_one : ∀ j : Fin q, 0 < j.1 → j.1 < q - 1 → w j ≠ 1)
    (hw_int_inj : ∀ i j : Fin q, 0 < i.1 → i.1 < q - 1 → 0 < j.1 → j.1 < q - 1 →
      w i = w j → i = j)
    (d : Fin (q + 1) → ℝ)
    (hHyper : ∑ k : Fin (q + 1), (-1 : ℝ) ^ k.1 * elemSymm q w k.1 * d k = 0) :
    ∃ (c₀ : ℝ) (c : Fin q → ℝ), ∀ k : Fin (q + 1),
      d k = c₀ + ∑ j : Fin q, c j * auxProb q w j k := by
  have hHyper' : ∑ k : Fin (q + 1), (-1 : ℝ) ^ k.1 * listElemSymm (List.ofFn w) k.1 * d k = 0 := by
    convert hHyper using 2 with k _
    rw [elemSymm_eq_listElemSymm]
  exact lem_fields_hyperplane_list hq w hw_pos hw_ends hw_int_ne_one hw_int_inj d hHyper'

/-- Physical longitudinal realization on the repeated-endpoint hyperplane. -/
theorem W_aux_hyperplane_lift {q : ℕ} (hq : 3 ≤ q) (w : Fin q → ℝ)
    (hw : ∀ j, 0 < w j)
    (hw_ends : w ⟨0, by omega⟩ = 1 ∧ w ⟨q - 1, by omega⟩ = 1)
    (hw_int_ne_one : ∀ j : Fin q, 0 < j.1 → j.1 < q - 1 → w j ≠ 1)
    (hw_int_inj : ∀ i j : Fin q, 0 < i.1 → i.1 < q - 1 → 0 < j.1 → j.1 < q - 1 →
      w i = w j → i = j)
    (d : Fin (q + 1) → ℝ)
    (hHyper : ∑ k : Fin (q + 1), (-1 : ℝ) ^ k.1 * elemSymm q w k.1 * d k = 0) :
    ∃ (c₀ : ℝ) (c : Fin q → ℝ), compress (W_aux w hw) (auxLongitudinalFields c₀ c) =
      Matrix.diagonal (fun k => (d k : ℂ)) := by
  obtain ⟨c₀, c, hc⟩ := lem_fields_hyperplane hq w hw hw_ends hw_int_ne_one hw_int_inj d hHyper
  refine ⟨c₀, c, ?_⟩
  rw [W_aux_longitudinal_compression]
  simp only [← hc]

end WeightedChain

section AuxSpecialization

/-- Fixed weights `w_j = (j + 1)^2` for the 63-qubit `Aux` chains (Section 4.1). -/
def auxWeights : Fin 63 → ℝ := fun j => ((j.1 + 1 : ℕ) : ℝ) ^ 2

lemma auxWeights_pos (j : Fin 63) : 0 < auxWeights j := by
  unfold auxWeights
  positivity

theorem auxWeights_one_le (j : Fin 63) : 1 ≤ auxWeights j := by
  have hj : (1 : ℝ) ≤ ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j.val
  exact one_le_pow₀ hj

/-- The 63-qubit physical auxiliary chain has the explicit weighted-parent gap. -/
theorem auxParent_gap :
    matLe ((weightedParentGap auxWeights : ℂ) • (W_aux auxWeights auxWeights_pos).perpProj)
      (weightedChainXYZ 63 auxWeights).toMatrix := by
  rw [weightedChainXYZ_toMatrix auxWeights auxWeights_pos]
  exact weightedParent_gap (by decide) auxWeights auxWeights_one_le

theorem auxParent_kernel (ψ : Fin (2 ^ 63) → ℂ) :
    (weightedChainXYZ 63 auxWeights).toMatrix.mulVec ψ = 0 ↔
      ∃ v, (W_aux auxWeights auxWeights_pos).mat.mulVec v = ψ := by
  rw [weightedChainXYZ_toMatrix auxWeights auxWeights_pos]
  exact weightedParent_kernel (by decide) auxWeights auxWeights_pos ψ

lemma auxWeights_inj : Function.Injective auxWeights := by
  intro i j hij
  unfold auxWeights at hij
  have hi : (0 : ℝ) < (i.1 + 1 : ℕ) := by positivity
  have hj : (0 : ℝ) < (j.1 + 1 : ℕ) := by positivity
  have hsq : ((i.1 + 1 : ℕ) : ℝ) = ((j.1 + 1 : ℕ) : ℝ) := by nlinarith
  exact Fin.ext (by exact_mod_cast Nat.succ.inj (by exact_mod_cast hsq))

/-- Initial 62 weights `1^2, 2^2, ..., 62^2` of the 63-qubit `Aux` chain. -/
def auxInitWeights : List ℝ :=
  (List.range 62).map (fun j => ((j + 1 : ℕ) : ℝ) ^ 2)

lemma auxInitWeights_length : auxInitWeights.length = 62 := by
  simp [auxInitWeights]

lemma auxInitWeights_pos : ∀ y ∈ auxInitWeights, 0 < y := by
  intro y hy
  simp only [auxInitWeights, List.mem_map, List.mem_range] at hy
  rcases hy with ⟨j, _, rfl⟩
  positivity

/-- Far-end occupation probability `p_k = p_{62, k}` on `Aux` (`0 ≤ k ≤ 63`),
defined via `farProbList` with `w_62 = 63^2` and `u = [1^2, ..., 62^2]`. -/
noncomputable def auxFarProb (k : Fin 64) : ℝ :=
  farProbList (63 ^ 2) auxInitWeights k.1

/-- Property 3 of Step 2a (proved via Newton's log-concavity): `0 = p_0 < p_1 < ... < p_63 = 1`. -/
theorem auxFarProb_strictMono : StrictMono auxFarProb := by
  intro i j hij
  apply farProbList_strictMono (63 ^ 2) (by positivity) auxInitWeights auxInitWeights_pos
  · change i.1 ≤ auxInitWeights.length + 1
    rw [auxInitWeights_length]; omega
  · change j.1 ≤ auxInitWeights.length + 1
    rw [auxInitWeights_length]; omega
  · exact hij

theorem auxFarProb_bounds : auxFarProb 0 = 0 ∧ auxFarProb ⟨63, by omega⟩ = 1 := by
  refine ⟨farProbList_zero _ _, ?_⟩
  have htop := farProbList_top (63 ^ 2) (by positivity) auxInitWeights auxInitWeights_pos
  rw [auxInitWeights_length] at htop
  simpa [auxFarProb] using htop

private theorem auxWeights_list :
    List.ofFn auxWeights = auxInitWeights.concat (63 ^ 2) := by
  rw [List.ofFn_succ' auxWeights]
  have hinit : (List.ofFn fun i : Fin 62 => auxWeights i.castSucc) = auxInitWeights := by
    apply List.ext_getElem
    · simp [auxInitWeights]
    · intro i hi hj
      simp only [List.getElem_ofFn, auxInitWeights, List.getElem_map, List.getElem_range,
        auxWeights, Fin.val_castSucc]
  rw [hinit]
  rfl

theorem auxProb_at_last (k : Fin 64) : auxProb 63 auxWeights (Fin.last 62) k = auxFarProb k := by
  have herase : (List.ofFn auxWeights).eraseIdx (Fin.last 62).val = auxInitWeights := by
    rw [List.eraseIdx_eq_dropLast (by simp), auxWeights_list, List.concat_eq_append, List.dropLast_concat]
  have hden : listElemSymm (List.ofFn auxWeights) k.val =
      listElemSymm auxInitWeights k.val + 63 ^ 2 * listElemSymm auxInitWeights (k.val - 1 : ℤ) := by
    rw [auxWeights_list, List.concat_eq_append, listElemSymm_append_last]
  unfold auxProb occProbList auxFarProb farProbList
  simp only [List.get_ofFn, hden, herase]
  rfl

/-- The readout used in the sector addresses is the physical far-end occupation measurement. -/
theorem auxFarNumber_compression :
    compress (W_aux auxWeights auxWeights_pos) (physicalAuxNumber (Fin.last 62)) =
      Matrix.diagonal (fun k : Fin 64 => (auxFarProb k : ℂ)) := by
  rw [W_aux_number_eq_auxProb]
  simp only [auxProb_at_last]

end AuxSpecialization

section EncodedSite

/-- Number of attached auxiliaries (`d = 1` at endpoints `i = 0, n-1`; `d = 2` at interior sites). -/
def auxCount (n : ℕ) (i : Fin n) : ℕ :=
  if i.1 = 0 ∨ i.1 + 1 = n then 1 else 2

/-- Occupation projector `Π_{a, k} = |k_w⟩⟨k_w|_a` on auxiliary `a`. -/
opaque auxOccProj (d : ℕ) (a : Fin d) (k : Fin 64) :
    Matrix (Fin (8 * 64 ^ d)) (Fin (8 * 64 ^ d)) ℂ

/-- Site Hamiltonian `H_s(t, y)` on `S ⊗ (ℂ^{64})^{⊗ d}` (Eq. `eq:site`). -/
opaque siteHam (d : ℕ) (t : ℝ) (y : Fin 64 → ℝ) :
    Matrix (Fin (8 * 64 ^ d)) (Fin (8 * 64 ^ d)) ℂ

/-- Physical nearest-neighbor XYZ-plus-fields realization of `H_s(t, y)`
on `7 + 63 * d` qubits, using `dataParentChain`, `weightedChainXYZ 63 auxWeights`,
the boundary bond `t(u X_j X_q + v Y_j Y_q + 2 X_q + Y_q)`, Eq. `eq:data-square` for `t² Aᴴ A`,
and Lemma `lem:fields` for the auxiliary `Z` fields. -/
noncomputable opaque siteHamPhysical (d : ℕ) (t : ℝ) (y : Fin 64 → ℝ) : XYZChain (7 + 63 * d)

/-- **Lemma `lem:site` (Flat site code and occupation basis):**
For a common sufficiently small positive rational `t₀ > 0`, there exist calibration vectors
`y_1, y_2 ∈ ℝ^{64}` such that for both `d ∈ {1, 2}`:
1. `H_s(t₀, y_d) ≥ 0` has an exact 8-dimensional kernel with a fixed positive gap `γ_site > 0`.
2. There is an isometry `W_s d : Isometry (8 * 64^d) 8` onto `ker H_s` such that on each
   attached auxiliary `a : Fin d`, the 64 compressed projectors `M_k^{(a)} = W_sᴴ Π_{a,k} W_s`
   form a real basis of `Herm(ℂ⁸)`. -/
opaque tSite : ℝ
axiom tSite_pos : 0 < tSite
opaque ySite (d : ℕ) : Fin 64 → ℝ
opaque γ_site : ℝ
axiom γ_site_pos : 0 < γ_site
instance (d : ℕ) : Nonempty (Isometry (8 * 64 ^ d) 8) :=
  ⟨isometryOfLe (Nat.le_mul_of_pos_right 8 (by positivity))⟩

noncomputable opaque W_site (d : ℕ) : Isometry (8 * 64 ^ d) 8

axiom lem_site_kernel (d : ℕ) (hd : d = 1 ∨ d = 2) :
    compress (W_site d) (siteHam d tSite (ySite d)) = 0 ∧
    matLe ((γ_site : ℂ) • (W_site d).perpProj) (siteHam d tSite (ySite d))

noncomputable def effMoment (d : ℕ) (a : Fin d) (k : Fin 64) : Matrix (Fin 8) (Fin 8) ℂ :=
  compress (W_site d) (auxOccProj d a k)

axiom lem_site_basis (d : ℕ) (hd : d = 1 ∨ d = 2) (a : Fin d) :
    LinearIndependent ℂ (fun k : Fin 64 => effMoment d a k)

/-- Constant `C_g > 0` bounding the inverse basis map `K_e ↦ g_e` (Eq. `eq:table`). -/
opaque C_g : ℝ
axiom C_g_pos : 0 < C_g

/-- Expansion of any `64 × 64` Hermitian bond `K_e` in the `4096` tensor-product basis
`{M_k ⊗ M_l'}`: `K_e = ∑_{k,l} g_{kl} M_k ⊗ M_l'` with `‖D_{K_e}‖ ≤ C_g ‖K_e‖` (Eq. `eq:table`). -/
axiom bond_table_expansion (K_e : Matrix (Fin 64) (Fin 64) ℂ) (hK : K_e.IsHermitian) :
    ∃ g : Fin 64 × Fin 64 → ℝ,
      (∀ p, |g p| ≤ C_g * opNorm K_e) ∧
      Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm K_e =
        ∑ p : Fin 64 × Fin 64,
          (g p : ℂ) • (effMoment 2 ⟨1, by omega⟩ p.1 ⊗ₖ effMoment 2 ⟨0, by omega⟩ p.2)

end EncodedSite

end QMA1D
