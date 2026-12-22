import QMA1D.Step2a_ElemSymm
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Polynomial Bijection Proof of Lemma `lem:fields` (Section 4.1 of ai-8)

This module proves `lem_fields_list_distinct` from scratch (with zero axioms):
For any list `u : List ℝ` of distinct positive weights (`∀ y ∈ u, 0 < y`, `u.Nodup`),
the `(u.length + 1)` vectors of coefficients of `P(z) = ∏ (1 + w_i z)` and
`g_j(z) = w_j z ∏_{i ≠ j} (1 + w_i z)` are linearly independent in `Fin (u.length + 1) → ℝ`,
hence span `Fin (u.length + 1) → ℝ`, yielding exact synthesis of any diagonal
`d : Fin (u.length + 1) → ℝ` via `1` and `occProbList u j`.
-/

namespace QMA1D

open Polynomial

/-- `P_u(X) = ∏_{w ∈ u} (1 + w * X)`. -/
noncomputable def listPoly (u : List ℝ) : Polynomial ℝ :=
  (u.map (fun w => 1 + C w * X)).prod

lemma listPoly_nil : listPoly [] = 1 := by simp [listPoly]

lemma listPoly_cons (x : ℝ) (xs : List ℝ) :
    listPoly (x :: xs) = (1 + C x * X) * listPoly xs := by
  simp [listPoly, List.prod_cons]

lemma listPoly_coeff : ∀ (u : List ℝ) (k : ℕ), (listPoly u).coeff k = listElemSymm u k
  | [], k => by
    rw [listPoly_nil]
    cases k with
    | zero => simp
    | succ m =>
      simp [coeff_one]
      symm
      exact listElemSymm_zero_of_gt [] (by simp)
  | x :: xs, k => by
    rw [listPoly_cons, add_mul, one_mul, mul_assoc, coeff_add, listPoly_coeff xs k,
      listElemSymm_cons]
    cases k with
    | zero =>
      have hneg : ((0 : ℕ) : ℤ) - 1 < 0 := by norm_num
      rw [coeff_C_mul, mul_comm X _, coeff_mul_X_zero, mul_zero,
        listElemSymm_zero_of_neg xs hneg, mul_zero]
    | succ m =>
      rw [coeff_C_mul, mul_comm X _, coeff_mul_X, listPoly_coeff xs m]
      have hsub : ((m + 1 : ℕ) : ℤ) - 1 = m := by omega
      rw [hsub]

lemma listPoly_coeff_eq_zero_of_gt (u : List ℝ) {k : ℕ} (hk : u.length < k) :
    (listPoly u).coeff k = 0 := by
  rw [listPoly_coeff]
  exact listElemSymm_zero_of_gt u (by omega)

lemma listPoly_eval_zero (u : List ℝ) : (listPoly u).eval 0 = 1 := by
  induction u with
  | nil => simp [listPoly_nil]
  | cons x xs ih =>
    rw [listPoly_cons, eval_mul, eval_add, eval_one, eval_mul, eval_C, eval_X, mul_zero,
      add_zero, one_mul, ih]

lemma listPoly_eval_eq_prod (u : List ℝ) (z : ℝ) :
    (listPoly u).eval z = (u.map (fun w => 1 + w * z)).prod := by
  induction u with
  | nil => simp [listPoly_nil]
  | cons x xs ih =>
    rw [listPoly_cons, eval_mul, eval_add, eval_one, eval_mul, eval_C, eval_X, ih,
      List.map_cons, List.prod_cons]

lemma listPoly_eval_zero_of_mem {u : List ℝ} {w : ℝ} (hw : w ∈ u) (hw0 : w ≠ 0) :
    (listPoly u).eval (-w⁻¹) = 0 := by
  rw [listPoly_eval_eq_prod]
  refine List.prod_eq_zero ?_
  rw [List.mem_map]
  refine ⟨w, hw, ?_⟩
  rw [mul_neg, mul_inv_cancel₀ hw0, add_neg_cancel]

lemma listPoly_eval_ne_zero_of_pos {u : List ℝ} (_hu : ∀ y ∈ u, 0 < y)
    {z : ℝ} (hz : ∀ y ∈ u, 1 + y * z ≠ 0) :
    (listPoly u).eval z ≠ 0 := by
  rw [listPoly_eval_eq_prod]
  intro hprod
  rw [List.prod_eq_zero_iff, List.mem_map] at hprod
  rcases hprod with ⟨y, hy, hy0⟩
  exact hz y hy hy0

/-- Occupation polynomial `g_j(X) = w_j * X * P_{u \ j}(X)`. -/
noncomputable def occPoly (u : List ℝ) (j : Fin u.length) : Polynomial ℝ :=
  C (u.get j) * X * listPoly (u.eraseIdx j)

lemma occPoly_coeff (u : List ℝ) (j : Fin u.length) (k : ℕ) :
    (occPoly u j).coeff k =
      if k = 0 then 0 else u.get j * listElemSymm (u.eraseIdx j) (k - 1 : ℤ) := by
  unfold occPoly
  cases k with
  | zero =>
    simp [mul_assoc, coeff_C_mul]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rw [mul_assoc, coeff_C_mul, mul_comm X _, coeff_mul_X, listPoly_coeff]
    have hsub : ((m + 1 : ℕ) : ℤ) - 1 = m := by omega
    rw [hsub]

lemma occPoly_coeff_eq_zero_of_gt (u : List ℝ) (j : Fin u.length) {k : ℕ} (hk : u.length < k) :
    (occPoly u j).coeff k = 0 := by
  rw [occPoly_coeff]
  have hk0 : k ≠ 0 := by omega
  simp only [hk0, ↓reduceIte]
  have hlen : (u.eraseIdx j).length = u.length - 1 := List.length_eraseIdx_of_lt j.2
  have hj_pos : 1 ≤ u.length := Nat.lt_of_le_of_lt (Nat.zero_le _) j.2
  have hgt : ((u.eraseIdx j).length : ℤ) < (k - 1 : ℤ) := by omega
  rw [listElemSymm_zero_of_gt (u.eraseIdx j) hgt, mul_zero]

lemma occPoly_eval_zero (u : List ℝ) (j : Fin u.length) :
    (occPoly u j).eval 0 = 0 := by
  simp [occPoly]

lemma mem_eraseIdx_of_ne {α : Type*} :
    ∀ (u : List α) (j s : Fin u.length), j ≠ s → u.get s ∈ u.eraseIdx j
  | [], j, _, _ => Fin.elim0 j
  | x :: xs, ⟨0, _⟩, ⟨0, _⟩, hne => absurd rfl hne
  | x :: xs, ⟨0, _⟩, ⟨s + 1, hs⟩, _ => by
    simp [List.eraseIdx_cons_zero]
  | x :: xs, ⟨j + 1, hj⟩, ⟨0, _⟩, _ => by
    simp [List.eraseIdx_cons_succ]
  | x :: xs, ⟨j + 1, hj⟩, ⟨s + 1, hs⟩, hne => by
    simp only [List.eraseIdx_cons_succ, List.mem_cons, List.get_eq_getElem, List.getElem_cons_succ]
    right
    exact mem_eraseIdx_of_ne xs ⟨j, Nat.lt_of_succ_lt_succ hj⟩ ⟨s, Nat.lt_of_succ_lt_succ hs⟩
      (fun h => hne (Fin.ext (congrArg Nat.succ (congrArg Fin.val h))))

lemma not_mem_eraseIdx_self {α : Type*} :
    ∀ (u : List α) (hu : u.Nodup) (s : Fin u.length), u.get s ∉ u.eraseIdx s
  | [], _, s => Fin.elim0 s
  | x :: xs, hu, ⟨0, _⟩ => by
    simp only [List.nodup_cons] at hu
    simpa [List.eraseIdx_cons_zero] using hu.1
  | x :: xs, hu, ⟨s + 1, hs⟩ => by
    simp only [List.nodup_cons] at hu
    simp only [List.eraseIdx_cons_succ, List.mem_cons, List.get_eq_getElem, List.getElem_cons_succ,
      not_or]
    refine ⟨fun h => hu.1 (h ▸ List.getElem_mem _), ?_⟩
    exact not_mem_eraseIdx_self xs hu.2 ⟨s, Nat.lt_of_succ_lt_succ hs⟩

lemma occPoly_eval_ne_of_nodup {u : List ℝ} (hu_pos : ∀ y ∈ u, 0 < y) (_hu_nd : u.Nodup)
    (j s : Fin u.length) (hne : j ≠ s) :
    (occPoly u j).eval (-(u.get s)⁻¹) = 0 := by
  unfold occPoly
  rw [eval_mul, listPoly_eval_zero_of_mem (mem_eraseIdx_of_ne u j s hne)
    (hu_pos _ (List.get_mem u s)).ne', mul_zero]

lemma occPoly_eval_self_ne_zero {u : List ℝ} (hu_pos : ∀ y ∈ u, 0 < y) (hu_nd : u.Nodup)
    (s : Fin u.length) :
    (occPoly u s).eval (-(u.get s)⁻¹) ≠ 0 := by
  unfold occPoly
  have hs_pos : 0 < u.get s := hu_pos _ (List.get_mem u s)
  have h1 : (C (u.get s) * X).eval (-(u.get s)⁻¹) = -1 := by
    rw [eval_mul, eval_C, eval_X, mul_neg, mul_inv_cancel₀ hs_pos.ne']
  rw [eval_mul, h1, neg_one_mul, neg_ne_zero]
  refine listPoly_eval_ne_zero_of_pos (fun y hy => hu_pos y (List.eraseIdx_subset hy)) ?_
  intro y hy hzero
  have hy_ne : y ≠ u.get s := by
    intro heq
    subst heq
    exact not_mem_eraseIdx_self u hu_nd s hy
  have h_eq : y = u.get s := by
    have h1' : y * (-(u.get s)⁻¹) = -1 := by linarith
    have h2' : y * (u.get s)⁻¹ = 1 := by linarith
    calc y = y * (u.get s)⁻¹ * u.get s := by rw [mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one]
      _ = 1 * u.get s := by rw [h2']
      _ = u.get s := one_mul _
  exact hy_ne h_eq

/-- Occupation probability `p_{j, k}` for list weights `u` (`p_{j, 0} = 0`). -/
noncomputable def occProbList (u : List ℝ) (j : Fin u.length) (k : Fin (u.length + 1)) : ℝ :=
  if k.1 = 0 then 0
  else u.get j * listElemSymm (u.eraseIdx j) (k.1 - 1 : ℤ) / listElemSymm u k.1

/-- **Lemma `lem:fields` (Part 1, distinct positive weights) proved in full:**
If `u : List ℝ` has distinct positive weights, `1` and `occProbList u j` span all
`(u.length + 1)`-dimensional diagonal vectors `d : Fin (u.length + 1) → ℝ`. -/
theorem lem_fields_list_distinct (u : List ℝ)
    (hu_pos : ∀ y ∈ u, 0 < y) (hu_nd : u.Nodup)
    (d : Fin (u.length + 1) → ℝ) :
    ∃ (c₀ : ℝ) (c : Fin u.length → ℝ), ∀ k : Fin (u.length + 1),
      d k = c₀ + ∑ j : Fin u.length, c j * occProbList u j k := by
  let n := u.length
  let b : Unit ⊕ Fin n → (Fin (n + 1) → ℝ) := Sum.elim
    (fun _ k => (listPoly u).coeff k.1)
    (fun j k => (occPoly u j).coeff k.1)
  have hb_li : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum idx
    have hpoly : C (coeff (Sum.inl ())) * listPoly u +
        ∑ j : Fin n, C (coeff (Sum.inr j)) * occPoly u j = 0 := by
      ext m
      rw [coeff_zero]
      have h_sum_coeff : (∑ j : Fin n, C (coeff (Sum.inr j)) * occPoly u j).coeff m =
          ∑ j : Fin n, coeff (Sum.inr j) * (occPoly u j).coeff m := by
        rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.lcoeff_apply, coeff_C_mul]
      by_cases hm : m < n + 1
      · have hmk := congr_fun hsum ⟨m, hm⟩
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
          b, Sum.elim_inl, Sum.elim_inr] at hmk
        rw [coeff_add, coeff_C_mul, h_sum_coeff]
        exact hmk
      · have hgt : n < m := by omega
        rw [coeff_add, coeff_C_mul, h_sum_coeff, listPoly_coeff_eq_zero_of_gt u hgt, mul_zero,
          zero_add]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [occPoly_coeff_eq_zero_of_gt u j hgt, mul_zero]
    have hc_inr : ∀ s : Fin n, coeff (Sum.inr s) = 0 := by
      intro s
      have hev := congrArg (fun p : Polynomial ℝ => p.eval (-(u.get s)⁻¹)) hpoly
      rw [eval_zero, eval_add, eval_mul, eval_C, ← Polynomial.coe_evalRingHom, map_sum] at hev
      simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C] at hev
      rw [listPoly_eval_zero_of_mem (List.get_mem u s) (hu_pos _ (List.get_mem u s)).ne',
        mul_zero, zero_add] at hev
      rw [Finset.sum_eq_single s] at hev
      · exact (mul_eq_zero.mp hev).resolve_right (occPoly_eval_self_ne_zero hu_pos hu_nd s)
      · intro j _ hj
        rw [occPoly_eval_ne_of_nodup hu_pos hu_nd j s hj, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rcases idx with ⟨⟩ | s
    · have hev0 := congrArg (fun p : Polynomial ℝ => p.eval 0) hpoly
      rw [eval_zero, eval_add, eval_mul, eval_C, ← Polynomial.coe_evalRingHom, map_sum] at hev0
      simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, listPoly_eval_zero, mul_one] at hev0
      have hsum0 : ∑ j : Fin n, coeff (Sum.inr j) * (occPoly u j).eval 0 = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [occPoly_eval_zero, mul_zero]
      linarith
    · exact hc_inr s
  have hspan : Submodule.span ℝ (Set.range b) = ⊤ :=
    hb_li.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Module.finrank_fin_fun]; ring)
  let target : Fin (n + 1) → ℝ := fun k => listElemSymm u k.1 * d k
  have hmem_span : target ∈ Submodule.span ℝ (Set.range b) := by
    rw [hspan]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
  rcases hmem_span with ⟨coeff, hcoeff⟩
  refine ⟨coeff (Sum.inl ()), fun j => coeff (Sum.inr j), fun k => ?_⟩
  have hval := congr_fun hcoeff k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
    Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, b, Sum.elim_inl,
    Sum.elim_inr, listPoly_coeff, occPoly_coeff] at hval
  have hek_pos : 0 < listElemSymm u k.1 :=
    listElemSymm_pos u hu_pos k.1 (by omega) (by omega)
  have hek_ne : listElemSymm u k.1 ≠ 0 := hek_pos.ne'
  have hdiv : d k = target k / listElemSymm u k.1 := by
    dsimp only [target]
    rw [mul_div_cancel_left₀ _ hek_ne]
  rw [hdiv, ← hval, add_div, mul_div_cancel_right₀ _ hek_ne, div_eq_mul_inv, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold occProbList
  by_cases hk0 : k.1 = 0
  · simp [hk0]
  · simp only [hk0, ↓reduceIte]
    field_simp [hek_ne]

lemma listPoly_eval_sum_eq_coeff {p : Polynomial ℝ} {q : ℕ}
    (hp : ∀ m, q < m → p.coeff m = 0) (z : ℝ) :
    p.eval z = ∑ k : Fin (q + 1), p.coeff k.1 * z ^ k.1 := by
  rw [Polynomial.eval_eq_sum_range' (n := q + 1)]
  · rw [Fin.sum_univ_eq_sum_range (fun k => p.coeff k * z ^ k)]
  · exact Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hp)

lemma mem_eraseIdx_iff_exists_ne {α : Type*} :
    ∀ (u : List α) (j : Fin u.length) (x : α),
      x ∈ u.eraseIdx j ↔ ∃ i : Fin u.length, i ≠ j ∧ u.get i = x
  | [], j, _ => Fin.elim0 j
  | a :: xs, ⟨0, _⟩, x => by
    simp only [List.eraseIdx_cons_zero, List.mem_iff_get]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩, by simp, hi⟩
    · rintro ⟨⟨i, hi⟩, hne, heq⟩
      cases i with
      | zero => exact absurd rfl hne
      | succ m => exact ⟨⟨m, Nat.lt_of_succ_lt_succ hi⟩, heq⟩
  | a :: xs, ⟨j + 1, hj⟩, x => by
    simp only [List.eraseIdx_cons_succ, List.mem_cons]
    constructor
    · rintro (rfl | hx)
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, by simp, rfl⟩
      · rw [mem_eraseIdx_iff_exists_ne xs ⟨j, Nat.lt_of_succ_lt_succ hj⟩ x] at hx
        rcases hx with ⟨i, hne, hi⟩
        exact ⟨⟨i.1 + 1, Nat.succ_lt_succ i.2⟩,
          fun h => hne (Fin.ext (Nat.succ.inj (congrArg Fin.val h))), hi⟩
    · rintro ⟨⟨i, hi⟩, hne, heq⟩
      cases i with
      | zero => left; exact heq.symm
      | succ m =>
        right
        rw [mem_eraseIdx_iff_exists_ne xs ⟨j, Nat.lt_of_succ_lt_succ hj⟩ x]
        exact ⟨⟨m, Nat.lt_of_succ_lt_succ hi⟩,
          fun h => hne (Fin.ext (congrArg Nat.succ (congrArg Fin.val h))), heq⟩

lemma occPoly_eval_one_ne_zero {u : List ℝ} (hu_pos : ∀ y ∈ u, 0 < y) (j : Fin u.length) :
    (occPoly u j).eval 1 ≠ 0 := by
  unfold occPoly
  have hj_pos : 0 < u.get j := hu_pos _ (List.get_mem u j)
  rw [eval_mul, eval_mul, eval_C, eval_X, mul_one]
  refine mul_ne_zero hj_pos.ne' ?_
  refine listPoly_eval_ne_zero_of_pos (fun y hy => hu_pos y (List.eraseIdx_subset hy)) ?_
  intro y hy
  have hy_pos : 0 < y := hu_pos y (List.eraseIdx_subset hy)
  linarith

/-- **Lemma `lem:fields` (Part 2, endpoint-tied weights on hyperplane) proved in full:**
If `w : Fin q → ℝ` (`3 ≤ q`) has positive weights with `w 0 = w (q-1) = 1` and distinct
interior weights `w j ≠ 1`, then any `d : Fin (q+1) → ℝ` on the hyperplane
`∑ k, (-1)^k * e_k(w) * d_k = 0` is in the span of `1` and `occProbList`. -/
theorem lem_fields_hyperplane_list {q : ℕ} (hq : 3 ≤ q) (w : Fin q → ℝ)
    (hw_pos : ∀ j, 0 < w j)
    (hw_ends : w ⟨0, by omega⟩ = 1 ∧ w ⟨q - 1, by omega⟩ = 1)
    (hw_int_ne_one : ∀ j : Fin q, 0 < j.1 → j.1 < q - 1 → w j ≠ 1)
    (hw_int_inj : ∀ i j : Fin q, 0 < i.1 → i.1 < q - 1 → 0 < j.1 → j.1 < q - 1 →
      w i = w j → i = j)
    (d : Fin (q + 1) → ℝ)
    (hHyper : ∑ k : Fin (q + 1), (-1 : ℝ) ^ k.1 * listElemSymm (List.ofFn w) k.1 * d k = 0) :
    ∃ (c₀ : ℝ) (c : Fin q → ℝ), ∀ k : Fin (q + 1),
      d k = c₀ + ∑ j : Fin q, c j *
        occProbList (List.ofFn w) ⟨j.1, by simp⟩ ⟨k.1, by simp; omega⟩ := by
  let u := List.ofFn w
  have hu_len : u.length = q := List.length_ofFn
  have hu_pos : ∀ y ∈ u, 0 < y := by
    intro y hy
    rw [List.mem_ofFn] at hy
    rcases hy with ⟨j, rfl⟩
    exact hw_pos j
  let φ : (Fin (q + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun v => ∑ k : Fin (q + 1), (-1 : ℝ) ^ k.1 * v k
      map_add' := fun x y => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring }
  have hφ_surj : LinearMap.range φ = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨fun k => if k.1 = 0 then r else 0, ?_⟩
    simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro k _ hk
      have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h)
      simp [hk0]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  have h_finrank_ker : Module.finrank ℝ (LinearMap.ker φ) = q := by
    have h := LinearMap.finrank_range_add_finrank_ker φ
    rw [hφ_surj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
    omega
  let toIdx : Fin (q - 1) → Fin u.length := fun j => ⟨j.1, by rw [hu_len]; omega⟩
  let b : Unit ⊕ Fin (q - 1) → (Fin (q + 1) → ℝ) := Sum.elim
    (fun _ k => (listPoly u).coeff k.1)
    (fun j k => (occPoly u (toIdx j)).coeff k.1)
  have hb_mem_ker : ∀ idx, b idx ∈ LinearMap.ker φ := by
    intro idx
    rw [LinearMap.mem_ker]
    rcases idx with ⟨⟩ | j
    · change ∑ k : Fin (q + 1), (-1 : ℝ) ^ k.1 * (listPoly u).coeff k.1 = 0
      have hev := listPoly_eval_sum_eq_coeff (p := listPoly u) (q := q)
        (fun m hm => listPoly_coeff_eq_zero_of_gt u (by rw [hu_len]; exact hm)) (-1)
      have h_eq : ∑ k : Fin (q + 1), (-1 : ℝ) ^ k.1 * (listPoly u).coeff k.1 =
          (listPoly u).eval (-1) := by
        rw [hev]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h_eq]
      have h1_mem : (1 : ℝ) ∈ u := by
        rw [List.mem_ofFn]
        exact ⟨⟨0, by omega⟩, hw_ends.1⟩
      simpa using listPoly_eval_zero_of_mem h1_mem one_ne_zero
    · change ∑ k : Fin (q + 1), (-1 : ℝ) ^ k.1 * (occPoly u (toIdx j)).coeff k.1 = 0
      have hev := listPoly_eval_sum_eq_coeff (p := occPoly u (toIdx j)) (q := q)
        (fun m hm => occPoly_coeff_eq_zero_of_gt u (toIdx j) (by rw [hu_len]; exact hm)) (-1)
      have h_eq : ∑ k : Fin (q + 1), (-1 : ℝ) ^ k.1 * (occPoly u (toIdx j)).coeff k.1 =
          (occPoly u (toIdx j)).eval (-1) := by
        rw [hev]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [h_eq]
      unfold occPoly
      rw [eval_mul]
      have h1_mem : (1 : ℝ) ∈ u.eraseIdx (toIdx j) := by
        rw [mem_eraseIdx_iff_exists_ne]
        refine ⟨⟨q - 1, by rw [hu_len]; omega⟩, ?_, ?_⟩
        · intro heq
          have hval : q - 1 = j.1 := congrArg Fin.val heq
          omega
        · simp [u, hw_ends.2]
      rw [show (-1 : ℝ) = -(1 : ℝ)⁻¹ by norm_num, listPoly_eval_zero_of_mem h1_mem one_ne_zero,
        mul_zero]
  have hb_li : LinearIndependent ℝ b := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum idx
    have hpoly : C (coeff (Sum.inl ())) * listPoly u +
        ∑ j : Fin (q - 1), C (coeff (Sum.inr j)) * occPoly u (toIdx j) = 0 := by
      ext m
      rw [coeff_zero]
      have h_sum_coeff : (∑ j : Fin (q - 1), C (coeff (Sum.inr j)) * occPoly u (toIdx j)).coeff m =
          ∑ j : Fin (q - 1), coeff (Sum.inr j) * (occPoly u (toIdx j)).coeff m := by
        rw [← Polynomial.lcoeff_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Polynomial.lcoeff_apply, coeff_C_mul]
      by_cases hm : m < q + 1
      · have hmk := congr_fun hsum ⟨m, hm⟩
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul,
          Fintype.sum_sum_type, Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton,
          b, Sum.elim_inl, Sum.elim_inr] at hmk
        rw [coeff_add, coeff_C_mul, h_sum_coeff]
        exact hmk
      · have hgt : u.length < m := by rw [hu_len]; omega
        rw [coeff_add, coeff_C_mul, h_sum_coeff, listPoly_coeff_eq_zero_of_gt u hgt, mul_zero,
          zero_add]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [occPoly_coeff_eq_zero_of_gt u (toIdx j) hgt, mul_zero]
    have hc_int : ∀ s : Fin (q - 1), 0 < s.1 → coeff (Sum.inr s) = 0 := by
      intro s hs_pos
      let ws := w ⟨s.1, by omega⟩
      have hws_pos : 0 < ws := hw_pos ⟨s.1, by omega⟩
      have hev := congrArg (fun p : Polynomial ℝ => p.eval (-ws⁻¹)) hpoly
      rw [eval_zero, eval_add, eval_mul, eval_C, ← Polynomial.coe_evalRingHom, map_sum] at hev
      simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C] at hev
      have hws_mem : ws ∈ u := by
        rw [List.mem_ofFn]
        exact ⟨⟨s.1, by omega⟩, rfl⟩
      rw [listPoly_eval_zero_of_mem hws_mem hws_pos.ne', mul_zero, zero_add] at hev
      rw [Finset.sum_eq_single s] at hev
      · refine (mul_eq_zero.mp hev).resolve_right ?_
        unfold occPoly
        have h1 : (C (u.get (toIdx s)) * X).eval (-ws⁻¹) = -1 := by
          have hget : u.get (toIdx s) = ws := by simp [u, toIdx, ws]
          rw [hget, eval_mul, eval_C, eval_X, mul_neg, mul_inv_cancel₀ hws_pos.ne']
        rw [eval_mul, h1, neg_one_mul]
        simp only [ne_eq, neg_eq_zero]
        refine listPoly_eval_ne_zero_of_pos (fun y hy => hu_pos y (List.eraseIdx_subset hy)) ?_
        intro y hy hzero
        rw [mem_eraseIdx_iff_exists_ne] at hy
        rcases hy with ⟨i, hne, rfl⟩
        have h_eq : u.get i = ws := by
          have h1' : u.get i * (-ws⁻¹) = -1 := by linarith
          have h2' : u.get i * ws⁻¹ = 1 := by linarith
          calc u.get i = u.get i * ws⁻¹ * ws := by rw [mul_assoc, inv_mul_cancel₀ hws_pos.ne', mul_one]
            _ = 1 * ws := by rw [h2']
            _ = ws := one_mul _
        have hget_i : u.get i = w ⟨i.1, by rw [← hu_len]; exact i.2⟩ := by simp [u]
        rw [hget_i] at h_eq
        by_cases hi0 : i.1 = 0
        · have hi_eq : (⟨i.1, by rw [← hu_len]; exact i.2⟩ : Fin q) = ⟨0, by omega⟩ := Fin.ext hi0
          rw [hi_eq, hw_ends.1] at h_eq
          exact hw_int_ne_one ⟨s.1, by omega⟩ hs_pos s.2 h_eq.symm
        · by_cases hi_end : i.1 = q - 1
          · have hi_eq : (⟨i.1, by rw [← hu_len]; exact i.2⟩ : Fin q) = ⟨q - 1, by omega⟩ :=
              Fin.ext hi_end
            rw [hi_eq, hw_ends.2] at h_eq
            exact hw_int_ne_one ⟨s.1, by omega⟩ hs_pos s.2 h_eq.symm
          · have hlt : i.1 < q := hu_len ▸ i.2
            have hi_lt : i.1 < q - 1 := by omega
            have hi_eq := hw_int_inj ⟨i.1, hlt⟩ ⟨s.1, by omega⟩
              (Nat.pos_of_ne_zero hi0) hi_lt hs_pos s.2 h_eq
            exact hne (Fin.ext (by simpa [toIdx] using congrArg Fin.val hi_eq))
      · intro j _ hj
        have hws_mem_erase : ws ∈ u.eraseIdx (toIdx j) := by
          rw [mem_eraseIdx_iff_exists_ne]
          refine ⟨⟨s.1, by rw [hu_len]; omega⟩, ?_, ?_⟩
          · intro heq
            exact hj (Fin.ext (congrArg Fin.val heq).symm)
          · simp [u, ws]
        unfold occPoly
        rw [eval_mul, listPoly_eval_zero_of_mem hws_mem_erase hws_pos.ne', mul_zero, mul_zero]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    have hc0 : coeff (Sum.inl ()) = 0 := by
      have hev0 := congrArg (fun p : Polynomial ℝ => p.eval 0) hpoly
      rw [eval_zero, eval_add, eval_mul, eval_C, ← Polynomial.coe_evalRingHom, map_sum] at hev0
      simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C, listPoly_eval_zero, mul_one] at hev0
      have hsum0 : ∑ j : Fin (q - 1), coeff (Sum.inr j) * (occPoly u (toIdx j)).eval 0 = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [occPoly_eval_zero, mul_zero]
      linarith
    have hc_zero_idx : coeff (Sum.inr ⟨0, by omega⟩) = 0 := by
      have hev1 := congrArg (fun p : Polynomial ℝ => p.eval 1) hpoly
      rw [eval_zero, eval_add, eval_mul, eval_C, hc0, zero_mul, zero_add,
        ← Polynomial.coe_evalRingHom, map_sum] at hev1
      simp only [Polynomial.coe_evalRingHom, eval_mul, eval_C] at hev1
      rw [Finset.sum_eq_single ⟨0, by omega⟩] at hev1
      · exact (mul_eq_zero.mp hev1).resolve_right (occPoly_eval_one_ne_zero hu_pos _)
      · intro j _ hj
        have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
        rw [hc_int j hj_pos, zero_mul]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    rcases idx with ⟨⟩ | s
    · exact hc0
    · by_cases hs0 : s.1 = 0
      · have hs_eq : s = ⟨0, by omega⟩ := Fin.ext hs0
        rw [hs_eq]
        exact hc_zero_idx
      · exact hc_int s (Nat.pos_of_ne_zero hs0)
  let bKer : Unit ⊕ Fin (q - 1) → LinearMap.ker φ := fun idx => ⟨b idx, hb_mem_ker idx⟩
  have hbKer_li : LinearIndependent ℝ bKer := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum idx
    apply (Fintype.linearIndependent_iff.mp hb_li) coeff _ idx
    have hsum' := congrArg Subtype.val hsum
    simpa [bKer, Submodule.coe_sum, Submodule.coe_smul] using hsum'
  have hspan_ker : Submodule.span ℝ (Set.range bKer) = ⊤ := by
    refine hbKer_li.span_eq_top_of_card_eq_finrank ?_
    rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, h_finrank_ker]
    omega
  let target : Fin (q + 1) → ℝ := fun k => listElemSymm u k.1 * d k
  have htarget_mem_ker : target ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker]
    change ∑ k : Fin (q + 1), (-1 : ℝ) ^ k.1 * (listElemSymm u k.1 * d k) = 0
    convert hHyper using 2 with k _
    ring
  have hmem_span : (⟨target, htarget_mem_ker⟩ : LinearMap.ker φ) ∈ Submodule.span ℝ (Set.range bKer) := by
    rw [hspan_ker]; trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem_span
  rcases hmem_span with ⟨coeff, hcoeff⟩
  have hcoeff_val : ∑ idx, coeff idx • b idx = target := by
    have h := congrArg Subtype.val hcoeff
    simpa [bKer, Submodule.coe_sum, Submodule.coe_smul] using h
  refine ⟨coeff (Sum.inl ()), fun j => if h : j.1 < q - 1 then coeff (Sum.inr ⟨j.1, h⟩) else 0,
    fun k => ?_⟩
  have hval := congr_fun hcoeff_val k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_sum_type,
    Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, b, Sum.elim_inl,
    Sum.elim_inr, listPoly_coeff, occPoly_coeff] at hval
  have hek_pos : 0 < listElemSymm u k.1 :=
    listElemSymm_pos u hu_pos k.1 (by omega) (by rw [hu_len]; omega)
  have hek_ne : listElemSymm u k.1 ≠ 0 := hek_pos.ne'
  have hdiv : d k = target k / listElemSymm u k.1 := by
    dsimp only [target]
    rw [mul_div_cancel_left₀ _ hek_ne]
  rw [hdiv, ← hval, add_div, mul_div_cancel_right₀ _ hek_ne, div_eq_mul_inv, Finset.sum_mul]
  congr 1
  have hq_sub : q - 1 + 1 = q := by omega
  have hsum_split : (∑ j : Fin q,
      (if h : j.1 < q - 1 then coeff (Sum.inr ⟨j.1, h⟩) else 0) *
        occProbList u ⟨j.1, by simp [u]⟩ ⟨k.1, by simp [u]; omega⟩) =
      ∑ j : Fin (q - 1), coeff (Sum.inr j) *
        occProbList u (toIdx j) ⟨k.1, by simp [u]; omega⟩ := by
    have h1 : (∑ j : Fin q,
        (if h : j.1 < q - 1 then coeff (Sum.inr ⟨j.1, h⟩) else 0) *
          occProbList u ⟨j.1, by simp [u]⟩ ⟨k.1, by simp [u]; omega⟩) =
        ∑ j : Fin (q - 1 + 1),
          (if h : j.1 < q - 1 then coeff (Sum.inr ⟨j.1, h⟩) else 0) *
            occProbList u ⟨j.1, by simp [u]; omega⟩ ⟨k.1, by simp [u]; omega⟩ :=
      Fintype.sum_equiv (finCongr hq_sub.symm) _ _ (fun _ => rfl)
    rw [h1, Fin.sum_univ_castSucc]
    have hlast : ¬((Fin.last (q - 1)).1 < q - 1) := by simp
    simp only [hlast, ↓reduceDIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [toIdx, j.2]
  rw [hsum_split]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold occProbList
  by_cases hk0 : k.1 = 0
  · simp [hk0]
  · simp only [hk0, ↓reduceIte]
    field_simp [hek_ne]

end QMA1D
