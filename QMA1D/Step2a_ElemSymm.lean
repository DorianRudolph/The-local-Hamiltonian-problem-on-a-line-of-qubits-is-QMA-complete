import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Elementary Symmetric Polynomials, Newton's Log-Concavity, and Far-End Probabilities

This module proves from scratch (with zero axioms):
1. `listElemSymm u k` (`e_k(u)` for `u : List ℝ`, `k : ℤ`), positivity, and vanishing.
2. **Newton's strict log-concavity inequality**:
   `e_k(u)^2 > e_{k-1}(u) * e_{k+1}(u)` for all positive weight lists `u` and `1 ≤ k ≤ u.length - 1`.
3. **Far-end occupation probabilities** `p_k = w_last * e_{k-1}(u) / (e_k(u) + w_last * e_{k-1}(u))`:
   `p_0 = 0`, `p_m = 1`, and `StrictMono` (`0 = p_0 < p_1 < ... < p_m = 1`).
-/

namespace QMA1D

/-- Elementary symmetric polynomial `e_k(u)` indexed by `k : ℤ` (`0` for `k < 0` or `k > u.length`). -/
def listElemSymm : List ℝ → ℤ → ℝ
  | [], 0 => 1
  | [], _ => 0
  | x :: xs, k => listElemSymm xs k + x * listElemSymm xs (k - 1)

@[simp] lemma listElemSymm_nil_zero : listElemSymm [] 0 = 1 := rfl
@[simp] lemma listElemSymm_cons (x : ℝ) (xs : List ℝ) (k : ℤ) :
    listElemSymm (x :: xs) k = listElemSymm xs k + x * listElemSymm xs (k - 1) := rfl

theorem listElemSymm_append_last (u : List ℝ) (a : ℝ) (k : ℤ) :
    listElemSymm (u ++ [a]) k = listElemSymm u k + a * listElemSymm u (k - 1) := by
  induction u generalizing k with
  | nil => rfl
  | cons x u ih =>
    simp only [List.cons_append, listElemSymm_cons, ih]
    ring

lemma listElemSymm_zero_of_neg : ∀ (u : List ℝ) {k : ℤ}, k < 0 → listElemSymm u k = 0
  | [], k, hk => by cases k <;> (simp [listElemSymm] at hk ⊢; try omega)
  | x :: xs, k, hk => by
    rw [listElemSymm_cons, listElemSymm_zero_of_neg xs hk,
      listElemSymm_zero_of_neg xs (by omega)]
    ring

lemma listElemSymm_zero_of_gt : ∀ (u : List ℝ) {k : ℤ}, (u.length : ℤ) < k → listElemSymm u k = 0
  | [], k, hk => by
    have hne : k ≠ 0 := by simp at hk; omega
    cases k with
    | ofNat n => cases n with
      | zero => simp at hne
      | succ m => rfl
    | negSucc n => rfl
  | x :: xs, k, hk => by
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hk
    rw [listElemSymm_cons, listElemSymm_zero_of_gt xs (by omega),
      listElemSymm_zero_of_gt xs (by omega)]
    ring

lemma listElemSymm_zero_idx : ∀ (u : List ℝ), listElemSymm u 0 = 1
  | [] => rfl
  | x :: xs => by
    rw [listElemSymm_cons, listElemSymm_zero_idx xs, listElemSymm_zero_of_neg xs (by omega)]
    ring

lemma listElemSymm_nonneg : ∀ (u : List ℝ), (∀ y ∈ u, 0 < y) → ∀ k : ℤ, 0 ≤ listElemSymm u k
  | [], _, k => by
    cases k with
    | ofNat n => cases n with
      | zero => simp [listElemSymm]
      | succ m => change 0 ≤ (0 : ℝ); exact le_refl 0
    | negSucc n => simp [listElemSymm]
  | x :: xs, hu, k => by
    have hx : 0 < x := hu x (by simp)
    have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hu y (by simp [hy])
    rw [listElemSymm_cons]
    exact add_nonneg (listElemSymm_nonneg xs hxs k)
      (mul_nonneg hx.le (listElemSymm_nonneg xs hxs (k - 1)))

lemma listElemSymm_pos : ∀ (u : List ℝ), (∀ y ∈ u, 0 < y) →
    ∀ k : ℤ, 0 ≤ k → k ≤ u.length → 0 < listElemSymm u k
  | [], _, k, hk0, hkl => by
    have : k = 0 := by simp at hkl; omega
    subst this; simp
  | x :: xs, hu, k, hk0, hkl => by
    have hx : 0 < x := hu x (by simp)
    have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hu y (by simp [hy])
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hkl
    rw [listElemSymm_cons]
    by_cases hk : k ≤ xs.length
    · have h1 := listElemSymm_pos xs hxs k hk0 hk
      have h2 := mul_nonneg hx.le (listElemSymm_nonneg xs hxs (k - 1))
      linarith
    · have hk_eq : k = xs.length + 1 := by omega
      have h1 := listElemSymm_nonneg xs hxs k
      have h2 := mul_pos hx (listElemSymm_pos xs hxs (k - 1) (by omega) (by omega))
      linarith

/-- **Newton's strict log-concavity inequality** (Section 4.1, lines 719–726):
For any list `u` of positive reals and `1 ≤ k ≤ u.length - 1`,
`e_k(u)^2 > e_{k-1}(u) * e_{k+1}(u)`. -/
theorem newton_log_concave : ∀ (u : List ℝ), (∀ y ∈ u, 0 < y) →
    ∀ k : ℤ, 1 ≤ k → k ≤ (u.length : ℤ) - 1 →
      listElemSymm u (k - 1) * listElemSymm u (k + 1) < (listElemSymm u k) ^ 2
  | [], _, k, hk1, hkl => by simp at hkl; omega
  | x :: xs, hu, k, hk1, hkl => by
    have hx : 0 < x := hu x (by simp)
    have hxs : ∀ y ∈ xs, 0 < y := fun y hy => hu y (by simp [hy])
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at hkl
    have ih := newton_log_concave xs hxs
    -- Key identity: `(e'_k)^2 - e'_{k-1} e'_{k+1} = (e_k^2 - e_{k-1} e_{k+1}) + x(e_k e_{k-1} - e_{k-2} e_{k+1}) + x^2(e_{k-1}^2 - e_{k-2} e_k)`
    have hid : (listElemSymm (x :: xs) k) ^ 2 -
        listElemSymm (x :: xs) (k - 1) * listElemSymm (x :: xs) (k + 1) =
        ((listElemSymm xs k) ^ 2 - listElemSymm xs (k - 1) * listElemSymm xs (k + 1)) +
        x * (listElemSymm xs k * listElemSymm xs (k - 1) -
             listElemSymm xs (k - 2) * listElemSymm xs (k + 1)) +
        x ^ 2 * ((listElemSymm xs (k - 1)) ^ 2 - listElemSymm xs (k - 2) * listElemSymm xs k) := by
      simp only [listElemSymm_cons]
      have hsub : k - 1 - 1 = k - 2 := by ring
      have hadd : k + 1 - 1 = k := by ring
      rw [hsub, hadd]
      ring
    suffices hpos : 0 < (listElemSymm (x :: xs) k) ^ 2 -
        listElemSymm (x :: xs) (k - 1) * listElemSymm (x :: xs) (k + 1) by linarith
    rw [hid]
    have h_mid : 0 ≤ listElemSymm xs k * listElemSymm xs (k - 1) -
        listElemSymm xs (k - 2) * listElemSymm xs (k + 1) := by
      by_cases hk2 : k < 2
      · have hneg : listElemSymm xs (k - 2) = 0 := listElemSymm_zero_of_neg xs (by omega)
        rw [hneg, zero_mul, sub_zero]
        exact mul_nonneg (listElemSymm_nonneg xs hxs k) (listElemSymm_nonneg xs hxs (k - 1))
      · by_cases hk_top : k = xs.length
        · have hgt : listElemSymm xs (k + 1) = 0 := listElemSymm_zero_of_gt xs (by omega)
          rw [hgt, mul_zero, sub_zero]
          exact mul_nonneg (listElemSymm_nonneg xs hxs k) (listElemSymm_nonneg xs hxs (k - 1))
        · have hk_le : k ≤ (xs.length : ℤ) - 1 := by omega
          have hk1_le : k - 1 ≤ (xs.length : ℤ) - 1 := by omega
          have hA := ih k hk1 hk_le
          have hB := ih (k - 1) (by omega) hk1_le
          have hsub1 : k - 1 - 1 = k - 2 := by ring
          have hadd1 : k - 1 + 1 = k := by ring
          rw [hsub1, hadd1] at hB
          have hep1 : 0 < listElemSymm xs (k - 1) :=
            listElemSymm_pos xs hxs (k - 1) (by omega) (by omega)
          have hep0 : 0 < listElemSymm xs k :=
            listElemSymm_pos xs hxs k (by omega) (by omega)
          have hprod_lt : listElemSymm xs (k - 2) * listElemSymm xs (k + 1) *
              (listElemSymm xs (k - 1) * listElemSymm xs k) <
              (listElemSymm xs k * listElemSymm xs (k - 1)) *
              (listElemSymm xs (k - 1) * listElemSymm xs k) := by
            have h1 : listElemSymm xs (k - 2) * listElemSymm xs k < (listElemSymm xs (k - 1)) ^ 2 := hB
            have h2 : listElemSymm xs (k - 1) * listElemSymm xs (k + 1) < (listElemSymm xs k) ^ 2 := hA
            have hnn1 : 0 ≤ listElemSymm xs (k - 2) * listElemSymm xs k :=
              mul_nonneg (listElemSymm_nonneg xs hxs _) (listElemSymm_nonneg xs hxs _)
            have hnn2 : 0 ≤ listElemSymm xs (k - 1) * listElemSymm xs (k + 1) :=
              mul_nonneg (listElemSymm_nonneg xs hxs _) (listElemSymm_nonneg xs hxs _)
            calc listElemSymm xs (k - 2) * listElemSymm xs (k + 1) *
                  (listElemSymm xs (k - 1) * listElemSymm xs k)
                = (listElemSymm xs (k - 2) * listElemSymm xs k) *
                  (listElemSymm xs (k - 1) * listElemSymm xs (k + 1)) := by ring
              _ < (listElemSymm xs (k - 1)) ^ 2 * (listElemSymm xs k) ^ 2 := by
                  exact mul_lt_mul' h1.le h2 (by positivity) (by positivity)
              _ = (listElemSymm xs k * listElemSymm xs (k - 1)) *
                  (listElemSymm xs (k - 1) * listElemSymm xs k) := by ring
          have hlt : listElemSymm xs (k - 2) * listElemSymm xs (k + 1) <
              listElemSymm xs k * listElemSymm xs (k - 1) :=
            lt_of_mul_lt_mul_right hprod_lt (mul_pos hep1 hep0).le
          linarith
    have h_third : 0 ≤ (listElemSymm xs (k - 1)) ^ 2 -
        listElemSymm xs (k - 2) * listElemSymm xs k := by
      by_cases hk2 : k < 2
      · have hneg : listElemSymm xs (k - 2) = 0 := listElemSymm_zero_of_neg xs (by omega)
        rw [hneg, zero_mul, sub_zero]
        exact sq_nonneg _
      · have hB := ih (k - 1) (by omega) (by omega)
        have hsub1 : k - 1 - 1 = k - 2 := by ring
        have hadd1 : k - 1 + 1 = k := by ring
        rw [hsub1, hadd1] at hB
        linarith
    have h_first : 0 < (listElemSymm xs k) ^ 2 -
        listElemSymm xs (k - 1) * listElemSymm xs (k + 1) := by
      by_cases hk_top : k = xs.length
      · have hgt : listElemSymm xs (k + 1) = 0 := listElemSymm_zero_of_gt xs (by omega)
        rw [hgt, mul_zero, sub_zero]
        exact sq_pos_of_pos (listElemSymm_pos xs hxs k (by omega) (by omega))
      · have hA := ih k hk1 (by omega)
        linarith
    nlinarith [sq_nonneg x]

/-- Far-end occupation probability `p_k` for `w = wLast :: u` (`m = u.length + 1`):
`p_0 = 0`, `p_k = wLast * e_{k-1}(u) / (e_k(u) + wLast * e_{k-1}(u))` for `k ≥ 1`. -/
noncomputable def farProbList (wLast : ℝ) (u : List ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else wLast * listElemSymm u (k - 1 : ℤ) /
    (listElemSymm u k + wLast * listElemSymm u (k - 1 : ℤ))

lemma farProbList_zero (wLast : ℝ) (u : List ℝ) : farProbList wLast u 0 = 0 := by
  simp [farProbList]

lemma farProbList_top (wLast : ℝ) (hw : 0 < wLast) (u : List ℝ) (hu : ∀ y ∈ u, 0 < y) :
    farProbList wLast u (u.length + 1) = 1 := by
  unfold farProbList
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
  have hgt : listElemSymm u ((u.length + 1 : ℕ) : ℤ) = 0 :=
    listElemSymm_zero_of_gt u (by omega)
  have hsub : ((u.length + 1 : ℕ) : ℤ) - 1 = u.length := by omega
  have hpos : 0 < listElemSymm u u.length :=
    listElemSymm_pos u hu u.length (by omega) (le_refl _)
  rw [hgt, hsub, zero_add]
  exact div_self (mul_pos hw hpos).ne'

lemma farProbList_strictMono (wLast : ℝ) (hw : 0 < wLast) (u : List ℝ) (hu : ∀ y ∈ u, 0 < y) :
    StrictMonoOn (farProbList wLast u) { k : ℕ | k ≤ u.length + 1 } := by
  intro a ha b hb hab
  -- Reduce to adjacent steps `k < k + 1` by induction on `b - a`.
  have hadj : ∀ k : ℕ, k ≤ u.length → farProbList wLast u k < farProbList wLast u (k + 1) := by
    intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      rw [farProbList_zero]
      unfold farProbList
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      have h01 : ((0 + 1 : ℕ) : ℤ) - 1 = 0 := by norm_num
      have h01' : ((0 + 1 : ℕ) : ℤ) = 1 := by norm_num
      rw [h01, h01', listElemSymm_zero_idx, mul_one]
      have hnn : 0 ≤ listElemSymm u 1 := listElemSymm_nonneg u hu 1
      exact div_pos hw (by linarith)
    · unfold farProbList
      have hk1_ne : k + 1 ≠ 0 := by omega
      simp only [hk0, hk1_ne, ↓reduceIte]
      have hsub1 : ((k + 1 : ℕ) : ℤ) - 1 = k := by omega
      rw [hsub1]
      set ek0 := listElemSymm u ((k : ℤ) - 1)
      set ek1 := listElemSymm u k
      set ek2 := listElemSymm u (k + 1 : ℕ)
      have hek0_pos : 0 < ek0 := listElemSymm_pos u hu (k - 1) (by omega) (by omega)
      have hek1_pos : 0 < ek1 := listElemSymm_pos u hu k (by omega) (by omega)
      have hden1 : 0 < ek1 + wLast * ek0 := by positivity
      have hden2 : 0 < ek2 + wLast * ek1 := by
        have : 0 ≤ ek2 := listElemSymm_nonneg u hu _
        positivity
      rw [div_lt_div_iff₀ hden1 hden2]
      have hlc : ek0 * ek2 < ek1 ^ 2 := by
        by_cases hk_top : k = u.length
        · have hgt : ek2 = 0 := listElemSymm_zero_of_gt u (by omega)
          rw [hgt, mul_zero]
          exact sq_pos_of_pos hek1_pos
        · exact newton_log_concave u hu k (by omega) (by omega)
      nlinarith
  have hstep : ∀ d : ℕ, ∀ k : ℕ, k + d ≤ u.length + 1 → 0 < d →
      farProbList wLast u k < farProbList wLast u (k + d) := by
    intro d
    induction d with
    | zero => intro k _ hd; omega
    | succ d ih =>
      intro k hkd _
      by_cases hd0 : d = 0
      · subst hd0; exact hadj k (by omega)
      · exact (ih k (by omega) (by omega)).trans (hadj (k + d) (by omega))
  have hdiff : a + (b - a) = b := Nat.add_sub_cancel' hab.le
  have hle : a + (b - a) ≤ u.length + 1 := by rw [hdiff]; exact hb
  rw [← hdiff]
  exact hstep (b - a) a hle (by omega)

end QMA1D
