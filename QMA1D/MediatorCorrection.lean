import QMA1D.CentralRecurrence

/-! The sign and size of the terminal field correction in AI-12, Section 5.2. -/

namespace QMA1D

open Matrix

private theorem listElemSymm_reciprocal (u : List ℝ) (hu : ∀ a ∈ u, a ≠ 0) (k : ℤ) :
    listElemSymm u k = u.prod * listElemSymm (u.map Inv.inv) ((u.length : ℤ) - k) := by
  induction u generalizing k with
  | nil =>
    rcases lt_trichotomy k 0 with h | rfl | h
    · simp [listElemSymm_zero_of_neg _ h, listElemSymm_zero_of_gt [] (k := -k) (by simpa)]
    · simp
    · simp [listElemSymm_zero_of_gt [] (k := k) (by simpa),
        listElemSymm_zero_of_neg [] (k := -k) (by omega)]
  | cons a u ih =>
    have ha := hu a (by simp)
    have hu' : ∀ b ∈ u, b ≠ 0 := fun b hb => hu b (by simp [hb])
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.prod_cons,
      listElemSymm_cons, ih hu' k, ih hu' (k - 1)]
    rw [show (u.length : ℤ) + 1 - k = (u.length : ℤ) - (k - 1) by ring,
      show (u.length : ℤ) - (k - 1) - 1 = (u.length : ℤ) - k by ring]
    field_simp [ha]
    ring

private theorem listElemSymm_one (u : List ℝ) : listElemSymm u 1 = u.sum := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [listElemSymm_cons, ih, show (1 : ℤ) - 1 = 0 by decide, listElemSymm_zero_idx, mul_one]
    exact add_comm _ _

private theorem listElemSymm_two_le_sum_sq (u : List ℝ) (hu : ∀ a ∈ u, 0 < a) :
    listElemSymm u 2 ≤ u.sum ^ 2 := by
  induction u with
  | nil => simp [listElemSymm]
  | cons a u ih =>
    have ha := hu a (by simp)
    have hu' : ∀ b ∈ u, 0 < b := fun b hb => hu b (by simp [hb])
    have hsum : 0 ≤ u.sum := List.sum_nonneg fun b hb => (hu' b hb).le
    rw [listElemSymm_cons, show (2 : ℤ) - 1 = 1 by decide, listElemSymm_one, List.sum_cons]
    nlinarith [ih hu', mul_nonneg ha.le hsum, sq_nonneg a]

private theorem listElemSymm_total (u : List ℝ) :
    (∑ k ∈ Finset.range (u.length + 1), listElemSymm u (k : ℤ)) = (u.map (1 + ·)).prod := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have hA : (∑ k ∈ Finset.range (u.length + 1 + 1), listElemSymm u (k : ℤ)) =
        ∑ k ∈ Finset.range (u.length + 1), listElemSymm u (k : ℤ) := by
      rw [Finset.sum_range_succ, listElemSymm_zero_of_gt u (by omega), add_zero]
    have hB : (∑ k ∈ Finset.range (u.length + 1 + 1), listElemSymm u ((k : ℤ) - 1)) =
        ∑ k ∈ Finset.range (u.length + 1), listElemSymm u (k : ℤ) := by
      rw [Finset.sum_range_succ']
      simp [listElemSymm_zero_of_neg u (k := -1) (by decide)]
    simp only [List.length_cons, listElemSymm_cons, Finset.sum_add_distrib, ← Finset.mul_sum,
      hA, hB, ih, List.map_cons, List.prod_cons]
    ring

private theorem list_prod_one_add_le_inv (u : List ℝ) (hu : ∀ a ∈ u, 0 < a) (h : u.sum < 1) :
    (u.map (1 + ·)).prod ≤ (1 - u.sum)⁻¹ := by
  induction u with
  | nil => simp
  | cons a u ih =>
    have ha := hu a (by simp)
    have hu' : ∀ b ∈ u, 0 < b := fun b hb => hu b (by simp [hb])
    have hsum : 0 ≤ u.sum := List.sum_nonneg fun b hb => (hu' b hb).le
    simp only [List.sum_cons] at h
    have hsub : u.sum < 1 := by linarith
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    refine (mul_le_mul_of_nonneg_left (ih hu' hsub) (by linarith)).trans ?_
    rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [sq_nonneg a, mul_nonneg ha.le hsum]

private theorem listElemSymm_terminal_tail (xs : List ℝ) (hx : ∀ a ∈ xs, 0 < a)
    (hsmall : xs.sum < 1 / 16) :
    (∑ i : Fin xs.length, listElemSymm (1 :: 1 :: xs) ((i.val : ℤ) + 3)) < 4 / 15 := by
  let w : List ℝ := 1 :: 1 :: xs
  have htotal : (∑ i : Fin (xs.length + 3), listElemSymm w (i.val : ℤ)) =
      4 * (xs.map (1 + ·)).prod := by
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => listElemSymm w (k : ℤ))]
    have h := listElemSymm_total w
    change (∑ k ∈ Finset.range (xs.length + 3), listElemSymm w (k : ℤ)) = _ at h
    rw [h]
    simp only [w, List.map_cons, List.prod_cons]
    ring
  have hprefix : (4 : ℝ) ≤ listElemSymm w 0 + listElemSymm w 1 + listElemSymm w 2 := by
    have hxs2 := listElemSymm_nonneg xs hx 2
    have hsum : 0 ≤ xs.sum := List.sum_nonneg fun a ha => (hx a ha).le
    simp only [listElemSymm_zero_idx, listElemSymm_one, w, List.sum_cons, listElemSymm_cons,
      one_mul, show (2 : ℤ) - 1 = 1 by decide]
    linarith
  have hsplit : (∑ i : Fin (xs.length + 3), listElemSymm w (i.val : ℤ)) =
      listElemSymm w 0 + listElemSymm w 1 + listElemSymm w 2 +
        ∑ i : Fin xs.length, listElemSymm w ((i.val : ℤ) + 3) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Nat.cast_zero, Nat.cast_add, Nat.cast_one]
    simp only [zero_add]
    rw [show (1 : ℤ) + 1 = 2 by decide]
    have hs (i : Fin xs.length) :
        ((i.val : ℤ) + 1) + 1 + 1 = (i.val : ℤ) + 3 := by ring
    simp_rw [hs]
    abel
  have hprod := list_prod_one_add_le_inv xs hx (by linarith : xs.sum < 1)
  have hstrict : (1 - xs.sum)⁻¹ < (16 / 15 : ℝ) := by
    rw [← one_div, div_lt_iff₀ (by linarith)]
    linarith
  change (∑ i : Fin xs.length, listElemSymm w ((i.val : ℤ) + 3)) < _
  linarith [hprod.trans_lt hstrict]

/-- The forced correction to the top occupation diagonal of the mediator ladder. -/
noncomputable def terminalFieldCorrection (w : List ℝ) : ℝ :=
  (∑ r ∈ Finset.range w.length, (-1 : ℝ) ^ r *
    (listElemSymm w.tail (r : ℤ) ^ 2 / listElemSymm w (r : ℤ))) /
      ((-1 : ℝ) ^ w.length * listElemSymm w (w.length : ℤ))

noncomputable def centralTerminalCorrection (D : ℕ) : ℝ :=
  terminalFieldCorrection (List.ofFn (centralWeight D))

private noncomputable def reciprocalTerm (xs : List ℝ) (r : ℕ) : ℝ :=
  (-1 : ℝ) ^ r * (listElemSymm (1 :: xs) ((xs.length : ℤ) + 1 - r) ^ 2 /
    listElemSymm (1 :: 1 :: xs) ((xs.length : ℤ) + 2 - r))

private theorem reciprocalTerm_lower (xs : List ℝ) (hx : ∀ a ∈ xs, 0 < a) (r : ℕ) :
    -listElemSymm (1 :: 1 :: xs) ((xs.length : ℤ) + 2 - r) ≤ reciprocalTerm xs r := by
  let k := (xs.length : ℤ) + 2 - r
  let b := listElemSymm (1 :: xs) (k - 1)
  let e := listElemSymm (1 :: 1 :: xs) k
  have hw : ∀ a ∈ (1 :: xs : List ℝ), 0 < a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact zero_lt_one
    · exact hx a ha
  have hb : 0 ≤ b := listElemSymm_nonneg _ hw _
  have hbe : b ≤ e := by
    have h := listElemSymm_nonneg _ hw k
    change b ≤ listElemSymm (1 :: xs) k + 1 * b
    linarith
  have he : 0 ≤ e := hb.trans hbe
  have hr : b ^ 2 / e ≤ e := by
    rcases he.eq_or_lt with he0 | hepos
    · rw [← he0, div_zero]
    · apply (div_le_iff₀ hepos).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hbe) (add_nonneg he hb)]
  have hk : (xs.length : ℤ) + 1 - r = k - 1 := by dsimp [k]; ring
  rw [reciprocalTerm, hk]
  change -e ≤ (-1 : ℝ) ^ r * (b ^ 2 / e)
  rcases neg_one_pow_eq_or ℝ r with h | h <;> rw [h]
  · linarith [div_nonneg (sq_nonneg b) he]
  · linarith

private theorem reciprocalTerm_sum_lower (xs : List ℝ) (hx : ∀ a ∈ xs, 0 < a)
    (hsmall : xs.sum < 1 / 16) :
    -(4 / 15 : ℝ) < ∑ r ∈ Finset.range xs.length, reciprocalTerm xs r := by
  have hsum := Finset.sum_le_sum (s := Finset.range xs.length) (fun r _ => reciprocalTerm_lower xs hx r)
  rw [Finset.sum_neg_distrib] at hsum
  have hreindex :
      (∑ r ∈ Finset.range xs.length, listElemSymm (1 :: 1 :: xs) ((xs.length : ℤ) + 2 - r)) =
        ∑ i : Fin xs.length, listElemSymm (1 :: 1 :: xs) ((i.val : ℤ) + 3) := by
    let e := listElemSymm (1 :: 1 :: xs)
    let f (i : Fin xs.length) := e ((xs.length : ℤ) + 2 - i.val)
    rw [← Fin.sum_univ_eq_sum_range (fun r => e ((xs.length : ℤ) + 2 - r))]
    change (∑ i, f i) = _
    rw [← Equiv.sum_comp Fin.revPerm f]
    refine Finset.sum_congr rfl fun i _ => congrArg e ?_
    change (xs.length : ℤ) + 2 - (i.rev.val : ℤ) = (i.val : ℤ) + 3
    rw [Fin.val_rev]
    have hi := i.isLt
    omega
  rw [hreindex] at hsum
  linarith [listElemSymm_terminal_tail xs hx hsmall]

private theorem reciprocalTerm_last_two (xs : List ℝ) (hx : ∀ a ∈ xs, 0 < a)
    (heven : Even xs.length) :
    (1 / 2 : ℝ) ≤ reciprocalTerm xs xs.length + reciprocalTerm xs (xs.length + 1) := by
  have hsum : 0 ≤ xs.sum := List.sum_nonneg fun a ha => (hx a ha).le
  have h2 := listElemSymm_nonneg xs hx 2
  have hb1 : listElemSymm (1 :: xs) 1 = 1 + xs.sum := listElemSymm_one _
  have he1 : listElemSymm (1 :: 1 :: xs) 1 = 2 + xs.sum := by
    rw [listElemSymm_one, List.sum_cons, List.sum_cons]
    ring
  have he2 : listElemSymm (1 :: 1 :: xs) 2 = 1 + 2 * xs.sum + listElemSymm xs 2 := by
    rw [listElemSymm_cons, show (2 : ℤ) - 1 = 1 by decide, hb1, listElemSymm_cons,
      show (2 : ℤ) - 1 = 1 by decide, listElemSymm_one xs]
    ring
  have hpenult : reciprocalTerm xs xs.length =
      (1 + xs.sum) ^ 2 / (1 + 2 * xs.sum + listElemSymm xs 2) := by
    unfold reciprocalTerm
    rw [heven.neg_one_pow, one_mul, add_sub_cancel_left, add_sub_cancel_left, hb1, he2]
  have hlast : reciprocalTerm xs (xs.length + 1) = -(1 / (2 + xs.sum)) := by
    have hb : (xs.length : ℤ) + 1 - ((xs.length + 1 : ℕ) : ℤ) = 0 := by omega
    have he : (xs.length : ℤ) + 2 - ((xs.length + 1 : ℕ) : ℤ) = 1 := by omega
    unfold reciprocalTerm
    rw [pow_succ, heven.neg_one_pow, one_mul, hb, he, listElemSymm_zero_idx, one_pow, he1, neg_one_mul]
  have hpl : 1 ≤ (1 + xs.sum) ^ 2 / (1 + 2 * xs.sum + listElemSymm xs 2) := by
    rw [le_div_iff₀ (by linarith), one_mul]
    linarith [listElemSymm_two_le_sum_sq xs hx]
  have htl : 1 / (2 + xs.sum) ≤ (1 / 2 : ℝ) := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  rw [hpenult, hlast]
  linarith

private theorem terminalFieldCorrection_gt_of_interior (u : List ℝ) (hu : ∀ a ∈ u, 0 < a)
    (heven : Even u.length) (hsmall : (u.map Inv.inv).sum < 1 / 16) :
    7 / 30 < terminalFieldCorrection (1 :: (u ++ [1])) := by
  let ws : List ℝ := 1 :: (u ++ [1])
  let xs := u.map Inv.inv
  let W := u.prod
  have hW : 0 < W := List.prod_pos hu
  have hx : ∀ a ∈ xs, 0 < a := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact inv_pos.mpr (hu b hb)
  have hxs : xs.length = u.length := List.length_map _
  have hwlen : ws.length = xs.length + 2 := by simp [ws, hxs, Nat.add_assoc]
  have hpositive_tail : ∀ a ∈ u ++ [1], 0 < a := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hu a ha
    · rw [List.mem_singleton.mp ha]
      exact zero_lt_one
  have hpositive : ∀ a ∈ ws, 0 < a := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact zero_lt_one
    · exact hpositive_tail a ha
  have hlast (l : List ℝ) (k : ℤ) : listElemSymm (l ++ [1]) k = listElemSymm (1 :: l) k :=
    (listElemSymm_append_last l 1 k).trans (listElemSymm_cons 1 l k).symm
  have hb (k : ℤ) : listElemSymm ws.tail k =
      W * listElemSymm (1 :: xs) ((xs.length : ℤ) + 1 - k) := by
    change listElemSymm (u ++ [1]) k = _
    rw [listElemSymm_reciprocal _ (fun a ha => (hpositive_tail a ha).ne')]
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, List.map_append,
      List.map_cons, List.map_nil, inv_one, List.length_append, List.length_singleton,
      Nat.cast_add, Nat.cast_one, ← hxs]
    change W * listElemSymm (xs ++ [1]) _ = _
    rw [hlast]
  have he (k : ℤ) : listElemSymm ws k =
      W * listElemSymm (1 :: 1 :: xs) ((xs.length : ℤ) + 2 - k) := by
    rw [listElemSymm_reciprocal _ (fun a ha => (hpositive a ha).ne'), hwlen]
    simp only [ws, List.prod_cons, List.prod_append, List.prod_nil, one_mul, mul_one, List.map_cons,
      List.map_append, List.map_nil, inv_one, Nat.cast_add, Nat.cast_ofNat]
    change W * listElemSymm ((1 :: xs) ++ [1]) _ = _
    rw [hlast]
  have htop : listElemSymm ws ((xs.length + 2 : ℕ) : ℤ) = W := by
    rw [he]
    simp only [Nat.cast_add, Nat.cast_ofNat, sub_self, listElemSymm_zero_idx, mul_one]
  have hEven : Even xs.length := by simpa only [hxs]
  have hSign : (-1 : ℝ) ^ (xs.length + 2) = 1 := (hEven.add (by decide)).neg_one_pow
  have hterm (r : ℕ) (hr : r < xs.length + 2) :
      ((-1 : ℝ) ^ r * (listElemSymm ws.tail (r : ℤ) ^ 2 / listElemSymm ws (r : ℤ))) / W =
        reciprocalTerm xs r := by
    rw [reciprocalTerm, hb, he]
    have hp : ∀ a ∈ (1 :: 1 :: xs : List ℝ), 0 < a := by
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | rfl | ha
      · exact zero_lt_one
      · exact zero_lt_one
      · exact hx a ha
    have hden := listElemSymm_pos _ hp ((xs.length : ℤ) + 2 - r) (by omega)
      (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; omega)
    field_simp [hW.ne', hden.ne']
  have hsum (f : ℕ → ℝ) :
      (∑ r ∈ Finset.range (xs.length + 2), f r) / W =
        ∑ r ∈ Finset.range (xs.length + 2), f r / W := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  change 7 / 30 < terminalFieldCorrection ws
  rw [terminalFieldCorrection, hwlen, hSign, one_mul, htop, hsum]
  rw [Finset.sum_congr rfl fun r hr => hterm r (Finset.mem_range.mp hr)]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  linarith [reciprocalTerm_sum_lower xs hx hsmall, reciprocalTerm_last_two xs hx hEven]

private def centralInteriorWeight (n : ℕ) (j : Fin n) : ℝ :=
  centralWeight (n + 2) j.castSucc.succ

private theorem centralWeight_list (n : ℕ) :
    List.ofFn (centralWeight (n + 2)) = (1 : ℝ) :: (List.ofFn (centralInteriorWeight n) ++ [1]) := by
  have hfirst : centralWeight (n + 2) 0 = 1 := by simp [centralWeight]
  have hlast : centralWeight (n + 2) (Fin.last n).succ = 1 := by
    simp [centralWeight]
  rw [List.ofFn_succ, List.ofFn_succ', List.concat_eq_append, hfirst]
  change _ :: (_ ++ [centralWeight (n + 2) (Fin.last n).succ]) = _
  rw [hlast]
  rfl

private theorem centralInteriorWeight_bound (n : ℕ) (j : Fin n) :
    (16 : ℝ) * ((n : ℝ) + 2) ^ 2 ≤ centralInteriorWeight n j := by
  have hne : j.val + 1 + 1 ≠ n + 2 := by have := j.isLt; omega
  have heq : centralInteriorWeight n j = ((4 * (n + 2) + (j.val + 1) + 1 : ℕ) : ℝ) ^ 2 := by
    simp only [centralInteriorWeight, centralWeight, Fin.val_succ, Fin.val_castSucc]
    rw [ite_eq_right (not_or.mpr ⟨by omega, hne⟩)]
  rw [heq]
  have hle : ((4 * (n + 2) : ℕ) : ℝ) ≤ ((4 * (n + 2) + (j.val + 1) + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 4 * (n + 2) ≤ 4 * (n + 2) + (j.val + 1) + 1 by omega)
  calc
    _ = ((4 * (n + 2) : ℕ) : ℝ) ^ 2 := by push_cast; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hle _

private theorem centralInterior_reciprocal_small (n : ℕ) :
    ((List.ofFn (centralInteriorWeight n)).map Inv.inv).sum < 1 / 16 := by
  let B : ℝ := 16 * ((n : ℝ) + 2) ^ 2
  have hB : 0 < B := by dsimp [B]; positivity
  rw [List.map_ofFn, List.sum_ofFn]
  have hle : (∑ j : Fin n, (centralInteriorWeight n j)⁻¹) ≤ n / B := by
    calc
      _ ≤ ∑ _j : Fin n, B⁻¹ := Finset.sum_le_sum fun j _ =>
        inv_anti₀ hB (centralInteriorWeight_bound n j)
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  refine hle.trans_lt ((div_lt_iff₀ hB).mpr ?_)
  dsimp only [B]
  nlinarith [sq_nonneg (n : ℝ)]

/-- AI-12's interior weights give the stated strict lower bound on the forced
terminal field correction for the even-length mediator. -/
theorem centralTerminalCorrection_gt (n : ℕ) (heven : Even n) :
    7 / 30 < centralTerminalCorrection (n + 2) := by
  rw [centralTerminalCorrection, centralWeight_list n]
  apply terminalFieldCorrection_gt_of_interior
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact centralWeight_pos _ _
  · rw [List.length_ofFn]
    exact heven
  · exact centralInterior_reciprocal_small n

private theorem centralTerminalCorrection_at_length (D n : ℕ) (hD : n + 2 = D) (heven : Even n) :
    7 / 30 < centralTerminalCorrection D := by
  subst D
  exact centralTerminalCorrection_gt n heven

section
attribute [local irreducible] centralTerminalCorrection

theorem centralTerminalCorrection_4096_gt : 7 / 30 < centralTerminalCorrection 4096 := by
  have heven : Even (4094 : ℕ) := Nat.even_iff.mpr (by norm_num)
  have hD : (4094 : ℕ) + 2 = 4096 := by norm_num
  exact centralTerminalCorrection_at_length 4096 4094 hD heven

end

theorem centralLadder_normSq {D r : ℕ} (hr : r < D) :
    let w := List.ofFn (centralWeight D)
    Complex.normSq (centralLadder D r) =
      listElemSymm w.tail (r : ℤ) ^ 2 /
        (listElemSymm w (r : ℤ) * listElemSymm w ((r : ℤ) + 1)) := by
  let w := List.ofFn (centralWeight D)
  have hw : ∀ a ∈ w, 0 < a := by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact centralWeight_pos D j
  have hp (k : ℤ) (hk : 0 ≤ k) (hle : k ≤ D) : 0 < listElemSymm w k :=
    listElemSymm_pos w hw k hk (by simpa only [w, List.length_ofFn])
  have he := hp r (by omega) (by omega)
  have he' := hp ((r : ℤ) + 1) (by omega) (by omega)
  dsimp only
  rw [centralLadder, Complex.normSq_ofReal, ← pow_two, div_pow, Real.sq_sqrt (mul_pos he he').le]

/-- The diagonal of the full ladder square with the forced terminal correction. -/
noncomputable def centralCorrectedDiagonal (D : ℕ) (k : Fin (D + 1)) : ℝ :=
  (if 0 < k.val then Complex.normSq (centralLadder D (k.val - 1)) else 0) +
    if k = Fin.last D then centralTerminalCorrection D else 0

/-- The corrected full ladder square obeys the physical longitudinal-field hyperplane. -/
theorem centralCorrectedDiagonal_hyperplane (D : ℕ) :
    let w := List.ofFn (centralWeight D)
    ∑ k : Fin (D + 1), (-1 : ℝ) ^ k.val * listElemSymm w (k.val : ℤ) *
      centralCorrectedDiagonal D k = 0 := by
  let w := List.ofFn (centralWeight D)
  let e (r : ℤ) := listElemSymm w r
  let b (r : ℤ) := listElemSymm w.tail r
  let v := centralTerminalCorrection D
  have hw : ∀ a ∈ w, 0 < a := by
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    exact centralWeight_pos D j
  have hp (k : ℤ) (hk : 0 ≤ k) (hle : k ≤ D) : 0 < e k :=
    listElemSymm_pos w hw k hk (by simpa only [w, List.length_ofFn])
  have hterm (i : Fin D) :
      (-1 : ℝ) ^ i.succ.val * e (i.succ.val : ℤ) * Complex.normSq (centralLadder D i.val) =
        -((-1 : ℝ) ^ i.val * (b (i.val : ℤ) ^ 2 / e (i.val : ℤ))) := by
    have he := hp i.val (by omega) (by omega)
    have he' := hp ((i.val : ℤ) + 1) (by omega) (by have := i.isLt; omega)
    have hf := centralLadder_normSq i.isLt
    change Complex.normSq (centralLadder D i.val) =
      b (i.val : ℤ) ^ 2 / (e (i.val : ℤ) * e ((i.val : ℤ) + 1)) at hf
    rw [hf, Fin.val_succ, Nat.cast_add, Nat.cast_one, pow_succ]
    field_simp [he.ne', he'.ne']
  let ℓ (k : Fin (D + 1)) := (-1 : ℝ) ^ k.val * e (k.val : ℤ)
  have hdiag :
      (∑ k : Fin (D + 1), ℓ k *
        (if 0 < k.val then Complex.normSq (centralLadder D (k.val - 1)) else 0)) =
      -(∑ i : Fin D, (-1 : ℝ) ^ i.val * (b (i.val : ℤ) ^ 2 / e (i.val : ℤ))) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, lt_self_iff_false, ite_false, mul_zero, zero_add, Fin.val_succ,
      Nat.zero_lt_succ, ite_true, Nat.add_sub_cancel]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => hterm i
  have htop : (∑ k : Fin (D + 1), ℓ k * (if k = Fin.last D then v else 0)) =
      ∑ i : Fin D, (-1 : ℝ) ^ i.val * (b (i.val : ℤ) ^ 2 / e (i.val : ℤ)) := by
    rw [Finset.sum_eq_single (Fin.last D), ite_eq_left rfl]
    · have hden : ℓ (Fin.last D) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (hp D (by omega) le_rfl).ne'
      have hv : v =
          (∑ i : Fin D, (-1 : ℝ) ^ i.val * (b (i.val : ℤ) ^ 2 / e (i.val : ℤ))) / ℓ (Fin.last D) := by
        unfold v centralTerminalCorrection terminalFieldCorrection
        rw [List.length_ofFn, Fin.sum_univ_eq_sum_range
          (fun i : ℕ => (-1 : ℝ) ^ i * (b (i : ℤ) ^ 2 / e (i : ℤ)))]
        rfl
      rw [hv, mul_comm, div_mul_cancel₀ _ hden]
    · intro k _ hne
      rw [ite_eq_right hne, mul_zero]
    · simp
  change ∑ k, ℓ k * centralCorrectedDiagonal D k = 0
  unfold centralCorrectedDiagonal
  simp only [mul_add, Finset.sum_add_distrib]
  rw [hdiag, ← show v = centralTerminalCorrection D from rfl, htop, neg_add_cancel]

/-- The raising column of each nonterminal row gives the full occupation lowering matrix. -/
noncomputable def centralOccupationLadder (D : ℕ) (f : ℕ → ℂ) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ :=
  Matrix.of fun r s => if s.val = r.val + 1 then f r.val else 0

/-- The row comparison and its terminal term are precisely the ladder square
and the forced top-occupation field. -/
theorem centralPhysical_eq_ladderSquare (D : ℕ) (f : ℕ → ℂ) (z : ℂ) (v : ℝ) :
    let F := centralOccupationLadder D f
    let B := F + z • (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ)
    centralPhysical D f z v = Bᴴ * B +
      Matrix.diagonal (fun k => if k = Fin.last D then (v : ℂ) else 0) := by
  dsimp only
  let F := centralOccupationLadder D f
  let B := F + z • (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ)
  have hrow (r : Fin D) (s : Fin (D + 1)) : B r.castSucc s = centralRows D f z r s := by
    have hs : s.val = r.val + 1 ↔ s = r.succ :=
      ⟨fun h => Fin.ext (by simpa only [Fin.val_succ] using h), fun h => congrArg Fin.val h⟩
    simp only [B, F, centralOccupationLadder, centralRows, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, Fin.val_castSucc, smul_eq_mul, hs, mul_ite, mul_one, mul_zero]
    rw [add_comm]
    simp [eq_comm]
  have hlast (s : Fin (D + 1)) : B (Fin.last D) s = if s = Fin.last D then z else 0 := by
    have hs : s.val ≠ D + 1 := Nat.ne_of_lt s.isLt
    simp [B, F, centralOccupationLadder, Matrix.one_apply, hs, mul_ite, eq_comm]
  change centralPhysical D f z v =
    Bᴴ * B + Matrix.diagonal (fun k => if k = Fin.last D then (v : ℂ) else 0)
  ext i j
  simp only [centralPhysical, centralComparison, Matrix.add_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  rw [Fin.sum_univ_castSucc (fun r : Fin (D + 1) => star (B r i) * B r j)]
  simp only [hrow, hlast]
  by_cases hi : i = Fin.last D
  · subst i
    by_cases hj : j = Fin.last D
    · subst j
      simp [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_add]
      ring
    · simp [hj, Ne.symm hj]
  · simp [hi]

set_option maxHeartbeats 400000 in
/-- Splitting the drive into its real and imaginary parts isolates the two
nearest-neighbor contact terms and the two independent diagonal shifts. -/
theorem centralPhysical_eq_driveTerms (D : ℕ) (f : ℕ → ℂ) (a b v : ℝ) :
    let F := centralOccupationLadder D f
    centralPhysical D f ((a : ℂ) + Complex.I * (b : ℂ)) v =
      Fᴴ * F + Matrix.diagonal (fun k => if k = Fin.last D then (v : ℂ) else 0) +
        (a : ℂ) • (F + Fᴴ) + (b : ℂ) • ((-Complex.I) • F + Complex.I • Fᴴ) +
        ((a ^ 2 + b ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ) := by
  dsimp only
  let F := centralOccupationLadder D f
  let P : Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ :=
    Matrix.diagonal (fun k => if k = Fin.last D then (v : ℂ) else 0)
  let z : ℂ := (a : ℂ) + Complex.I * (b : ℂ)
  have hstar : star z = (a : ℂ) - Complex.I * (b : ℂ) := by
    simp [z, sub_eq_add_neg]
  have hnorm : star z * z = ((a ^ 2 + b ^ 2 : ℝ) : ℂ) := by
    calc
      _ = (Complex.normSq z : ℂ) := (Complex.normSq_eq_conj_mul_self (z := z)).symm
      _ = _ := by
        congr 1
        simp [z, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  have hExpand :
      (F + z • 1)ᴴ * (F + z • 1) =
        (Fᴴ * F + z • Fᴴ) + (star z • F + (star z * z) • 1) := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
      smul_add, smul_smul]
  change centralPhysical D f z v = Fᴴ * F + P +
    (a : ℂ) • (F + Fᴴ) + (b : ℂ) • ((-Complex.I) • F + Complex.I • Fᴴ) +
    ((a ^ 2 + b ^ 2 : ℝ) : ℂ) • 1
  rw [centralPhysical_eq_ladderSquare]
  change (F + z • 1)ᴴ * (F + z • 1) + P = _
  rw [hExpand, hnorm, hstar]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, z]
  ring

end QMA1D
