import QMA1D.WeightedRationalFields

/-! Rational longitudinal synthesis with the two repeated endpoint weights. -/

namespace QMA1D

open Polynomial

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- The first endpoint carries the common coefficient of the two equivalent endpoints. -/
def weightedEndpointFieldRat (w : List ℕ) (d : Fin (w.length+1) → ℚ) (j : Fin w.length) : ℚ :=
  if j.val=0 then
    (weightedTargetRat w d 1-d 0*((w.map (fun v => (1 : ℚ)+(v : ℚ))).prod)-
      ∑ i : Fin w.length, if 0 < i.val ∧ i.val + 1 < w.length then
        weightedFieldAtRootRat w d i*weightedOccEvalRat w i 1 else 0)/weightedOccEvalRat w j 1
  else if j.val+1=w.length then 0 else weightedFieldAtRootRat w d j

noncomputable section

private theorem listPoly_erase_factor (u : List ℝ) (j : Fin u.length) :
    listPoly u = (1+C (u.get j)*X)*listPoly (u.eraseIdx j.val) := by
  induction u with
  | nil => exact Fin.elim0 j
  | cons x u ih =>
    obtain ⟨j,hj⟩ := j
    cases j with
    | zero => simp [listPoly_cons]
    | succ j =>
      rw [List.eraseIdx_cons_succ,List.get_cons_succ,listPoly_cons x (u.eraseIdx j),listPoly_cons x u]
      rw [ih ⟨j,Nat.lt_of_succ_lt_succ hj⟩]
      ring

private theorem occPoly_eq_of_weight_eq (u : List ℝ) (j l : Fin u.length) (h : u.get j=u.get l) :
    occPoly u j=occPoly u l := by
  have hP : (1+C (u.get j)*X)≠0 := by
    intro hZ
    have h₀ := congrArg (Polynomial.eval (0 : ℝ)) hZ
    simpa using h₀
  have h₁ := (listPoly_erase_factor u j).symm.trans (listPoly_erase_factor u l)
  rw [← h] at h₁
  have h₂ := mul_left_cancel₀ hP h₁
  simp only [occPoly,h,h₂]

private theorem occProbList_eq_of_weight_eq (u : List ℝ) (j l : Fin u.length) (h : u.get j=u.get l)
    (k : Fin (u.length+1)) : occProbList u j k=occProbList u l k := by
  have hP := congrArg (fun p : ℝ[X] => p.coeff k.val) (occPoly_eq_of_weight_eq u j l h)
  rw [occPoly_coeff,occPoly_coeff] at hP
  unfold occProbList
  split_ifs with hk
  · rfl
  · simp only [hk,if_false] at hP
    rw [hP]

private theorem occEval_at_one_pos (u : List ℝ) (j : Fin u.length) (h : ∀ v∈u, 0<v) :
    0<(occPoly u j).eval 1 := by
  rw [occPoly,eval_mul,eval_mul,eval_C,eval_X,mul_one,listPoly_eval_eq_prod]
  refine mul_pos (h _ (List.get_mem u j)) (List.prod_pos ?_)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  have hy' := h y (List.eraseIdx_subset hy)
  linarith

private theorem occEval_unique_root_nonzero (u : List ℝ) (j : Fin u.length) (h : ∀ v∈u, 0<v)
    (hUnique : ∀ i : Fin u.length, u.get i=u.get j → i=j) :
    (occPoly u j).eval (-(u.get j)⁻¹)≠0 := by
  have hj : 0<u.get j := h _ (List.get_mem u j)
  unfold occPoly
  rw [eval_mul,eval_mul,eval_C,eval_X,mul_neg,mul_inv_cancel₀ hj.ne',neg_one_mul,neg_ne_zero]
  refine listPoly_eval_ne_zero_of_pos (fun y hy => h y (List.eraseIdx_subset hy)) ?_
  intro y hy he
  have hEq : y=u.get j := by
    have hP := (div_eq_iff hj.ne').mp (show y/(u.get j)=1 by
      rw [div_eq_mul_inv]
      rw [mul_neg] at he
      linarith)
    simpa only [one_mul] using hP
  subst y
  obtain ⟨i,hi,he⟩ := (mem_eraseIdx_iff_exists_ne u j (u.get j)).mp hy
  exact hi (hUnique i he)

/-- The rational endpoint formula reproduces any longitudinal target in the span of the
weighted occupations. The first and last weights agree and every interior weight is unique. -/
theorem weightedEndpointFieldRat_exact (w : List ℕ) (hw : 2≤w.length)
    (hPos : ∀ v∈w, 0<v) (hEnds : w[0]=w[w.length-1])
    (hUnique : ∀ j : Fin w.length, 0<j.val → j.val+1<w.length →
      ∀ i : Fin w.length, w[i.val]=w[j.val] → i=j)
    (d : Fin (w.length+1) → ℚ) (c₀ : ℝ) (c : Fin w.length → ℝ)
    (h : let u := w.map (fun v : ℕ => (v : ℝ))
      ∀ k : Fin (w.length+1), (d k : ℝ)=c₀+∑ j : Fin w.length, c j*
        occProbList u ⟨j.val,by dsimp only [u]; simpa only [List.length_map] using j.isLt⟩
          ⟨k.val,by dsimp only [u]; simpa only [List.length_map] using k.isLt⟩) :
    let u := w.map (fun v : ℕ => (v : ℝ))
    ∀ k : Fin (w.length+1), (d k : ℝ)=(d 0 : ℝ)+∑ j : Fin w.length, (weightedEndpointFieldRat w d j : ℝ)*
      occProbList u ⟨j.val,by dsimp only [u]; simpa only [List.length_map] using j.isLt⟩
        ⟨k.val,by dsimp only [u]; simpa only [List.length_map] using k.isLt⟩ := by
  let u := w.map (fun v : ℕ => (v : ℝ))
  have hU : u.length=w.length := List.length_map _
  let e : Fin w.length ≃ Fin u.length := finCongr hU.symm
  let E : Fin (w.length+1) ≃ Fin (u.length+1) := finCongr (congrArg (·+1) hU.symm)
  let l : Fin w.length := ⟨0,by omega⟩
  let r : Fin w.length := ⟨w.length-1,by omega⟩
  have hlr : l≠r := fun hh => by have hval := congrArg Fin.val hh; dsimp only [l,r] at hval; omega
  have hP : ∀ v∈u, 0<v := by
    intro v hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    exact_mod_cast hPos b hb
  have hWeight (i : Fin w.length) : u.get (e i)=(w[i.val] : ℝ) := by
    simp only [u,e,finCongr_apply,Fin.val_cast,List.get_eq_getElem,List.getElem_map]
  have hEqual : u.get (e l)=u.get (e r) := by rw [hWeight,hWeight]; exact congrArg Nat.cast hEnds
  have hScalar : c₀=(d 0 : ℝ) := by
    have h0 := h 0
    simpa only [occProbList,Fin.val_zero,ite_true,mul_zero,Finset.sum_const_zero,add_zero] using h0.symm
  have hTarget (z : ℚ) : (weightedTargetRat w d z : ℝ)=c₀*(listPoly u).eval (z : ℝ)+
      ∑ j : Fin w.length, c j*(occPoly u (e j)).eval (z : ℝ) := weightedTargetRat_evaluate w d c₀ c hPos h z
  have hRoot (j : Fin w.length) (hj : 0<j.val) (hj' : j.val+1<w.length) :
      (weightedFieldAtRootRat w d j : ℝ)=c j := by
    let z := -((w[j.val] : ℚ)⁻¹)
    have hz : (z : ℝ)=-(u.get (e j))⁻¹ := by simp only [z,hWeight,Rat.cast_neg,Rat.cast_inv,Rat.cast_natCast]
    have he := hTarget z
    rw [hz,listPoly_eval_zero_of_mem (List.get_mem u (e j)) (hP _ (List.get_mem u (e j))).ne',
      mul_zero,zero_add,Finset.sum_eq_single j] at he
    · have hJ : ∀ i : Fin u.length, u.get i=u.get (e j) → i=e j := by
        intro i hi
        obtain ⟨i,rfl⟩ := e.surjective i
        apply congrArg e
        apply hUnique j hj hj' i
        rw [hWeight,hWeight] at hi
        exact_mod_cast hi
      rw [weightedFieldAtRootRat,Rat.cast_div,weightedOccEvalRat_exact]
      change (weightedTargetRat w d z : ℝ)/(occPoly u (e j)).eval (z : ℝ)=_
      rw [he,hz,mul_div_cancel_right₀ _ (occEval_unique_root_nonzero u (e j) hP hJ)]
    · intro i _ hi
      rw [occPoly,eval_mul,listPoly_eval_zero_of_mem (mem_eraseIdx_of_ne u (e i) (e j)
        (fun hh => hi (e.injective hh))) (hP _ (List.get_mem u (e j))).ne',mul_zero,mul_zero]
    · simp
  have hWeightRat (j : Fin w.length) : (weightedOccEvalRat w j 1 : ℝ)=(occPoly u (e j)).eval 1 := by
    have hh := weightedOccEvalRat_exact w j 1
    change (weightedOccEvalRat w j 1 : ℝ)=(occPoly u (e j)).eval ((1 : ℚ) : ℝ) at hh
    simpa only [Rat.cast_one] using hh
  have hBase : (((w.map (fun v => (1 : ℚ)+(v : ℚ))).prod : ℚ) : ℝ)=(listPoly u).eval 1 := by
    rw [listPoly_eval_eq_prod]
    simp only [u,Rat.cast_list_prod,List.map_map,Function.comp_def,Rat.cast_add,Rat.cast_one,Rat.cast_natCast,mul_one,List.bind_eq_flatMap,List.pure_def,← List.map_eq_flatMap]
  have hInterior (j : Fin w.length) : (0<j.val ∧ j.val+1<w.length) ↔ j≠l ∧ j≠r := by
    have hL : j=l ↔ j.val=0 := Fin.ext_iff
    have hR : j=r ↔ j.val=w.length-1 := Fin.ext_iff
    simp only [ne_eq,hL,hR]
    have := j.isLt
    omega
  have hSplit (f : Fin w.length → ℝ) :
      (∑ j, f j)=f l+f r+∑ j, if 0 < j.val ∧ j.val + 1 < w.length then f j else 0 := by
    have hMember : ∀ j : Fin w.length,
        f j=(if j=l then f l else 0)+(if j=r then f r else 0)+
          (if 0 < j.val ∧ j.val + 1 < w.length then f j else 0) := by
      intro j
      by_cases hl : j=l
      · have hr : j≠r := fun h => hlr (hl.symm.trans h)
        have hI : ¬(0<j.val ∧ j.val+1<w.length) := fun h => (hInterior j).mp h |>.1 hl
        subst j
        simp only [hlr,hI,ite_true,ite_false,add_zero]
      · by_cases hr : j=r
        · have hI : ¬(0<j.val ∧ j.val+1<w.length) := fun h => (hInterior j).mp h |>.2 hr
          subst j
          simp only [hlr.symm,hI,ite_true,ite_false,zero_add,add_zero]
        · have hI : 0<j.val ∧ j.val+1<w.length := (hInterior j).mpr ⟨hl,hr⟩
          simp only [hl,hr,hI,ite_true,ite_false,zero_add,true_and]
    calc
      _ = ∑ j : Fin w.length,
          ((if j=l then f l else 0)+(if j=r then f r else 0)+
            (if 0 < j.val ∧ j.val + 1 < w.length then f j else 0)) :=
        Finset.sum_congr rfl fun j _ => hMember j
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hFirst : (weightedEndpointFieldRat w d l : ℝ)=c l+c r := by
    have hEval := hTarget 1
    have hOcc := congrArg (Polynomial.eval (1 : ℝ)) (occPoly_eq_of_weight_eq u (e l) (e r) hEqual)
    simp only [Rat.cast_one] at hEval
    rw [hSplit (fun j => c j*(occPoly u (e j)).eval 1),← hOcc,hScalar] at hEval
    simp only [weightedEndpointFieldRat,l,ite_true,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_sum,hBase,hWeightRat]
    have hS : (∑ i : Fin w.length, ((if 0 < i.val ∧ i.val + 1 < w.length then
        weightedFieldAtRootRat w d i*weightedOccEvalRat w i 1 else 0 : ℚ) : ℝ)) =
        ∑ i : Fin w.length, if 0 < i.val ∧ i.val + 1 < w.length then c i*(occPoly u (e i)).eval 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hi
      · rw [Rat.cast_mul,hRoot i hi.1 hi.2,hWeightRat]
      · exact Rat.cast_zero
    change (_ - _ - (∑ i : Fin w.length, ((if 0 < i.val ∧ i.val + 1 < w.length then
        weightedFieldAtRootRat w d i*weightedOccEvalRat w i 1 else 0 : ℚ) : ℝ))) / (occPoly u (e l)).eval 1 = _
    rw [hS,hEval]
    exact (div_eq_iff (occEval_at_one_pos u (e l) hP).ne').mpr (by ring)
  have hLast : (weightedEndpointFieldRat w d r : ℝ)=0 := by
    have h₁ : r.val≠0 := by dsimp only [r]; omega
    have h₂ : r.val+1=w.length := by dsimp only [r]; omega
    simp only [weightedEndpointFieldRat,h₁,h₂,ite_false,ite_true,Rat.cast_zero]
  intro _ k
  change (d k : ℝ)=(d 0 : ℝ)+∑ j : Fin w.length, (weightedEndpointFieldRat w d j : ℝ)*occProbList u (e j) (E k)
  have hK : (d k : ℝ)=c₀+∑ j : Fin w.length,c j*occProbList u (e j) (E k) := h k
  rw [hK,hScalar,hSplit (fun j => c j*occProbList u (e j) (E k)),
    hSplit (fun j => (weightedEndpointFieldRat w d j : ℝ)*occProbList u (e j) (E k)),hFirst,hLast,
    ← occProbList_eq_of_weight_eq u (e l) (e r) hEqual (E k),zero_mul,add_zero,add_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · have h₁ : j.val≠0 := by omega
    have h₂ : j.val+1≠w.length := by omega
    simp only [weightedEndpointFieldRat,h₁,h₂,ite_false,hRoot j hj.1 hj.2]
  · rfl

end
end QMA1D
