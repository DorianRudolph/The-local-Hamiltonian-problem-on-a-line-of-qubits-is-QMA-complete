import QMA1D.SitePhysical
import QMA1D.EagerFiniteTable

/-! The squared auxiliary hopping amplitudes are evaluated without square roots. -/

namespace QMA1D

set_option maxHeartbeats 1500000

def elementarySymmetricNat (m : ℕ) : List ℕ → Fin (m+1) → ℕ
  | [] => fun k => if k.val=0 then 1 else 0
  | a::w =>
    let tail := elementarySymmetricNat m w
    eagerFiniteVector fun k =>
      if k.val=0 then tail k else tail k + a*tail ⟨k.val-1,by have := k.isLt; omega⟩

theorem elementarySymmetricNat_exact (m : ℕ) (w : List ℕ) (k : Fin (m+1)) :
    (elementarySymmetricNat m w k : ℝ)=listElemSymm (w.map (fun q : ℕ => (q : ℝ))) k.val := by
  induction w generalizing k with
  | nil =>
    by_cases h : k.val=0
    · simp [elementarySymmetricNat,h]
    · have hPos : 0 < (k.val : ℤ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have hB := listElemSymm_zero_of_gt ([] : List ℝ) hPos
      simpa only [elementarySymmetricNat,h,ite_false,List.map_nil,Nat.cast_zero] using hB.symm
  | cons a w ih =>
    simp only [elementarySymmetricNat,eagerFiniteVector_eq,List.map_cons,listElemSymm_cons]
    by_cases h0 : k.val=0
    · rw [ite_eq_left h0,ih]
      have hNeg : (k.val : ℤ)-1<0 := by omega
      simp [listElemSymm_zero_of_neg _ hNeg]
    · rw [ite_eq_right h0,Nat.cast_add,Nat.cast_mul,ih,ih]
      have hCast : ((k.val-1 : ℕ) : ℤ)=(k.val : ℤ)-1 := by omega
      simp only [hCast]

private def auxWeightsNat (j : Fin 63) : ℕ := (j.val+1)^2

private theorem auxWeightsNat_exact (j : Fin 63) : (auxWeightsNat j : ℝ)=auxWeights j := by
  simp [auxWeightsNat,auxWeights]

private def auxWeightsNatList := List.ofFn auxWeightsNat

private theorem auxWeightsNatList_exact :
    auxWeightsNatList.map (fun q : ℕ => (q : ℝ)) = List.ofFn auxWeights := by
  rw [auxWeightsNatList,List.map_ofFn]
  congr 1
  exact funext auxWeightsNat_exact

def auxSiteLadderSquares : Fin 63 → ℚ :=
  let e := elementarySymmetricNat 63 auxWeightsNatList
  let f := elementarySymmetricNat 63 (auxWeightsNatList.eraseIdx 0)
  eagerFiniteVector fun i => (f i.castSucc : ℚ)^2/((e i.castSucc : ℚ)*(e i.succ : ℚ))

theorem auxSiteLadderSquares_exact (i : Fin 63) :
    (auxSiteLadderSquares i : ℝ)=Complex.normSq (auxSiteLadder i.val) := by
  have hE (q : Fin 64) : (elementarySymmetricNat 63 auxWeightsNatList q : ℝ)=elemSymm 63 auxWeights q.val := by
    rw [elementarySymmetricNat_exact,auxWeightsNatList_exact,elemSymm_eq_listElemSymm]
  have hF (q : Fin 64) : (elementarySymmetricNat 63 (auxWeightsNatList.eraseIdx 0) q : ℝ)=
      elemSymmOff auxWeights 0 q.val := by
    rw [elementarySymmetricNat_exact,elemSymmOff_eq_listElemSymm]
    simp only [Fin.val_zero,List.eraseIdx_zero,List.map_tail,auxWeightsNatList_exact]
  simp only [auxSiteLadderSquares,eagerFiniteVector_eq,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,hE,hF]
  have hA : 0≤elemSymm 63 auxWeights i.val := (elemSymm_pos auxWeights_pos i.castSucc).le
  have hB : 0≤elemSymm 63 auxWeights (i.val+1) := (elemSymm_pos auxWeights_pos i.succ).le
  have h0 : auxWeights (0 : Fin 63)=1 := by norm_num [auxWeights]
  rw [auxSiteLadder,Complex.normSq_ofReal,← pow_two,div_pow,mul_pow,mul_pow,h0,Real.sqrt_one,one_pow,
    one_mul,Real.sq_sqrt hA,Real.sq_sqrt hB]
  rfl

def auxSiteProductRat (k : Fin 64) : ℚ :=
  ∏ r : Fin 63, if r.val<k.val then auxSiteLadderSquares r else 1

theorem auxSiteProductRat_exact (k : Fin 64) :
    (auxSiteProductRat k : ℝ)=centralProduct auxSiteLadder k.val := by
  rw [auxSiteProductRat,Rat.cast_prod,centralProduct]
  have h (r : Fin 63) : ((if r.val<k.val then auxSiteLadderSquares r else 1 : ℚ) : ℝ) =
      if r.val<k.val then Complex.normSq (auxSiteLadder r.val) else 1 := by
    by_cases hr : r.val<k.val <;> simp [hr,auxSiteLadderSquares_exact]
  simp_rw [h]
  rw [← Finset.prod_filter,← Fin.prod_univ_eq_prod_range]
  classical
  apply Finset.prod_bij (fun i hi => (⟨i.val,by have := (Finset.mem_filter.mp hi).2; have := k.isLt; omega⟩ : Fin k.val))
  · intro i hi
    exact Finset.mem_univ _
  · intro i _ j _ he
    exact Fin.ext (congrArg (fun z : Fin k.val => z.val) he)
  · intro j _
    have hJ : j.val<63 := by have := j.isLt; have := k.isLt; omega
    exact ⟨⟨j.val,hJ⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩,Fin.ext rfl⟩
  · intro i hi
    rfl

end QMA1D
