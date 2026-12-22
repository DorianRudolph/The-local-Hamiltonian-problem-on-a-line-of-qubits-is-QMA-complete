import QMA1D.AuxRationalLadder
import QMA1D.Step2a_Fields

/-! Exact determinant-free longitudinal fields for fixed positive integer weights. -/

namespace QMA1D

open Polynomial

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def weightedTargetRat (w : List ℕ) (d : Fin (w.length+1) → ℚ) (z : ℚ) : ℚ :=
  let e := elementarySymmetricNat w.length w
  ∑ k : Fin (w.length+1), (e k : ℚ)*d k*z^k.val

def weightedOccEvalRat (w : List ℕ) (j : Fin w.length) (z : ℚ) : ℚ :=
  (w[j.val] : ℚ)*z*((w.eraseIdx j.val).map (fun v => 1+(v : ℚ)*z)).prod

def weightedFieldAtRootRat (w : List ℕ) (d : Fin (w.length+1) → ℚ) (j : Fin w.length) : ℚ :=
  let z := -((w[j.val] : ℚ)⁻¹)
  weightedTargetRat w d z / weightedOccEvalRat w j z

noncomputable section

theorem weightedOccEvalRat_exact (w : List ℕ) (j : Fin w.length) (z : ℚ) :
    let u := w.map (fun v : ℕ => (v : ℝ))
    (weightedOccEvalRat w j z : ℝ)=(occPoly u ⟨j.val,by dsimp only [u]; simpa only [List.length_map] using j.isLt⟩).eval (z : ℝ) := by
  dsimp only [weightedOccEvalRat,occPoly]
  rw [eval_mul,eval_mul,eval_C,eval_X,listPoly_eval_eq_prod,List.eraseIdx_map,List.map_map]
  simp only [Rat.cast_mul,Rat.cast_natCast, Rat.cast_list_prod,List.map_map,Function.comp_def,
    Rat.cast_add,Rat.cast_one,List.get_eq_getElem,List.getElem_map]
  simp only [List.bind_eq_flatMap,List.pure_def,← List.map_eq_flatMap,List.map_map,Function.comp_def,
    Rat.cast_natCast]

theorem weightedTargetRat_evaluate (w : List ℕ) (d : Fin (w.length+1) → ℚ)
    (c₀ : ℝ) (c : Fin w.length → ℝ) (hPos : ∀ v∈w, 0<v)
    (h : let u := w.map (fun v : ℕ => (v : ℝ))
      ∀ k : Fin (w.length+1), (d k : ℝ)=c₀ + ∑ j : Fin w.length,
        c j * occProbList u ⟨j.val,by dsimp only [u]; simpa only [List.length_map] using j.isLt⟩ ⟨k.val,by dsimp only [u]; simpa only [List.length_map] using k.isLt⟩)
    (z : ℚ) :
    let u := w.map (fun v : ℕ => (v : ℝ))
    (weightedTargetRat w d z : ℝ) = c₀*(listPoly u).eval (z : ℝ) +
      ∑ j : Fin w.length, c j*(occPoly u ⟨j.val,by dsimp only [u]; simpa only [List.length_map] using j.isLt⟩).eval (z : ℝ) := by
  let u := w.map (fun v : ℕ => (v : ℝ))
  have hU : u.length=w.length := List.length_map _
  have hC (k : Fin (w.length+1)) :
      listElemSymm u k.val * (d k : ℝ) =
        c₀*(listPoly u).coeff k.val +
        ∑ j : Fin w.length, c j*(occPoly u ⟨j.val,by simpa only [hU] using j.isLt⟩).coeff k.val := by
    rw [h k,listPoly_coeff]
    simp only [mul_add,Finset.mul_sum,mul_comm (listElemSymm u k.val) c₀]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [occProbList,occPoly_coeff]
    change listElemSymm u k.val*(c j*(if k.val=0 then 0 else
        u.get ⟨j.val,by simpa only [hU] using j.isLt⟩ * listElemSymm (u.eraseIdx j.val) ((k.val : ℤ)-1) /
        listElemSymm u k.val))=
      c j*(if k.val=0 then 0 else u.get ⟨j.val,by simpa only [hU] using j.isLt⟩ *
        listElemSymm (u.eraseIdx j.val) ((k.val : ℤ)-1))
    by_cases h0 : k.val=0
    · simp [h0]
    · simp only [h0,ite_false]
      have hu : ∀ v∈u, 0<v := by
        intro v hv
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
        exact_mod_cast hPos a ha
      have hPosK : 0<listElemSymm u k.val := listElemSymm_pos u hu _ (by omega) (by omega)
      calc
        _ = c j * ((u.get ⟨j.val,by simpa only [hU] using j.isLt⟩ *
          listElemSymm (u.eraseIdx j.val) ((k.val : ℤ)-1) / listElemSymm u k.val) *
          listElemSymm u k.val) := by ac_rfl
        _ = _ := by rw [div_mul_cancel₀ _ hPosK.ne']
  have hPoly : (listPoly u).eval (z : ℝ)=∑ k : Fin (w.length+1), (listPoly u).coeff k.val*(z : ℝ)^k.val :=
    listPoly_eval_sum_eq_coeff (fun k hk => listPoly_coeff_eq_zero_of_gt u (by omega)) _
  have hOcc (j : Fin w.length) : (occPoly u ⟨j.val,by simpa only [hU] using j.isLt⟩).eval (z : ℝ)=
      ∑ k : Fin (w.length+1), (occPoly u ⟨j.val,by simpa only [hU] using j.isLt⟩).coeff k.val*(z : ℝ)^k.val :=
    listPoly_eval_sum_eq_coeff (fun k hk => occPoly_coeff_eq_zero_of_gt u _ (by omega)) _
  have hStart : (weightedTargetRat w d z : ℝ)=∑ k : Fin (w.length+1),
      (listElemSymm u k.val * (d k : ℝ))*(z : ℝ)^k.val := by
    simp only [weightedTargetRat,Rat.cast_sum,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,elementarySymmetricNat_exact,u]
  change _ = c₀*(listPoly u).eval (z : ℝ) + ∑ j : Fin w.length,
    c j*(occPoly u ⟨j.val,by simpa only [hU] using j.isLt⟩).eval (z : ℝ)
  rw [hStart,hPoly]
  simp only [hC,hOcc]
  simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  congr 1
  rw [Finset.sum_comm]

theorem weightedFieldAtRootRat_distinct (w : List ℕ) (hPos : ∀ a∈w, 0<a) (hN : w.Nodup)
    (d : Fin (w.length+1) → ℚ) (k : Fin (w.length+1)) :
    let u := w.map (fun v : ℕ => (v : ℝ))
    (d k : ℝ)=(d 0 : ℝ) + ∑ j : Fin w.length, (weightedFieldAtRootRat w d j : ℝ) *
      occProbList u ⟨j.val,by dsimp only [u]; simpa only [List.length_map] using j.isLt⟩ ⟨k.val,by dsimp only [u]; simpa only [List.length_map] using k.isLt⟩ := by
  let u := w.map (fun v : ℕ => (v : ℝ))
  let e : Fin w.length ≃ Fin u.length := finCongr (List.length_map _).symm
  let E : Fin (w.length+1) ≃ Fin (u.length+1) := finCongr (congrArg (·+1) (List.length_map _).symm)
  have hu : ∀ v∈u, 0<v := by
    intro v hv
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
    exact_mod_cast hPos b hb
  have hn : u.Nodup := hN.map Nat.cast_injective
  let b (i : Fin (u.length+1)) : ℝ := d (E.symm i)
  obtain ⟨c₀,c,h⟩ := lem_fields_list_distinct u hu hn b
  have h' (i : Fin (w.length+1)) : (d i : ℝ)=c₀+∑ j : Fin w.length, c (e j)*
      occProbList u (e j) (E i) := by
    have hh := h (E i)
    simp only [b,Equiv.symm_apply_apply] at hh
    exact hh.trans (congrArg (c₀+·) (e.sum_comp (fun j => c j*occProbList u j (E i))).symm)
  have h0 : c₀=(d 0 : ℝ) := by
    have hh := h' 0
    simpa [occProbList,E] using hh.symm
  have hRat (j : Fin w.length) : (weightedFieldAtRootRat w d j : ℝ)=c (e j) := by
    let z := -((w[j.val] : ℚ)⁻¹)
    have hz : (z : ℝ)=-(u.get (e j))⁻¹ := by simp [z,u,e,List.get_eq_getElem]
    have hTarget := weightedTargetRat_evaluate w d c₀ (fun j => c (e j)) hPos h' z
    change (weightedTargetRat w d z : ℝ)=c₀*(listPoly u).eval (z : ℝ)+
      ∑ l : Fin w.length, c (e l)*(occPoly u (e l)).eval (z : ℝ) at hTarget
    rw [hz,listPoly_eval_zero_of_mem (List.get_mem u (e j)) (hu _ (List.get_mem u (e j))).ne',
      mul_zero,zero_add,Finset.sum_eq_single j] at hTarget
    · rw [weightedFieldAtRootRat,Rat.cast_div,weightedOccEvalRat_exact]
      change (weightedTargetRat w d z : ℝ)/(occPoly u (e j)).eval (z : ℝ)=_
      rw [hTarget, hz, mul_div_cancel_right₀ _ (occPoly_eval_self_ne_zero hu hn (e j))]
    · intro l _ hl
      rw [occPoly_eval_ne_of_nodup hu hn _ _ (fun h => hl (e.injective h)),mul_zero]
    · simp
  change (d k : ℝ)=(d 0 : ℝ)+∑ j : Fin w.length,
    (weightedFieldAtRootRat w d j : ℝ)*occProbList u (e j) (E k)
  simp only [hRat,← h0]
  exact h' k

end
end QMA1D
