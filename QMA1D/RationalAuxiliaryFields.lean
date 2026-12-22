import QMA1D.WeightedRationalEndpointFields
import QMA1D.Step2_AuxAndSite

/-! Lift rational logical diagonals to number-operator coefficients on weighted codes. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def rationalAuxiliaryWeights {q : ℕ} (w : Fin q → ℕ) := List.ofFn w

private theorem rationalAuxiliaryWeights_length {q : ℕ} (w : Fin q → ℕ) :
    (rationalAuxiliaryWeights w).length=q := List.length_ofFn

private def rationalAuxiliaryTargets {q : ℕ} (w : Fin q → ℕ) (d : Fin (q+1) → ℚ) :
    Fin ((rationalAuxiliaryWeights w).length+1) → ℚ :=
  fun k => d (Fin.cast (congrArg (·+1) (rationalAuxiliaryWeights_length w)) k)

def rationalAuxiliaryDistinctField {q : ℕ} (w : Fin q → ℕ) (d : Fin (q+1) → ℚ) (j : Fin q) : ℚ :=
  weightedFieldAtRootRat (rationalAuxiliaryWeights w) (rationalAuxiliaryTargets w d)
    (Fin.cast (rationalAuxiliaryWeights_length w).symm j)

def rationalAuxiliaryEndpointField {q : ℕ} (w : Fin q → ℕ) (d : Fin (q+1) → ℚ) (j : Fin q) : ℚ :=
  weightedEndpointFieldRat (rationalAuxiliaryWeights w) (rationalAuxiliaryTargets w d)
    (Fin.cast (rationalAuxiliaryWeights_length w).symm j)

noncomputable section

private theorem rationalAuxiliaryWeights_cast {q : ℕ} (w : Fin q → ℕ) :
    (rationalAuxiliaryWeights w).map (fun v : ℕ => (v : ℝ))=List.ofFn (fun j => (w j : ℝ)) := by
  simp only [rationalAuxiliaryWeights,List.map_ofFn,Function.comp_def]

private theorem rationalAuxiliaryWeights_getElem {q : ℕ} (w : Fin q → ℕ) (j : Fin (rationalAuxiliaryWeights w).length) :
    (rationalAuxiliaryWeights w)[j.val]=w (Fin.cast (rationalAuxiliaryWeights_length w) j) := by
  simp only [rationalAuxiliaryWeights,List.getElem_ofFn]
  rfl

private theorem auxProb_cast_list {q : ℕ} (w : Fin q → ℕ) {u : List ℝ}
    (hu : u=List.ofFn (fun j => (w j : ℝ))) (j : Fin q) (k : Fin (q+1)) :
    auxProb q (fun i => (w i : ℝ)) j k=
      occProbList u ⟨j.val,by rw [hu,List.length_ofFn]; exact j.isLt⟩
        ⟨k.val,by rw [hu,List.length_ofFn]; exact k.isLt⟩ := by
  subst u
  rfl

theorem rationalAuxiliaryDistinctField_compression {q : ℕ} (w : Fin q → ℕ)
    (hw : ∀ j, 0<w j) (hInj : Function.Injective w) (d : Fin (q+1) → ℚ) :
    compress (W_aux (fun j => (w j : ℝ)) (fun j => Nat.cast_pos.mpr (hw j)))
      (auxLongitudinalFields (d 0 : ℝ) (fun j => (rationalAuxiliaryDistinctField w d j : ℝ))) =
      Matrix.diagonal (fun k => (d k : ℂ)) := by
  let u := rationalAuxiliaryWeights w
  let d' := rationalAuxiliaryTargets w d
  let e : Fin q ≃ Fin u.length := finCongr (rationalAuxiliaryWeights_length w).symm
  let E : Fin (q+1) ≃ Fin (u.length+1) := finCongr (congrArg (·+1) (rationalAuxiliaryWeights_length w)).symm
  have hP : ∀ v∈u, 0<v := by
    intro v hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    exact hw j
  have hN : u.Nodup := (List.nodup_ofFn).mpr hInj
  rw [W_aux_longitudinal_compression]
  apply congrArg Matrix.diagonal
  funext k
  have h := weightedFieldAtRootRat_distinct u hP hN d' (E k)
  change (d' (E k) : ℝ)=(d' 0 : ℝ)+∑ j : Fin u.length, (weightedFieldAtRootRat u d' j : ℝ)*
    occProbList (u.map (fun v : ℕ => (v : ℝ))) ⟨j.val,by simpa only [List.length_map] using j.isLt⟩
      ⟨(E k).val,by simpa only [List.length_map] using (E k).isLt⟩ at h
  rw [← e.sum_comp] at h
  apply congrArg Complex.ofReal
  refine Eq.trans ?_ h.symm
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [auxProb_cast_list w (rationalAuxiliaryWeights_cast w) j k]
  rfl

theorem rationalAuxiliaryEndpointField_compression {q : ℕ} (hq : 2≤q) (w : Fin q → ℕ)
    (hw : ∀ j, 0<w j) (hEnds : w ⟨0,by omega⟩=w ⟨q-1,by omega⟩)
    (hUnique : ∀ j : Fin q, 0<j.val → j.val+1<q → ∀ i : Fin q, w i=w j → i=j)
    (d : Fin (q+1) → ℚ)
    (hSpan : ∃ c₀ : ℝ, ∃ c : Fin q → ℝ, ∀ k : Fin (q+1), (d k : ℝ)=c₀+
      ∑ j : Fin q, c j*auxProb q (fun i => (w i : ℝ)) j k) :
    compress (W_aux (fun j => (w j : ℝ)) (fun j => Nat.cast_pos.mpr (hw j)))
      (auxLongitudinalFields (d 0 : ℝ) (fun j => (rationalAuxiliaryEndpointField w d j : ℝ))) =
      Matrix.diagonal (fun k => (d k : ℂ)) := by
  let u := rationalAuxiliaryWeights w
  let d' := rationalAuxiliaryTargets w d
  let e : Fin q ≃ Fin u.length := finCongr (rationalAuxiliaryWeights_length w).symm
  let E : Fin (q+1) ≃ Fin (u.length+1) := finCongr (congrArg (·+1) (rationalAuxiliaryWeights_length w)).symm
  have hq' : u.length=q := rationalAuxiliaryWeights_length w
  have hP : ∀ v∈u, 0<v := by
    intro v hv
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hv
    exact hw j
  have hE : u[0]=u[u.length-1] := by
    have hl := rationalAuxiliaryWeights_getElem w ⟨0,by rw [rationalAuxiliaryWeights_length]; omega⟩
    have hr := rationalAuxiliaryWeights_getElem w ⟨u.length-1,by change u.length-1<u.length; omega⟩
    change u[0]=u[u.length-1]
    rw [hl,hr]
    simpa only [hq',Fin.cast_mk] using hEnds
  have hUniq (j : Fin u.length) (hj : 0<j.val) (hj' : j.val+1<u.length) (i : Fin u.length)
      (h : u[i.val]=u[j.val]) : i=j := by
    have hp : w (e.symm i)=w (e.symm j) := (rationalAuxiliaryWeights_getElem w i).symm.trans
      (h.trans (rationalAuxiliaryWeights_getElem w j))
    exact e.symm.injective (hUnique (e.symm j) hj (by change j.val+1<q; omega) (e.symm i) hp)
  obtain ⟨c₀,c,hSpan⟩ := hSpan
  let c' (j : Fin u.length) := c (e.symm j)
  have hLocal (j : Fin u.length) (k : Fin (u.length+1)) :
      auxProb q (fun i => (w i : ℝ)) (e.symm j) (E.symm k)=
        occProbList (u.map (fun v : ℕ => (v : ℝ))) ⟨j.val,by simpa only [List.length_map] using j.isLt⟩
          ⟨k.val,by simpa only [List.length_map] using k.isLt⟩ := by
    rw [auxProb_cast_list w (rationalAuxiliaryWeights_cast w)]
    rfl
  have hSpan' (k : Fin (u.length+1)) : (d' k : ℝ)=c₀+∑ j : Fin u.length, c' j*
      occProbList (u.map (fun v : ℕ => (v : ℝ))) ⟨j.val,by simpa only [List.length_map] using j.isLt⟩
        ⟨k.val,by simpa only [List.length_map] using k.isLt⟩ := by
    change (d (E.symm k) : ℝ)=_
    rw [hSpan,← e.symm.sum_comp]
    congr 1
    exact Finset.sum_congr rfl fun j _ => congrArg (c' j*·) (hLocal j k)
  rw [W_aux_longitudinal_compression]
  apply congrArg Matrix.diagonal
  funext k
  have h := weightedEndpointFieldRat_exact u (hq'.symm ▸ hq) hP hE hUniq d' c₀ c' hSpan' (E k)
  change (d' (E k) : ℝ)=(d' 0 : ℝ)+∑ j : Fin u.length, (weightedEndpointFieldRat u d' j : ℝ)*
    occProbList (u.map (fun v : ℕ => (v : ℝ))) ⟨j.val,by simpa only [List.length_map] using j.isLt⟩
      ⟨(E k).val,by simpa only [List.length_map] using (E k).isLt⟩ at h
  simp_rw [← hLocal] at h
  rw [← e.sum_comp] at h
  simp only [Equiv.symm_apply_apply] at h
  exact congrArg Complex.ofReal h.symm

end
end QMA1D
