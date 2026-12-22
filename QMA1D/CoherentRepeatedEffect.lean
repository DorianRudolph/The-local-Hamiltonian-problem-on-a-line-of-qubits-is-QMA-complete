import QMA1D.QuantumTestAmplification

/-! The acceptance effect of a coherent repeated test factors over its outcome registers. -/

namespace QMA1D

open Matrix

noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def basisReadout (f : κ → Bool) : Matrix κ κ ℂ :=
  Matrix.diagonal (fun z => if f z then 1 else 0)

def coherentRepeatedReadout (f : κ → Bool) (m T : ℕ) : Matrix (Fin m → κ) (Fin m → κ) ℂ :=
  Matrix.diagonal (fun z => if (T : ℝ) ≤ binarySuccessCount (f ∘ z) then 1 else 0)

private theorem basisReadout_complement (f : κ → Bool) :
    basisReadout (fun z => !f z)=1-basisReadout f := by
  ext u v : 1
  by_cases h : u=v
  · subst v
    cases hf : f u <;> simp [basisReadout,Matrix.one_apply,hf]
  · simp [basisReadout,Matrix.one_apply,Matrix.diagonal_apply_ne _ h,h]

private theorem repeatedReadout_partition (f : κ → Bool) (m T : ℕ) :
    coherentRepeatedReadout f m T =
      ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => (T : ℝ)≤binarySuccessCount x),
        siteTensor (fun i => basisReadout (fun z => f z == x i)) := by
  classical
  ext u v : 1
  by_cases huv : u=v
  · subst v
    simp only [coherentRepeatedReadout, Matrix.diagonal_apply_eq, Matrix.sum_apply, siteTensor_apply, basisReadout]
    have hEntry (x : Fin m → Bool) :
        (∏ i, if (f (u i) == x i) = true then (1:ℂ) else 0) =
          if f ∘ u=x then 1 else 0 := by
      simp only [beq_iff_eq, Fintype.prod_ite_zero, Finset.prod_const_one, ← funext_iff]
      rfl
    simp only [hEntry, Finset.sum_ite_eq, Finset.mem_filter, Finset.mem_univ, true_and]
  · rw [coherentRepeatedReadout, Matrix.diagonal_apply_ne _ huv, Matrix.sum_apply]
    symm
    apply Finset.sum_eq_zero
    intro x _
    obtain ⟨i,hi⟩ : ∃ i, u i≠v i := by
      by_contra! h
      exact huv (funext h)
    rw [siteTensor_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

theorem coherentRepeatedReadout_effect (V : Matrix κ ι ℂ) (hV : Vᴴ*V=1)
    (f : κ → Bool) (m T : ℕ) :
    matrixPullback (siteTensor (fun _ : Fin m => V)) (coherentRepeatedReadout f m T) =
      repeatedTestAcceptance (matrixPullback V (basisReadout f)) m (T : ℝ) := by
  rw [repeatedReadout_partition, map_sum, repeatedTestAcceptance]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (siteTensor (fun _ : Fin m => V))ᴴ *
      siteTensor (fun i => basisReadout (fun z => f z == x i)) *
      siteTensor (fun _ : Fin m => V) = _
  rw [siteTensor_conjTranspose, siteTensor_mul, siteTensor_mul]
  unfold repeatedTestOutcome
  congr 1
  funext i
  change matrixPullback V (basisReadout (fun z => f z == x i)) = _
  cases h : x i
  · have hh : (fun z => f z == false) = fun z => !f z := by
      funext z
      cases f z <;> decide
    simp only [h, Bool.false_eq_true, ite_false, hh, basisReadout_complement, map_sub]
    rw [show matrixPullback V 1 = 1 from by simpa [matrixPullback] using hV]
  · have hh : (fun z => f z == true)=f := by
      funext z
      cases f z <;> decide
    simp only [h, ite_true, hh]

end
end QMA1D
