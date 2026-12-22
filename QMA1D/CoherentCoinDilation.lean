import QMA1D.CoherentTrialDilation

/-! A uniformly initialized control register averages the readout effects exactly. -/

namespace QMA1D

open Matrix

noncomputable section

def coinDilation {D : ℕ} {ι κ : Type*} (V : Fin D → Matrix κ ι ℂ) :
    Matrix (Fin D × κ) ι ℂ :=
  Matrix.of fun z x => uniformCoinAmplitude D * V z.1 z.2 x

theorem coinDilation_effect {D : ℕ} {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Fin D → Matrix κ ι ℂ) (o : κ → Bool) :
    matrixPullback (coinDilation V) (basisReadout (fun z => o z.2)) =
      (1/(D : ℂ)) • ∑ i, matrixPullback (V i) (basisReadout o) := by
  ext x y : 1
  rw [readout_pullback_entry,Fintype.sum_prod_type,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [readout_pullback_entry,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases h : o z=true
  · simp only [h,ite_true,coinDilation,Matrix.of_apply,star_mul,← uniformCoinAmplitude_sq D]
    ring
  · simp [h]

private theorem basisReadout_true {τ : Type*} [DecidableEq τ] :
    basisReadout (fun _ : τ => true)=1 := by simp [basisReadout,Matrix.diagonal_one]

theorem coinDilation_isometry {D : ℕ} {ι κ : Type*} [Fintype κ] [DecidableEq ι] (hD : 0<D)
    (V : Fin D → Matrix κ ι ℂ) (hV : ∀ i, (V i)ᴴ*V i=1) :
    (coinDilation V)ᴴ*coinDilation V=1 := by
  classical
  have he := coinDilation_effect V (fun _ => true)
  have hi (i : Fin D) : matrixPullback (V i) (basisReadout (fun _ => true))=1 := by
    rw [basisReadout_true (τ := κ)]
    change (V i)ᴴ*(1 : Matrix κ κ ℂ)*V i=(1 : Matrix ι ι ℂ)
    rw [Matrix.mul_one,hV]
  simp only [hi,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at he
  rw [basisReadout_true (τ := Fin D × κ)] at he
  change (coinDilation V)ᴴ*(1 : Matrix (Fin D × κ) (Fin D × κ) ℂ)*coinDilation V=_ at he
  rw [Matrix.mul_one,← Nat.cast_smul_eq_nsmul ℂ,smul_smul] at he
  have h : (D : ℂ)≠0 := by exact_mod_cast hD.ne'
  simpa only [one_div,inv_mul_cancel₀ h,one_smul] using he

theorem pushCoinDilation_pullback {ι κ τ : Type*} [Fintype κ] [Fintype τ] [DecidableEq κ] [DecidableEq τ]
    (e : κ ↪ τ) (V : Matrix τ ι ℂ) (W : Matrix κ ι ℂ) (o : τ → Bool)
    (he : ∀ z x, V (e z) x=W z x) (h0 : ∀ z, z∉Set.range e → ∀ x, V z x=0) :
    matrixPullback V (basisReadout o)=matrixPullback W (basisReadout (o ∘ e)) := by
  classical
  ext x y : 1
  rw [readout_pullback_entry,readout_pullback_entry]
  let S : Finset τ := Finset.univ.map e
  have hs : ∑ z∈S, (if o z then star (V z x)*V z y else 0) =
      ∑ z : τ, (if o z then star (V z x)*V z y else 0) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro z _ hz
    have hn : z∉Set.range e := by
      rintro ⟨i,rfl⟩
      exact hz (Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩)
    simp [h0 z hn]
  rw [← hs]
  simp only [S,Finset.sum_map,he,Function.comp_apply]

end
end QMA1D
