import QMA1D.CoherentSamplerEffect

/-! Coherent operations preserving a coin register compose within each selected block. -/

namespace QMA1D

open Matrix

noncomputable section

theorem coinIndexedEffect_mul {D : ℕ} {ι : Type*} [Fintype ι] (A B : Fin D → Matrix ι ι ℂ) :
    coinIndexedEffect A*coinIndexedEffect B=coinIndexedEffect (fun i => A i*B i) := by
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  change (∑ k : Fin D, ∑ z : ι, (if i=k then A i x z else 0)*(if k=j then B k z y else 0))=
    if i=j then (A i*B i) x y else 0
  by_cases h : i=j
  · subst j
    rw [if_pos rfl,Finset.sum_eq_single i]
    · simp [Matrix.mul_apply]
    · intro k _ hk
      simp [Ne.symm hk]
    · exact fun hz => (hz (Finset.mem_univ _)).elim
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro k _
    by_cases hK : i=k
    · subst k
      simp [h]
    · simp [hK]

theorem coinIndexedEffect_conjTranspose {D : ℕ} {ι : Type*} (A : Fin D → Matrix ι ι ℂ) :
    (coinIndexedEffect A)ᴴ=coinIndexedEffect (fun i => (A i)ᴴ) := by
  ext ⟨i,x⟩ ⟨j,y⟩ : 1
  by_cases h : i=j
  · subst j
    simp [coinIndexedEffect]
  · simp [coinIndexedEffect,h,Ne.symm h]

theorem coherentCoinCircuit_readout {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U E : Fin D → Matrix ι ι ℂ) :
    let circuit := coinIndexedEffect U*uniformCoinEmbedding D ι
    circuitᴴ*coinIndexedEffect E*circuit=(1/(D : ℂ)) • ∑ i, (U i)ᴴ*E i*U i := by
  intro circuit
  have h : (coinIndexedEffect U)ᴴ*coinIndexedEffect E*coinIndexedEffect U=
      coinIndexedEffect (fun i => (U i)ᴴ*E i*U i) := by
    rw [coinIndexedEffect_conjTranspose,coinIndexedEffect_mul,coinIndexedEffect_mul]
  rw [show circuitᴴ*coinIndexedEffect E*circuit=(uniformCoinEmbedding D ι)ᴴ*
      ((coinIndexedEffect U)ᴴ*coinIndexedEffect E*coinIndexedEffect U)*uniformCoinEmbedding D ι by
    simp [circuit,Matrix.conjTranspose_mul,Matrix.mul_assoc]]
  rw [h,uniformCoinEmbedding_pullback]

end
end QMA1D
