import QMA1D.DyadicVerifierEffect

/-! Preparing uniform coins coherently gives the same local test effect. -/

namespace QMA1D

open Matrix

noncomputable section

def uniformCoinAmplitude (D : ℕ) : ℂ := (Real.sqrt (1/(D : ℝ)) : ℝ)

def uniformCoinEmbedding (D : ℕ) (ι : Type*) [DecidableEq ι] : Matrix (Fin D × ι) ι ℂ :=
  Matrix.of fun z x => if z.2=x then uniformCoinAmplitude D else 0

def coinIndexedEffect {D : ℕ} {ι : Type*} (E : Fin D → Matrix ι ι ℂ) :
    Matrix (Fin D × ι) (Fin D × ι) ℂ :=
  Matrix.of fun row col => if row.1=col.1 then E row.1 row.2 col.2 else 0

private theorem uniformCoinAmplitude_mul (D : ℕ) :
    star (uniformCoinAmplitude D)*uniformCoinAmplitude D=1/(D : ℂ) := by
  change (starRingEnd ℂ) ((Real.sqrt (1/(D : ℝ)) : ℝ) : ℂ)*_=_
  rw [uniformCoinAmplitude,Complex.conj_ofReal,← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  push_cast
  rfl

private theorem sum_indexed_ite {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) (f : ι → ℂ) :
    (∑ i, if i=k then f i else 0)=f k := by
  rw [Finset.sum_eq_single k (fun j _ h => if_neg h) (fun h => (h (Finset.mem_univ _)).elim),if_pos rfl]

theorem uniformCoinEmbedding_pullback {D : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Fin D → Matrix ι ι ℂ) :
    (uniformCoinEmbedding D ι)ᴴ*coinIndexedEffect E*uniformCoinEmbedding D ι=
      (1/(D : ℂ)) • ∑ i, E i := by
  ext x y : 1
  have hL (i : Fin D) (j : ι) :
      ((uniformCoinEmbedding D ι)ᴴ*coinIndexedEffect E) x (i,j)=star (uniformCoinAmplitude D)*E i x j := by
    have hStar (u : ι) : star (if u=x then uniformCoinAmplitude D else 0) =
        if u=x then star (uniformCoinAmplitude D) else 0 := by split_ifs <;> simp
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.conjTranspose_apply,uniformCoinEmbedding,
      coinIndexedEffect,Matrix.of_apply,hStar]
    simp only [ite_mul,zero_mul,mul_ite,mul_zero]
    rw [Finset.sum_eq_single i]
    · simp only [if_pos rfl]
      exact sum_indexed_ite x (fun y => star (uniformCoinAmplitude D)*E i y j)
    · intro k _ h
      simp [if_neg h]
    · exact fun h => (h (Finset.mem_univ _)).elim
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  have hR (i : Fin D) (j : ι) : uniformCoinEmbedding D ι (i,j) y =
      if j=y then uniformCoinAmplitude D else 0 := rfl
  change (∑ i : Fin D, ∑ j : ι, ((uniformCoinEmbedding D ι)ᴴ*coinIndexedEffect E) x (i,j)*
    uniformCoinEmbedding D ι (i,j) y)=_
  simp only [hL,hR,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,mul_ite,mul_zero]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    calc
      _ = star (uniformCoinAmplitude D) * E i x y * uniformCoinAmplitude D :=
        sum_indexed_ite y (fun j => star (uniformCoinAmplitude D)*E i x j*uniformCoinAmplitude D)
      _ = _ := by rw [mul_right_comm,uniformCoinAmplitude_mul]

end
end QMA1D
