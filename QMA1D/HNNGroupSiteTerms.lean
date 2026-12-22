import QMA1D.HNNNormalization
import QMA1D.OrderedSiteContact

/-! Absorb all input site terms into adjacent bonds before the dyadic normalization. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

private theorem hnn_embedBond_left {d n : ℕ} (e : Fin (n-1))
    (A : Matrix (Fin d) (Fin d) ℂ) : embedBond e (A ⊗ₖ 1) = embedSite (bondLeft e) A := by
  have h : bondLeft e ≠ bondRight e := by
    intro he
    have hh := congrArg Fin.val he
    change e.val = e.val+1 at hh
    omega
  rw [← liftSitePair_embedBond (d := d) (n := n) e h, liftSitePair_tensor_one, liftSite_eq_embedSite]

private theorem hnn_embedBond_right {d n : ℕ} (e : Fin (n-1))
    (A : Matrix (Fin d) (Fin d) ℂ) : embedBond e (1 ⊗ₖ A) = embedSite (bondRight e) A := by
  have h : bondLeft e ≠ bondRight e := by
    intro he
    have hh := congrArg Fin.val he
    change e.val = e.val+1 at hh
    omega
  rw [← liftSitePair_embedBond (d := d) (n := n) e h, liftSitePair_one_tensor, liftSite_eq_embedSite]

def hnnGroupSiteTerms {d n : ℕ}
    (L : Fin (n+2) → Matrix (Fin d) (Fin d) ℂ)
    (B : Fin (n+1) → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (e : Fin (n+1)) : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  B e + (L e.castSucc ⊗ₖ 1) + if e = Fin.last n then 1 ⊗ₖ L (Fin.last (n+1)) else 0

theorem hnnGroupSiteTerms_hermitian {d n : ℕ}
    (L : Fin (n+2) → Matrix (Fin d) (Fin d) ℂ)
    (B : Fin (n+1) → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (hL : ∀ i, (L i).IsHermitian) (hB : ∀ e, (B e).IsHermitian) (e : Fin (n+1)) :
    (hnnGroupSiteTerms L B e).IsHermitian := by
  unfold hnnGroupSiteTerms
  refine ((hB e).add ?_).add ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (hL e.castSucc).eq, Matrix.conjTranspose_one]
  · split
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
        (hL (Fin.last (n+1))).eq, Matrix.conjTranspose_one]
    · exact Matrix.isHermitian_zero

theorem hnnGroupSiteTerms_exact {d n : ℕ}
    (L : Fin (n+2) → Matrix (Fin d) (Fin d) ℂ)
    (B : Fin (n+1) → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    (∑ e : Fin (n+1), embedBond (n := n+2) e (hnnGroupSiteTerms L B e)) =
      (∑ e : Fin (n+1), embedBond (n := n+2) e (B e)) + ∑ j : Fin (n+2), embedSite j (L j) := by
  have hAdd (e : Fin (n+1)) (A C : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
      embedBond (n := n+2) e (A+C) = embedBond (n := n+2) e A + embedBond (n := n+2) e C := by
    ext x y : 1
    simp only [embedBond, localMatrix, Matrix.of_apply, Matrix.add_apply]
    split <;> simp
  have hZero (e : Fin (n+1)) :
      embedBond (n := n+2) e (0 : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) = 0 := by
    ext x y : 1
    simp [embedBond, localMatrix]
  have hLeft (e : Fin (n+1)) : bondLeft (n := n+2) e = e.castSucc := rfl
  have hRight : bondRight (n := n+2) (Fin.last n) = Fin.last (n+1) := rfl
  simp only [hnnGroupSiteTerms, hAdd, hnn_embedBond_left, hLeft, Finset.sum_add_distrib]
  rw [Fin.sum_univ_castSucc (fun j => embedSite j (L j)), ← add_assoc]
  congr 1
  rw [Finset.sum_eq_single (Fin.last n)]
  · rw [ite_eq_left rfl, hnn_embedBond_right, hRight]
  · intro j _ hj
    rw [ite_eq_right hj, hZero]
  · simp

end
end QMA1D
