import QMA1D.HNNReadoutEnergy
import QMA1D.SitePenaltyBounds
import QMA1D.BondTensorBasis

/-! Local energy terms have length-independent norm bounds before weights are applied. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000

noncomputable section

local instance : Nonempty HNNBasis := ⟨.dead⟩

private theorem hnnProjector_norm_le {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (test : ι → Bool) : ‖hnnLocalProjector test‖≤1 := by
  rw [hnnLocalProjector,Matrix.l2_opNorm_diagonal,pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ)≤1)]
  intro i
  split <;> simp

private theorem hnnHermitian_finset_sum {ι τ : Type*} (s : Finset τ) (A : τ → Matrix ι ι ℂ)
    (h : ∀ i ∈ s, (A i).IsHermitian) : (∑ i ∈ s, A i).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [Matrix.sum_apply,Matrix.sum_apply,star_sum]
  exact Finset.sum_congr rfl fun x hx => (h x hx).apply i j

private theorem hnnRuleTransition_norm_le (r : HNNRule) (G : Matrix (Fin 4) (Fin 4) ℂ) (hG : Gᴴ*G=1) :
    ‖hnnRuleTransition r G‖≤4096 := by
  have hN := operatorNorm_isometry_le_one G hG
  have hCard : Fintype.card HNNBasis=8 :=
    (Fintype.card_congr hnnBasisIndexEquiv).trans (Fintype.card_fin 8)
  rw [← operatorNorm_eq_l2]
  refine (operatorNorm_le_card_mul_entry_bound _ (B := 1) ?_).trans_eq ?_
  · intro x y
    unfold hnnRuleTransition
    split
    · split
      · exact (matrix_entry_norm_le_operatorNorm G _ _).trans hN
      · split <;> simp
    · simp
  · norm_num [HNNPairBasis,Fintype.card_prod,hCard]

theorem hnnPropagationBondBlock_norm_le (width i : ℕ) (G : Matrix (Fin 4) (Fin 4) ℂ) (hG : Gᴴ*G=1) :
    ‖hnnPropagationBondBlock width i G‖≤114690 := by
  have hRule : Fintype.card HNNRule=14 := by decide
  have hD : ‖hnnPropagationDiagonalBlock (hnnBondPosition width i)‖≤2 := by
    refine (norm_add_le _ _).trans ?_
    exact (add_le_add (hnnProjector_norm_le _) (hnnProjector_norm_le _)).trans_eq (by norm_num)
  have hR (r : HNNRule) : ‖hnnPropagationHop r G‖≤8192 := by
    rw [hnnPropagationHop,norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose]
    exact (add_le_add (hnnRuleTransition_norm_le _ _ hG) (hnnRuleTransition_norm_le _ _ hG)).trans_eq (by norm_num)
  rw [hnnPropagationBondBlock]
  refine (norm_add_le _ _).trans ((add_le_add hD (norm_sum_le _ _)).trans ?_)
  have hT : (∑ r : HNNRule, ‖if r.atBond width i then hnnPropagationHop r G else 0‖)≤(∑ _ : HNNRule, (8192:ℝ)) := by
    apply Finset.sum_le_sum
    intro r _
    split
    · exact hR r
    · simp
  exact (add_le_add (le_refl (2:ℝ)) hT).trans_eq (by norm_num [Finset.sum_const,Finset.card_univ,hRule,nsmul_eq_mul])

theorem hnnPhysicalPropagationMatrix_norm_le (width n : ℕ)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) ℂ) (hGate : ∀ i, (gate i)ᴴ*gate i=1) :
    ‖hnnPhysicalPropagationMatrix width (n+2) gate‖≤114690*(n+1 : ℝ) := by
  rw [← hnnPhysicalPropagationMatrix_exact (width := width) (length := n+2) gate]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (n+1), (114690:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      have h := liftSitePair_norm_le (ι := fun _ : Fin (n+2) => HNNBasis)
        (bondLeft i) (bondRight i) (hnnBondEnds_distinct i) (hnnPropagationBondBlock width i.val (gate i))
      simp only [operatorNorm_eq_l2] at h
      exact h.trans (hnnPropagationBondBlock_norm_le width i.val (gate i) (hGate i))
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

theorem hnnPhysicalPropagationMatrix_isHermitian (width n : ℕ)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) ℂ) :
    (hnnPhysicalPropagationMatrix width (n+2) gate).IsHermitian := by
  unfold hnnPhysicalPropagationMatrix
  apply Matrix.IsHermitian.sub
  · rw [Matrix.isHermitian_diagonal_iff]
    intro x
    exact IsSelfAdjoint.natCast _
  · exact Matrix.isHermitian_add_transpose_self _

theorem hnnInitializationMatrix_norm_le (length ancillas : ℕ) :
    ‖hnnInitializationMatrix length ancillas‖≤length := by
  rw [hnnInitializationMatrix]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin length, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      split
      · have h := liftSite_norm_le (ι := fun _ : Fin length => HNNBasis) i
          (hnnAncillaProjector (i.val==0))
        simp only [operatorNorm_eq_l2] at h
        exact h.trans (hnnProjector_norm_le _)
      · simp
    _ = _ := by simp [nsmul_eq_mul]

theorem hnnReadoutMatrix_norm_le (n : ℕ) : ‖hnnReadoutMatrix n‖≤1 := by
  have h := liftSite_norm_le (ι := fun _ : Fin (n+2) => HNNBasis) (Fin.last (n+1)) hnnRejectProjector
  simp only [operatorNorm_eq_l2] at h
  exact h.trans (hnnProjector_norm_le _)

def hnnVerifierPerturbation (width ancillas n : ℕ) (J : ℝ)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (HNNPhysicalBasis (n+2)) (HNNPhysicalBasis (n+2)) ℂ :=
  (J : ℂ) • hnnPhysicalPropagationMatrix width (n+2) gate +
    (J : ℂ) • hnnInitializationMatrix (n+2) ancillas + hnnReadoutMatrix n

theorem hnnVerifierPerturbation_norm_le (width ancillas n : ℕ) {J : ℝ} (hJ : 0≤J)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) ℂ) (hGate : ∀ i, (gate i)ᴴ*gate i=1) :
    opNorm (hnnVerifierPerturbation width ancillas n J gate) ≤ 114691*J*(n+2)+1 := by
  rw [operatorNorm_eq_l2,hnnVerifierPerturbation]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) (hnnReadoutMatrix_norm_le n)).trans ?_)
  rw [norm_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hJ]
  have h := add_le_add (mul_le_mul_of_nonneg_left (hnnPhysicalPropagationMatrix_norm_le width n gate hGate) hJ)
    (mul_le_mul_of_nonneg_left (hnnInitializationMatrix_norm_le (n+2) ancillas) hJ)
  have hN : J*114690*(n+1 : ℝ)≤J*114690*(n+2 : ℝ) := by gcongr; linarith
  push_cast at h ⊢
  linarith only [h,hN]

theorem hnnVerifierPerturbation_isHermitian (width ancillas n : ℕ) (J : ℝ)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) ℂ) :
    (hnnVerifierPerturbation width ancillas n J gate).IsHermitian := by
  have hA : (hnnInitializationMatrix (n+2) ancillas).IsHermitian := by
    rw [hnnInitializationMatrix_diagonal,Matrix.isHermitian_diagonal_iff]
    intro x
    simp
  have hR : (hnnReadoutMatrix n).IsHermitian := by
    rw [hnnReadoutMatrix_diagonal,Matrix.isHermitian_diagonal_iff]
    intro x
    simp
  exact ((hnnPhysicalPropagationMatrix_isHermitian width n gate).smul (Complex.conj_ofReal J) |>.add
    (hA.smul (Complex.conj_ofReal J))).add hR

end
end QMA1D
