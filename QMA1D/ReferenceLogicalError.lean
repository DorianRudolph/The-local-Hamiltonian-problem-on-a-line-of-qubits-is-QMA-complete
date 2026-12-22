import QMA1D.ResponseEffectiveHamiltonian
import QMA1D.KroneckerNorm
import QMA1D.ResponseByproductBounds

/-! Uniform ground-energy error from approximating the bounded local logical terms. -/

namespace QMA1D

open Matrix

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

local instance logicalBlockNonempty {m : ℕ} (b : ReferenceBlock m) : Nonempty (ReferenceLogicalBlock b) := by
  cases b <;> infer_instance

local instance logicalStateNonempty (m : ℕ) : Nonempty (ReferenceLogicalState m) :=
  inferInstanceAs (Nonempty (∀ b : ReferenceBlock m, ReferenceLogicalBlock b))

private theorem referenceEdgePauli_norm {m : ℕ} (e : Fin m) (a : Fin 9) :
    opNorm (referenceEdgeLogicalLift e (responsePauliProduct (responseChartPauliPair a)))≤1 := by
  letI : Nonempty (ReferenceEdgeSpectatorState e) :=
    ⟨((referenceEdgeLogicalCoordinates e) (Classical.choice (logicalStateNonempty m))).2⟩
  rw [referenceEdgeLogicalLift_apply,operatorNorm_reindex]
  exact (operatorNorm_kronecker_one_le _).trans
    (responsePauliProduct_opNorm_le_one _)

private theorem referenceLogicalField_norm {m : ℕ} (i : Fin (m+1)) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    opNorm (referenceLogicalFieldLift i A)≤opNorm A :=
  liftSite_norm_le (ι := ReferenceLogicalBlock (m := m)) (Sum.inl i) A

private theorem referenceLogicalField_sub {m : ℕ} (i : Fin (m+1)) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    referenceLogicalFieldLift i A-referenceLogicalFieldLift i B=referenceLogicalFieldLift i (A-B) :=
  (liftSite_sub (ι := ReferenceLogicalBlock (m := m)) (Sum.inl i) A B).symm

attribute [local irreducible] referenceLogicalFieldLift referenceEdgeLogicalLift

theorem referenceLogicalHamiltonian_error {m : ℕ} (J L : Fin m → Fin 9 → ℝ)
    (K N : Fin (m+1) → Matrix (Fin 2) (Fin 2) ℂ) {ε : ℝ} (hε : 0≤ε)
    (hJ : ∀ e a, |J e a-L e a|≤ε) (hK : ∀ i, opNorm (K i-N i)≤ε) :
    opNorm (referenceLogicalHamiltonian J K-referenceLogicalHamiltonian L N)≤10*(m+1 : ℝ)*ε := by
  have hE (e : Fin m) (a : Fin 9) : opNorm (((J e a-L e a : ℝ) : ℂ) •
      referenceEdgeLogicalLift e (responsePauliProduct (responseChartPauliPair a)))≤ε := by
    refine (operatorNorm_smul_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (referenceEdgePauli_norm e a)).trans (hJ e a)
  have hF (i : Fin (m+1)) : opNorm (referenceLogicalFieldLift i (K i-N i))≤ε :=
    (referenceLogicalField_norm i _).trans (hK i)
  have hEq : referenceLogicalHamiltonian J K-referenceLogicalHamiltonian L N =
      referenceLogicalHamiltonian (fun e a => J e a-L e a) (fun i => K i-N i) := by
    unfold referenceLogicalHamiltonian
    rw [add_sub_add_comm,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [Complex.ofReal_sub,sub_smul]
    · exact Finset.sum_congr rfl fun i _ => referenceLogicalField_sub i (K i) (N i)
  rw [hEq,referenceLogicalHamiltonian]
  have hB (e : Fin m) : opNorm (∑ a : Fin 9, ((J e a-L e a : ℝ) : ℂ) •
        referenceEdgeLogicalLift e (responsePauliProduct (responseChartPauliPair a)))≤9*ε := by
    refine (operatorNorm_sum_le _ _).trans ((Finset.sum_le_sum (fun a _ => hE e a)).trans_eq ?_)
    simp [nsmul_eq_mul]
  refine (operatorNorm_add_le _ _).trans ?_
  refine (add_le_add ((operatorNorm_sum_le _ _).trans (Finset.sum_le_sum (fun e _ => hB e)))
    ((operatorNorm_sum_le _ _).trans (Finset.sum_le_sum (fun i _ => hF i)))).trans ?_
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
  nlinarith only [hε]

theorem referenceLogicalHamiltonian_energy_error {m : ℕ} (J L : Fin m → Fin 9 → ℝ)
    (K N : Fin (m+1) → Matrix (Fin 2) (Fin 2) ℂ) (A : ReferenceLogicalMatrix m) {ε : ℝ} (hε : 0≤ε)
    (hJ : ∀ e a, |J e a-L e a|≤ε) (hK : ∀ i, opNorm (K i-N i)≤ε) :
    |Emin (referenceLogicalHamiltonian J K+A)-Emin (referenceLogicalHamiltonian L N+A)|≤10*(m+1 : ℝ)*ε := by
  let e := Fintype.equivFin (ReferenceLogicalState m)
  letI : NeZero (Fintype.card (ReferenceLogicalState m)) := ⟨Fintype.card_ne_zero⟩
  let F := Matrix.reindexLinearEquiv ℂ ℂ e e
  have hf (B : ReferenceLogicalMatrix m) : Emin (F B)=Emin B := emin_reindex e B
  have hA := emin_sub_abs_le_opNorm (F (referenceLogicalHamiltonian J K+A)) (F (referenceLogicalHamiltonian L N+A))
  rw [hf,hf,← map_sub F,add_sub_add_right_eq_sub,Matrix.coe_reindexLinearEquiv,operatorNorm_reindex] at hA
  exact hA.trans (referenceLogicalHamiltonian_error J L K N hε hJ hK)

end
end QMA1D
