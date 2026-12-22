import QMA1D.HNNRationalHamiltonian
import QMA1D.DyadicQuantumGates

/-! Stability of the eight-state compiler under dyadic entry approximations. -/

namespace QMA1D

open Matrix
open scoped Kronecker

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

local notation "P" => HNNPairBasis

private theorem hnnTransition_entry_error (r : HNNRule) (G H : Matrix (Fin 4) (Fin 4) ℂ)
    {ε : ℝ} (he : 0≤ε) (h : ∀ i j, ‖G i j-H i j‖≤ε) (i j : P) :
    ‖hnnRuleTransition r G i j-hnnRuleTransition r H i j‖≤ε := by
  simp only [hnnRuleTransition]
  split_ifs <;> first | exact h _ _ | simpa only [sub_self,norm_zero] using he

private theorem hnnHop_entry_error (r : HNNRule) (G H : Matrix (Fin 4) (Fin 4) ℂ)
    {ε : ℝ} (he : 0≤ε) (h : ∀ i j, ‖G i j-H i j‖≤ε) (i j : P) :
    ‖hnnPropagationHop r G i j-hnnPropagationHop r H i j‖≤2*ε := by
  let A := hnnRuleTransition r G
  let B := hnnRuleTransition r H
  change ‖-(A i j+star (A j i))- -(B i j+star (B j i))‖≤_
  rw [neg_sub_neg,norm_sub_rev,show A i j+star (A j i)-(B i j+star (B j i))=
    (A i j-B i j)+star (A j i-B j i) by rw [star_sub]; ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_star]
  exact (add_le_add (hnnTransition_entry_error r G H he h i j)
    (hnnTransition_entry_error r G H he h j i)).trans_eq (by ring)

private theorem hnnPropagation_entry_error (width e : ℕ) (G H : Matrix (Fin 4) (Fin 4) ℂ)
    {ε : ℝ} (he : 0≤ε) (h : ∀ i j, ‖G i j-H i j‖≤ε) (i j : P) :
    ‖hnnPropagationBondBlock width e G i j-hnnPropagationBondBlock width e H i j‖≤28*ε := by
  let S (g : Matrix (Fin 4) (Fin 4) ℂ) (r : HNNRule) : ℂ :=
    (if r.atBond width e then hnnPropagationHop r g else 0) i j
  have hEval (g : Matrix (Fin 4) (Fin 4) ℂ) :
      hnnPropagationBondBlock width e g i j=hnnPropagationDiagonalBlock (hnnBondPosition width e) i j+
        ∑ r : HNNRule, S g r := by
    simp only [hnnPropagationBondBlock,Matrix.add_apply,Matrix.sum_apply,S]
  rw [hEval G,hEval H,add_sub_add_left_eq_sub,← Finset.sum_sub_distrib]
  refine (norm_sum_le Finset.univ (fun r : HNNRule => S G r-S H r)).trans ?_
  have hS (r : HNNRule) : ‖S G r-S H r‖≤2*ε := by
    dsimp only [S]
    split_ifs
    · exact hnnHop_entry_error r G H he h i j
    · simpa only [sub_self,norm_zero] using mul_nonneg (by norm_num : (0 : ℝ)≤2) he
  have hCard : Fintype.card HNNRule=14 := by decide
  exact (Finset.sum_le_sum (g := fun _ => 2*ε) (fun r _ => hS r)).trans_eq
    (by simp only [Finset.sum_const,Finset.card_univ,hCard,nsmul_eq_mul,Nat.cast_ofNat]; ring)

/-- A uniform gate-entry error changes each normalized-size local block by a controlled amount. -/
theorem hnnGroupedHamiltonianBlock_gate_error (width ancillas n : ℕ) (D J : ℝ)
    (hJ : 0≤J) (G H : Fin (n+1) → Matrix (Fin 4) (Fin 4) ℂ) {ε : ℝ} (he : 0≤ε)
    (h : ∀ e i j, ‖G e i j-H e i j‖≤ε) (e : Fin (n+1)) :
    opNorm (hnnGroupedHamiltonianBlock width ancillas n D J J G e-
      hnnGroupedHamiltonianBlock width ancillas n D J J H e)≤114688*J*ε := by
  let f := (finProdFinEquiv (m := 8) (n := 8)).symm
  let p := hnnBasisIndexEquiv.symm.prodCongr hnnBasisIndexEquiv.symm
  have hEntry (i j : Fin 64) : ‖(hnnGroupedHamiltonianBlock width ancillas n D J J G e-
      hnnGroupedHamiltonianBlock width ancillas n D J J H e) i j‖≤J*(28*ε) := by
    have hP := hnnPropagation_entry_error width e.val (G e) (H e) he (h e) (p (f i)) (p (f j))
    simp only [hnnGroupedHamiltonianBlock,hnnGroupSiteTerms,hnnHamiltonianBondBlock,Matrix.sub_apply,
      Matrix.submatrix_apply,Matrix.reindex_apply,Matrix.add_apply,add_sub_add_right_eq_sub,
      hnnPhysicalBondBlock,Matrix.smul_apply,smul_eq_mul,add_sub_add_left_eq_sub,← mul_sub]
    change ‖(J : ℂ)*(hnnPropagationBondBlock width e.val (G e) (p (f i)) (p (f j))-
      hnnPropagationBondBlock width e.val (H e) (p (f i)) (p (f j)))‖≤_
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hJ]
    exact mul_le_mul_of_nonneg_left hP hJ
  exact (operatorNorm_le_card_mul_entry_bound _ hEntry).trans_eq (by simp [Fintype.card_fin]; ring)

private theorem hnnEmbedBond_sub {n : ℕ} (e : Fin (n-1))
    (A B : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ) :
    embedBond e A-embedBond e B=embedBond e (A-B) := by
  ext i j : 1
  simp only [embedBond,localMatrix,Matrix.of_apply,Matrix.sub_apply]
  split <;> simp

private theorem hnnEmbedBond_norm_le {n : ℕ} (e : Fin (n-1))
    (A : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ) : opNorm (embedBond e A)≤opNorm A := by
  have h : bondLeft e≠bondRight e := by
    intro h
    have hv := congrArg Fin.val h
    change e.val=e.val+1 at hv
    omega
  rw [← liftSitePair_embedBond e h]
  exact liftSitePair_norm_le _ _ _ _

def hnnBondArrayMatrix {n : ℕ} (A : Fin (n-1) → Matrix (Fin 64) (Fin 64) ℂ) :
    Matrix (Fin (8^n)) (Fin (8^n)) ℂ :=
  Matrix.reindex (spinBasis 8 n) (spinBasis 8 n)
    (∑ e, embedBond e (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (A e)))

theorem hnnBondArrayMatrix_error {n : ℕ} (A B : Fin (n-1) → Matrix (Fin 64) (Fin 64) ℂ)
    {ε : ℝ} (he : 0≤ε) (h : ∀ e, opNorm (A e-B e)≤ε) :
    opNorm (hnnBondArrayMatrix A-hnnBondArrayMatrix B)≤(n : ℝ)*ε := by
  let e := spinBasis 8 n
  let L := Matrix.reindexLinearEquiv ℂ ℂ e e
  let f := (finProdFinEquiv (m := 8) (n := 8)).symm
  let R := Matrix.reindexLinearEquiv ℂ ℂ f f
  let S (X : Fin (n-1) → Matrix (Fin 64) (Fin 64) ℂ) := ∑ e, embedBond e (R (X e))
  change opNorm (L (S A)-L (S B))≤_
  rw [← map_sub,Matrix.coe_reindexLinearEquiv,operatorNorm_reindex]
  unfold S
  rw [← Finset.sum_sub_distrib]
  simp only [hnnEmbedBond_sub,← map_sub]
  refine (operatorNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin (n-1), ε := Finset.sum_le_sum fun e _ =>
      (hnnEmbedBond_norm_le e (R (A e-B e))).trans
        ((operatorNorm_reindex f f (A e-B e)).trans_le (h e))
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n 1)) he

end
end QMA1D
