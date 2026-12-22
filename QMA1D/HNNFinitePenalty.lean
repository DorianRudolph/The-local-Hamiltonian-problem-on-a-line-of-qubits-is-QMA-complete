import QMA1D.HNNHamiltonianNorms

/-! A polynomial forbidden-configuration penalty preserves the projected verifier energy. -/

namespace QMA1D

open Matrix

noncomputable section

set_option maxHeartbeats 1500000

def hnnVerifierPerturbationBudget (n : ℕ) (J : ℝ) : ℝ := 114691*J*(n+2)+1

theorem hnnVerifier_parentProjection (width ancillas n : ℕ) (a b : ℝ) (hab : a<b)
    [Nonempty (HNNPhysicalBasis (n+2))] [Nonempty (HNNAllowedPhysicalBasis width (n+2))]
    {J η : ℝ} (hJ : 0≤J) (hη : 0<η)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) ℂ) (hGate : ∀ i, (gate i)ᴴ*gate i=1) :
    let V := hnnVerifierPerturbation width ancillas n J gate
    let W := hnnAllowedBasisColumns width (n+2)
    let Δ := parentPenaltyScale 1 (hnnVerifierPerturbationBudget n J) η
    let H := hnnRawHamiltonian width ancillas n Δ J J a b hab gate
    Emin (matrixPullback W V)-η≤Emin H.toMatrix ∧
      Emin H.toMatrix≤Emin (matrixPullback W V) := by
  let V := hnnVerifierPerturbation width ancillas n J gate
  let W := hnnAllowedBasisColumns width (n+2)
  let Δ := parentPenaltyScale 1 (hnnVerifierPerturbationBudget n J) η
  let H := hnnRawHamiltonian width ancillas n Δ J J a b hab gate
  have hEnergy := parent_projection_energy_bounds_fintype W
    (hnnAllowedBasisColumns_isometry width (n+2))
    (hnnPenaltyMatrix width (n+2)) V (by norm_num : (0:ℝ)<1) hη
    (hnnPenaltyMatrix_hermitian width (n+2)) (hnnVerifierPerturbation_isHermitian width ancillas n J gate)
    (hnnPenaltyMatrix_compression width (n+2))
    (by simpa only [Complex.ofReal_one,one_smul] using hnnPenaltyMatrix_gap width (n+2))
    (show opNorm V≤hnnVerifierPerturbationBudget n J from hnnVerifierPerturbation_norm_le width ancillas n hJ gate hGate)
  have he := emin_reindex (hnnPhysicalIndex (n+2)).symm H.toMatrix
  change Emin (H.toMatrix.submatrix (hnnPhysicalIndex (n+2)) (hnnPhysicalIndex (n+2)))=Emin H.toMatrix at he
  rw [hnnRawHamiltonian_energyTerms] at he
  change Emin ((Δ : ℂ) • hnnPenaltyMatrix width (n+2)+V)=Emin H.toMatrix at he
  exact ⟨hEnergy.1.trans_eq he,he.symm.trans_le hEnergy.2⟩

end
end QMA1D
