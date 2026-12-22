import QMA1D.PathXYZ
import QMA1D.XYZRounding

/-! The first reduction's energy bounds after rounding the physical XYZ coefficients. -/

namespace QMA1D

noncomputable section

/-- An explicit dyadic rounding of the first reduction's XYZ chain has
lower error at most 6η and upper error at most 4η. -/
theorem exists_pathRoundedXYZ_energy (inp : HNNInput) {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ H : XYZChain (nPath inp.n),
      let R := xyzChainRound (xyzRoundingBits (nPath inp.n) hη) H
      Emin inp.totalHamiltonian - 6 * η ≤ Emin R.toMatrix ∧
        Emin R.toMatrix ≤ Emin inp.totalHamiltonian + 4 * η := by
  obtain ⟨H, hLo, hHi⟩ := exists_pathPhysicalXYZ_energy inp hη hη₁
  let bits := xyzRoundingBits (nPath inp.n) hη
  let R := xyzChainRound bits H
  have hRound : |Emin R.toMatrix - Emin H.toMatrix| ≤ η :=
    (xyzChainRound_energy bits H).trans (xyzRoundingBits_spec _ hη)
  obtain ⟨hRL, hRU⟩ := abs_le.mp hRound
  refine ⟨H, ?_⟩
  change Emin inp.totalHamiltonian - 6 * η ≤ Emin R.toMatrix ∧
    Emin R.toMatrix ≤ Emin inp.totalHamiltonian + 4 * η
  exact ⟨by linarith, by linarith⟩

end
end QMA1D
