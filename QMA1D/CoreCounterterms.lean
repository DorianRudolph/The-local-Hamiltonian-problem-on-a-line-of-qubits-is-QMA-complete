import QMA1D.CoreGroundSpace

/-! Synthesis of a requested logical field by the three clean physical field slots. -/

namespace QMA1D

open Matrix

noncomputable section

/-- A real linear combination of X on the right endpoint and Y and Z on
the left realizes any logical Pauli field up to an explicit scalar. -/
theorem coreGround_synthesizeField (t : PauliAxis → ℝ) :
    ∃ (f : PauliAxis → ℝ) (ν : ℝ),
      matrixPullback coreGroundCode.mat
        (∑ a, (f a : ℂ) • physicalCoreEndpoint (coreControlRight a) (pauliMat a)) =
          (ν : ℂ) • 1 + ∑ a, (t a : ℂ) • pauliMat a := by
  let F := physicalCoreFieldMatrix coreGroundLevel
  obtain ⟨f, hf⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr coreGroundFieldMatrix_isUnit) t
  have hc (a : PauliAxis) : ∃ ν : ℝ,
      matrixPullback coreGroundCode.mat (physicalCoreEndpoint (coreControlRight a) (pauliMat a)) =
        (ν : ℂ) • 1 + ∑ b, (F b a : ℂ) • pauliMat b :=
    physicalCoreControl_compress coreGroundLevel a
  choose ν hν using hc
  refine ⟨f, ∑ a, f a * ν a, ?_⟩
  have hf' (b : PauliAxis) : ∑ a, F b a * f a = t b := congrFun hf b
  simp only [map_sum, map_smul, hν, smul_add, Finset.smul_sum, smul_smul, Finset.sum_add_distrib,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_smul]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hCoeff : ∑ a, (f a : ℂ) * (F b a : ℂ) = t b := by
    simpa only [Complex.ofReal_sum, Complex.ofReal_mul, mul_comm] using congrArg Complex.ofReal (hf' b)
  rw [← Finset.sum_smul, hCoeff]

end
end QMA1D
