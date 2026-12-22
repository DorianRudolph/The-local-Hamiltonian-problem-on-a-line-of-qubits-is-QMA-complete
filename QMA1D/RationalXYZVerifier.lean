import QMA1D.RationalXYZ
import QMA1D.FixedExchangeSamplerComplexity
import QMA1D.PauliMeasurementGates

/-! Extract the sampler's integer inputs from rational coefficients on a common dyadic mesh. -/

namespace QMA1D

def rationalMeshNumerator (bits : ℕ) (x : ℚ) : ℤ := ⌊(2 : ℚ)^bits*x⌋

def RationalXYZChain.onMesh {n : ℕ} (H : RationalXYZChain n) (bits : ℕ) : DyadicXYZChain n where
  exponent := bits
  scalar := rationalMeshNumerator bits H.scalar
  exchange e a := rationalMeshNumerator bits (H.exchange e a)
  field i a := rationalMeshNumerator bits (H.field i a)

private theorem rationalMeshNumerator_exact {bits : ℕ} {x : ℚ} (h : ∃ z : ℤ, (x : ℝ)=(z : ℝ)/2^bits) :
    (rationalMeshNumerator bits x : ℝ)/2^bits=(x : ℝ) := by
  obtain ⟨z,hz⟩ := h
  have hQ : x=(z : ℚ)/2^bits := by exact_mod_cast hz
  have hE : (2 : ℚ)^bits*x=(z : ℚ) := by rw [hQ,mul_div_cancel₀ _ (by positivity)]
  rw [rationalMeshNumerator,hE,Int.floor_intCast,← hz]

theorem RationalXYZChain.onMesh_exact {n : ℕ} (H : RationalXYZChain n) (bits : ℕ)
    (hS : ∃ z : ℤ, (H.scalar : ℝ)=(z : ℝ)/2^bits)
    (hJ : ∀ i a, ∃ z : ℤ, (H.exchange i a : ℝ)=(z : ℝ)/2^bits)
    (hF : ∀ i a, ∃ z : ℤ, (H.field i a : ℝ)=(z : ℝ)/2^bits) : (H.onMesh bits).toXYZ=H.interpret := by
  unfold DyadicXYZChain.toXYZ RationalXYZChain.interpret RationalXYZChain.onMesh
  congr 1
  · exact rationalMeshNumerator_exact hS
  · exact funext fun i => funext fun a => rationalMeshNumerator_exact (hJ i a)
  · exact funext fun i => funext fun a => rationalMeshNumerator_exact (hF i a)

theorem RationalXYZChain.onMesh_fixedExchange {n : ℕ} (H : RationalXYZChain n) (bits : ℕ)
    (hS : H.interpret.scalar=0) (hJ : ∀ i a, H.interpret.exchange i a=fixedPhysicalExchange i.val a)
    (hF : ∀ i a, ∃ z : ℤ, H.interpret.field i a=(z : ℝ)/2^bits) : (H.onMesh bits).toXYZ=H.interpret := by
  refine H.onMesh_exact bits ⟨0,?_⟩ (fun i a => ?_) hF
  · change H.interpret.scalar=_
    rw [hS,Int.cast_zero,zero_div]
  · change ∃ z : ℤ, H.interpret.exchange i a=(z : ℝ)/2^bits
    rw [hJ]
    unfold fixedPhysicalExchange
    split
    · refine ⟨-(2:ℤ)^bits,?_⟩
      push_cast
      field_simp
    · exact ⟨0,by simp⟩

end QMA1D
