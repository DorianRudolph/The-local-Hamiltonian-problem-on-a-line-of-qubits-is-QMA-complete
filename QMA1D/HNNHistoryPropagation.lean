import QMA1D.HNNPinnedClockPath
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-! The unitary change of coordinates for a legal or truncated computation path. -/

namespace QMA1D

section

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Accumulate the gates up to a clock position. -/
def historyPrefix (gate : ℕ → G ≃ₗᵢ[ℂ] G) : ℕ → G ≃ₗᵢ[ℂ] G
  | 0 => LinearIsometryEquiv.refl ℂ G
  | t+1 => (historyPrefix gate t).trans (gate t)

/-- Remove the cumulative computation from the state at each clock position. -/
def historyClockCoordinates (gate : ℕ → G ≃ₗᵢ[ℂ] G) (f : ℕ → G) (t : ℕ) : G :=
  (historyPrefix gate t).symm (f t)

theorem historyClockCoordinates_norm (gate : ℕ → G ≃ₗᵢ[ℂ] G) (f : ℕ → G) (t : ℕ) :
    ‖historyClockCoordinates gate f t‖ = ‖f t‖ := (historyPrefix gate t).symm.norm_map _

theorem historyClockCoordinates_difference (gate : ℕ → G ≃ₗᵢ[ℂ] G) (f : ℕ → G) (t : ℕ) :
    ‖historyClockCoordinates gate f (t+1) - historyClockCoordinates gate f t‖ = ‖f (t+1) - gate t (f t)‖ := by
  let U := historyPrefix gate (t+1)
  have hU (x : G) : U x = gate t (historyPrefix gate t x) := rfl
  have hFirst : U (historyClockCoordinates gate f (t+1)) = f (t+1) := U.apply_symm_apply _
  have hSecond : U (historyClockCoordinates gate f t) = gate t (f t) := by
    rw [hU]
    exact congrArg (gate t) ((historyPrefix gate t).apply_symm_apply _)
  rw [← U.norm_map (historyClockCoordinates gate f (t+1) - historyClockCoordinates gate f t),
    map_sub, hFirst, hSecond]

/-- Propagation energy on a path of adjacent unitary transitions. -/
noncomputable def historyPropagationEnergy (gate : ℕ → G ≃ₗᵢ[ℂ] G) (f : ℕ → G) (n : ℕ) : ℝ :=
  (1/2 : ℝ) * ∑ t ∈ Finset.range n, ‖f (t+1) - gate t (f t)‖^2

theorem historyPropagationEnergy_clock (gate : ℕ → G ≃ₗᵢ[ℂ] G) (f : ℕ → G) (n : ℕ) :
    historyPropagationEnergy gate f n = (1/2 : ℝ) * ∑ t ∈ Finset.range n,
      ‖historyClockCoordinates gate f (t+1) - historyClockCoordinates gate f t‖^2 := by
  simp only [historyPropagationEnergy, historyClockCoordinates_difference]

/-- The zero propagation-energy vectors are exactly the trajectories of the gate sequence. -/
theorem historyPropagationEnergy_zero_iff (gate : ℕ → G ≃ₗᵢ[ℂ] G) (f : ℕ → G) (n : ℕ) :
    historyPropagationEnergy gate f n = 0 ↔ ∀ t ≤ n, f t = historyPrefix gate t (f 0) := by
  constructor
  · intro h
    have hSum : (∑ t ∈ Finset.range n, ‖f (t+1) - gate t (f t)‖^2) = 0 := by
      unfold historyPropagationEnergy at h
      exact (mul_eq_zero.mp h).resolve_left (by norm_num)
    have hEach := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hSum
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      have h := hEach t (Finset.mem_range.mpr ht)
      have hNorm : ‖f (t+1) - gate t (f t)‖ = 0 := by
        exact (mul_eq_zero.mp (by simpa only [pow_two] using h)).elim id id
      have hGate := sub_eq_zero.mp (norm_eq_zero.mp hNorm)
      rw [hGate, ih (Nat.le_of_succ_le ht)]
      rfl
  · intro h
    unfold historyPropagationEnergy
    rw [Finset.sum_eq_zero]
    · rw [mul_zero]
    · intro t ht
      have ht' := Finset.mem_range.mp ht
      rw [h (t+1) ht', h t ht'.le]
      change ‖gate t (historyPrefix gate t (f 0)) - gate t (historyPrefix gate t (f 0))‖^2 = 0
      simp

/-- A terminated computation path with an endpoint penalty has an inverse-square energy lower bound. -/
theorem historyPropagationEnergy_pinned_lower (gate : ℕ → G ≃ₗᵢ[ℂ] G) (f : ℕ → G) (n : ℕ)
    (hNorm : ∑ t ∈ Finset.range (n+1), ‖f t‖^2 = 1) :
    1 / (2 * (n+1 : ℝ)^2) ≤ (1/2 : ℝ)*‖f 0‖^2 + historyPropagationEnergy gate f n := by
  have h := pinnedClockPath_normalized_energy (historyClockCoordinates gate f) n (by
    simpa only [historyClockCoordinates_norm] using hNorm)
  rw [historyPropagationEnergy]
  simp only [historyClockCoordinates_norm, historyClockCoordinates_difference] at h
  linarith

end

end QMA1D
