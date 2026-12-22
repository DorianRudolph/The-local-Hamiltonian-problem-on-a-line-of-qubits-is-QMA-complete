import QMA1D.HNNDyadicSchedule
import QMA1D.GaussianRationalBits

/-! Each finite verifier gate has coordinates of the selected binary width. -/

namespace QMA1D

open Matrix
open scoped Kronecker

set_option maxHeartbeats 1500000

theorem rationalHadamardFactor_bits (p : ℕ) : RatFitsBits (p+1) (rationalHadamardFactor p) := by
  apply ratFitsBits_dyadicUnit
  · have h₀ : 0≤rationalHadamardFactor p := by unfold rationalHadamardFactor rationalSqrtDyadic; positivity
    rw [abs_of_nonneg h₀]
    have h := (rationalSqrtDyadic_interval (x := 1/2) (by norm_num) p).1
    simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at h
    have h₁ : Real.sqrt (1/2 : ℝ)≤1 := (Real.sqrt_le_iff).mpr (by norm_num)
    exact_mod_cast h.trans h₁
  · exact ⟨rationalSqrtIndex (1/2) p,rfl⟩

theorem dyadicCircuitSingleGate_bits (p : ℕ) (g : CircuitSingleGate) (i j : Fin 2) :
    GaussianRatFitsBits (p+1) (dyadicCircuitSingleGate p g i j) := by
  have hr := rationalHadamardFactor_bits p
  have hn := ratFitsBits_neg hr
  have h₀ : RatFitsBits (p+1) (0 : ℚ) := ratFitsBits_mono (by omega) (by unfold RatFitsBits; decide : RatFitsBits 1 0)
  have hZ := GaussianRatFitsBits.zero.mono (show 1≤p+1 by omega)
  have hO := GaussianRatFitsBits.one.mono (show 1≤p+1 by omega)
  cases g <;> fin_cases i <;> fin_cases j <;> first | exact hZ | exact hO | exact ⟨hr,h₀⟩ | exact ⟨hn,h₀⟩ | exact ⟨hr,hr⟩ | exact ⟨hr,hn⟩

theorem dyadicCircuitAdjacentGate_bits (p : ℕ) (g : CircuitAdjacentGate) (i j : Fin 4) :
    GaussianRatFitsBits (p+1) (dyadicCircuitAdjacentGate p g i j) := by
  have hZ := GaussianRatFitsBits.zero.mono (show 1≤p+1 by omega)
  have hO := GaussianRatFitsBits.one.mono (show 1≤p+1 by omega)
  cases g with
  | left a =>
    simp only [dyadicCircuitAdjacentGate,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    split
    · rw [mul_one]
      exact dyadicCircuitSingleGate_bits ..
    · rw [mul_zero]
      exact hZ
  | right a =>
    simp only [dyadicCircuitAdjacentGate,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    split
    · rw [one_mul]
      exact dyadicCircuitSingleGate_bits ..
    · rw [zero_mul]
      exact hZ
  | cnot => fin_cases i <;> fin_cases j <;> first | exact hZ | exact hO
  | swap => fin_cases i <;> fin_cases j <;> first | exact hZ | exact hO

theorem hnnDyadicGateSchedule_bits {w : ℕ} (g : FiniteAdjacentCircuit w) (p : ℕ)
    (e : Fin (2*w*(g.length+1)-1)) (i j : Fin 4) :
    GaussianRatFitsBits (p+1) (hnnDyadicGateSchedule g p e i j) := by
  unfold hnnDyadicGateSchedule
  cases (hnnWireGateSlot w g e.val) with
  | some a => exact dyadicCircuitAdjacentGate_bits p a i j
  | none =>
    change GaussianRatFitsBits _ ((1 : Matrix (Fin 4) (Fin 4) GaussianRat) i j)
    rw [Matrix.one_apply]
    split
    · exact GaussianRatFitsBits.one.mono (by omega)
    · exact GaussianRatFitsBits.zero.mono (by omega)

end QMA1D
