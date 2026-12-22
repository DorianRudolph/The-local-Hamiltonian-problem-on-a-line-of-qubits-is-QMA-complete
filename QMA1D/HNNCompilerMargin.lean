import QMA1D.HNNCompilerParameters

/-! The unnormalized compiler has an explicit inverse-cubic threshold separation. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

theorem hnnCompiledVerifier_raw_gap {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (ancillas : ℕ) (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ) :
    let H := hnnCompiledVerifier hw hr ancillas gate
    H.n=2*width*rounds ∧ H.b-H.a=1/(12*((hnnCompiledClockTrace width rounds).length+1 : ℝ)) ∧
      1/(168*((2*width*rounds : ℕ) : ℝ)^3)≤H.b-H.a := by
  let L := 2*width*rounds
  let N := (hnnCompiledClockTrace width rounds).length+1
  let H := hnnCompiledVerifier hw hr ancillas gate
  have hL₂ : 2≤L := (by omega : 2≤2*width).trans (Nat.le_mul_of_pos_right _ hr)
  have hL : 1≤L := (by decide : 1≤2).trans hL₂
  have hN : 0<(N : ℝ) := by dsimp only [N]; positivity
  have hRaw : H.n=L ∧ H.a=1/(3*(N : ℝ)) ∧ H.b=5/(12*(N : ℝ)) := by
    change (hnnCompiledVerifier hw hr ancillas gate).n=_ ∧
      (hnnCompiledVerifier hw hr ancillas gate).a=_ ∧ (hnnCompiledVerifier hw hr ancillas gate).b=_
    rw [hnnCompiledVerifier_integer_parameters]
    simp only [hnnRawHamiltonianAt,hnnRawHamiltonian,hnnCompileRawThresholds,
      Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat]
    exact ⟨Nat.sub_add_cancel hL₂,rfl,rfl⟩
  have hGap : H.b-H.a=1/(12*(N : ℝ)) := by
    rw [hRaw.2.1,hRaw.2.2]
    field_simp
    <;> ring
  have hNbound : N≤14*L^3 := by
    have hTrace := hnnCompiledClockTrace_length_le width rounds
    have h₀ : 1≤L^3 := one_le_pow₀ hL
    have h₁ : L≤L^3 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (n := L) hL (show 1≤3 by decide)
    have h₂ : L^2≤L^3 := Nat.pow_le_pow_right hL (by decide)
    calc
      _ ≤ hnnClockScanLimit L+1 := Nat.succ_le_succ hTrace
      _ = 4*L^3+3*L^2+4*L+3 := by unfold hnnClockScanLimit; ring
      _ ≤ 4*L^3+3*L^3+4*L^3+3*L^3 := by
        gcongr
        simpa only [mul_one] using Nat.mul_le_mul_left 3 h₀
      _ = _ := by ring
  have hNbound' : (N : ℝ)≤14*(L : ℝ)^3 := by exact_mod_cast hNbound
  refine ⟨hRaw.1,by simpa only [N,Nat.cast_succ] using hGap,?_⟩
  rw [hGap]
  apply one_div_le_one_div_of_le (by positivity)
  have h := mul_le_mul_of_nonneg_left hNbound' (by norm_num : (0 : ℝ)≤12)
  exact h.trans_eq (by ring)

end
end QMA1D
