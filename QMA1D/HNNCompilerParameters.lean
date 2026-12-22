import QMA1D.HNNCompiler
import QMA1D.HNNFiniteClockProgram

/-! The compiler's penalty strengths and raw promise gap use executable integer formulas. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def hnnCompilePropagationWeight (length : ℕ) : ℕ :=
  10000*(hnnClockScanLimit length+1)^2

def hnnCompileVerifierBudget (length : ℕ) : ℕ :=
  114691*hnnCompilePropagationWeight length*length+1

def hnnCompileParentWeight (length duration : ℕ) : ℕ :=
  let M := hnnCompileVerifierBudget length
  2*M+24*M^2*duration+1

def hnnCompileRawThresholds (duration : ℕ) : ℚ × ℚ :=
  (1/(3*(duration : ℚ)),5/(12*(duration : ℚ)))

theorem hnnCompileWeights_poly (length duration : ℕ) (hL : 1≤length)
    (hN : duration≤hnnClockScanLimit length+1) :
    hnnCompilePropagationWeight length ≤ 1960000*length^6 ∧
    hnnCompileVerifierBudget length ≤ 224794360001*length^7 ∧
    hnnCompileParentWeight length duration ≤ (24*224794360001^2*14+2*224794360001+1)*length^17 := by
  let L := length
  let R := hnnClockScanLimit L+1
  let J := hnnCompilePropagationWeight L
  let M := hnnCompileVerifierBudget L
  have hb (k m : ℕ) (h : k≤m) : L^k≤L^m := Nat.pow_le_pow_right hL h
  have hR : R≤14*L^3 := by
    have h₁ := hb 0 3 (by decide)
    have h₂ := hb 1 3 (by decide)
    have h₃ := hb 2 3 (by decide)
    simp only [R,hnnClockScanLimit,pow_zero,pow_one] at h₁ h₂ h₃ ⊢
    calc
      _ = 4*L^3+3*L^2+4*L+3 := by ring
      _ ≤ 4*L^3+3*L^3+4*L^3+3*L^3 := by
        gcongr
        simpa only [mul_one] using Nat.mul_le_mul_left 3 h₁
      _ = 14*L^3 := by ring
  have hJ : J≤1960000*L^6 := by
    change 10000*R^2≤_
    calc
      _ ≤ 10000*(14*L^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hR _)
      _ = _ := by ring
  have hM : M≤224794360001*L^7 := by
    change 114691*J*L+1≤_
    have hOne := hb 0 7 (by decide)
    rw [pow_zero] at hOne
    calc
      _ ≤ 114691*(1960000*L^6)*L+L^7 := by gcongr
      _ = _ := by ring
  refine ⟨hJ,hM,?_⟩
  have hN' : duration≤14*L^3 := hN.trans hR
  change 2*M+24*M^2*duration+1≤_
  have hOne := hb 0 17 (by decide)
  rw [pow_zero] at hOne
  calc
    _ ≤ 2*(224794360001*L^7)+24*(224794360001*L^7)^2*(14*L^3)+L^17 := by gcongr
    _ ≤ 2*(224794360001*L^17)+24*(224794360001*L^7)^2*(14*L^3)+L^17 := by
      gcongr
      decide
    _ = _ := by change _ = _*L^17; ring

noncomputable section

theorem hnnCompiledVerifier_integer_parameters {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (ancillas : ℕ) (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ) :
    let L := 2*width*rounds
    let N := (hnnCompiledClockTrace width rounds).length+1
    let a := (hnnCompileRawThresholds N).1
    let b := (hnnCompileRawThresholds N).2
    let hl : 2≤L := (by omega : 2≤2*width).trans (Nat.le_mul_of_pos_right _ hr)
    let hab : (a : ℝ)<(b : ℝ) := by
      have hN : 0<(N : ℚ) := by positivity
      have h : (1/(3*(N : ℚ)))<5/(12*(N : ℚ)) := by
        have h₁ : 1/(3*(N : ℚ))=(1/3)/N := by field_simp
        have h₂ : 5/(12*(N : ℚ))=(5/12)/N := by field_simp
        rw [h₁,h₂]
        exact div_lt_div_of_pos_right (by norm_num) hN
      change (((1/(3*(N : ℚ)) : ℚ) : ℝ)) < ((5/(12*(N : ℚ)) : ℚ) : ℝ)
      exact Rat.cast_lt.mpr h
    hnnCompiledVerifier hw hr ancillas gate =
      hnnRawHamiltonianAt width ancillas L hl (hnnCompileParentWeight L N) (hnnCompilePropagationWeight L) a b hab gate := by
  let L := 2*width*rounds
  let N := (hnnCompiledClockTrace width rounds).length+1
  have hN : 0<(N : ℝ) := by dsimp only [N]; positivity
  have hT := hnnCompiledClockTrace_length hw (hnnVerifierPathStart hw hr).val (hnnVerifierPathStart_initial hw hr)
  have heN : (((hnnClockGraph width rounds hw).pathEndIndex (hnnVerifierPathStart hw hr).val : ℕ) : ℝ)+1=(N : ℝ) := by
    dsimp only [N]
    rw [← hT,Nat.cast_succ]
  have hJ : ((hnnCompilePropagationWeight L : ℕ) : ℝ) =
      10000*(((hnnClockGraph width rounds hw).rankLimit : ℕ) + 1 : ℝ)^2 := by
    simp only [hnnCompilePropagationWeight,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    rfl
  have hM : ((hnnCompileVerifierBudget L : ℕ) : ℝ)=114691*hnnCompilePropagationWeight L*L+1 := by
    simp [hnnCompileVerifierBudget]
  have hD : parentPenaltyScale 1 (114691*hnnCompilePropagationWeight L*L+1) (1/(24*(N : ℝ))) =
      hnnCompileParentWeight L N := by
    rw [← hM,parentPenaltyScale,div_one]
    let M := hnnCompileVerifierBudget L
    change ⌈2*(M : ℝ)+(M : ℝ)^2/(1/(24*(N : ℝ)))+1⌉₊=_
    rw [show 2*(M : ℝ)+(M : ℝ)^2/(1/(24*(N : ℝ)))+1=(hnnCompileParentWeight L N : ℝ) by
      simp only [hnnCompileParentWeight,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one]
      change 2*(M : ℝ)+(M : ℝ)^2/(1/(24*(N : ℝ)))+1=2*(M : ℝ)+24*(M : ℝ)^2*(N : ℝ)+1
      rw [div_div_eq_mul_div,div_one]
      ring]
    exact Nat.ceil_natCast _
  have hD' := hD
  dsimp only [L] at hJ hD'
  simp only [hnnCompiledVerifier,heN,← hJ,hD',hnnCompileRawThresholds,Rat.cast_div,Rat.cast_ofNat,
    Rat.cast_one,Rat.cast_mul,Rat.cast_natCast]
  rfl

end
end QMA1D
