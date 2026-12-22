import QMA1D.BinaryHNNCompiler

/-! Polynomial charged work and logarithmic coefficient width for the finite verifier compiler. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem binaryHNNCompileBudget_polynomial {ι : Type*} {input L N p g : ι → ℕ}
    (hL : PolynomialResourceBound input L) (hN : PolynomialResourceBound input N)
    (hp : PolynomialResourceBound input p) (hg : PolynomialResourceBound input g) :
    PolynomialResourceBound input (fun i => binaryHNNCompileBudget (L i) (N i) (p i) (g i)) := by
  simp only [binaryHNNCompileBudget,hnnCompiledClockCountBudget,hnnClockScanLimit,binaryHNNSetupBudget,
    binaryHNNWidth,binaryRationalSqrtDyadicBudget,BinaryRationalExpression.stepBudget,
    rationalInstructionBudget,binaryRationalNormalizeBudget]
  solve_polynomial_resource

theorem binaryHNNCompile_polynomial_work :
    ∃ c d : ℕ, ∀ {w : ℕ} (hw : 2≤w) (a : ℕ) (g : FiniteAdjacentCircuit w),
      (binaryHNNCompile hw a g).2≤c*(w+g.length+1)^d := by
  let Input := Σ w : ℕ, FiniteAdjacentCircuit w
  let input (i : Input) := i.1+i.2.length
  let width (i : Input) := i.1
  let g (i : Input) := i.2.length
  let L (i : Input) := 2*width i*(g i+1)
  let N (i : Input) := (hnnCompiledClockTrace (width i) (g i+1)).length+1
  let p (i : Input) := hnnCompileGatePrecision (L i) (N i)
  have hw : PolynomialResourceBound input width :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input width; omega)
  have hg : PolynomialResourceBound input g :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input g; omega)
  have hL : PolynomialResourceBound input L := by unfold L; solve_polynomial_resource
  have hClock : PolynomialResourceBound input (fun i => hnnClockScanLimit (L i)+1) := by
    simp only [hnnClockScanLimit]
    solve_polynomial_resource
  have hN : PolynomialResourceBound input N := hClock.of_le
    (fun i => Nat.succ_le_succ (hnnCompiledClockTrace_length_le (width i) (g i+1)))
  have hbits : PolynomialResourceBound input (fun i => 16*(L i+N i+18+48*(L i+N i+18+1)+1)) := by
    solve_polynomial_resource
  have hp : PolynomialResourceBound input p := hbits.of_le (fun i => by
    let R := binaryHNNSetup (L i) (N i)
    have h := (binaryHNNSetup_spec (L i) (N i)).2.2.2.1
    have he : R.1.precision=p i := h.1
    exact he ▸ h.2)
  obtain ⟨c,d,hCost⟩ := binaryHNNCompileBudget_polynomial hL hN hp hg
  refine ⟨c,d,?_⟩
  intro w hW a C
  exact (binaryHNNCompile_spec hW a C).2.2.2.2.2.trans (hCost ⟨w,C⟩)

theorem binaryHNNCompile_encoding :
    ∃ c : ℕ, ∀ {w : ℕ} (hw : 2≤w) (a : ℕ) (g : FiniteAdjacentCircuit w),
    let L := 2*w*(g.length+1)
    let W := c*(L.log2+1)
    let R := (binaryHNNCompile hw a g).1
    (∀ e i j, (R.bond e i j).fits W) ∧
      RatFitsBits W R.lower.value ∧ RatFitsBits W R.upper.value ∧ RatFitsBits (2*W+1) R.gap.value := by
  obtain ⟨c,h⟩ := hnnCompileDyadicEncoding_bits
  refine ⟨c,?_⟩
  intro w hw a g L W R
  obtain ⟨ha,hb,hδ,hH,hCan,_⟩ := binaryHNNCompile_spec hw a g
  obtain ⟨hFits,haF,hbF⟩ := h hw a g
  refine ⟨fun e i j => ?_,ha.2.symm ▸ haF,hb.2.symm ▸ hbF,?_⟩
  · have he := congrArg (fun M : Matrix (Fin 64) (Fin 64) GaussianRat => M i j) (hH e)
    change (R.bond e i j).value=_ at he
    exact BinaryGaussianRat.fits_of_value (hCan e i j) (he.symm ▸ hFits e i j)
  · rw [show R.gap.value=_ from hδ.2.1,two_mul]
    exact ratFitsBits_sub (show RatFitsBits W _ from hbF) (show RatFitsBits W _ from haF)

end QMA1D
