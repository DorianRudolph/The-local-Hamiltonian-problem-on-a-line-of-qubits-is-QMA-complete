import QMA1D.ResponseChartAlgebra
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! The free-coordinate Jacobian is the Fréchet derivative of the response map. -/

namespace QMA1D

open Matrix Asymptotics
open scoped Topology

noncomputable section

private theorem responseInsert_add {ι κ : Type*} [Fintype κ] (f : κ ↪ ι) (x y : κ → ℝ) :
    responseInsert f (x + y) = responseInsert f x + responseInsert f y := by
  classical
  ext i
  simp only [responseInsert, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- The continuous linear map represented by the free-coordinate Jacobian. -/
def responseJacobianLinear {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (f : κ ↪ ι)
    (C : κ → Matrix ι ι ℝ) (x : ι → ℝ) : (κ → ℝ) →L[ℝ] (κ → ℝ) :=
  (responseJacobian f C x).toLin'.toContinuousLinearMap

theorem responseChart_hasFDerivAt {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (f : κ ↪ ι)
    (C : κ → Matrix ι ι ℝ) (hC : ∀ i j k, C i j k = C i k j) (c : ι → ℝ) (x : κ → ℝ) :
    HasFDerivAt (fun z => responseQuadratic C (c + responseInsert f z))
      (responseJacobianLinear f C (c + responseInsert f x)) x := by
  have hResidual (h : κ → ℝ) :
      responseQuadratic C (c + responseInsert f (x + h)) -
        responseQuadratic C (c + responseInsert f x) -
          responseJacobianLinear f C (c + responseInsert f x) h = responseQuadratic (responseRestrict f C) h := by
    change responseQuadratic C (c + responseInsert f (x + h)) -
      responseQuadratic C (c + responseInsert f x) -
        responseJacobian f C (c + responseInsert f x) *ᵥ h = _
    rw [responseInsert_add, ← add_assoc, responseQuadratic_add_insert f C hC]
    abel
  let b := ∑ i : κ, ∑ j : κ, ∑ k : κ, |C i (f j) (f k)|
  have hRow (i : κ) : (∑ j : κ, ∑ k : κ, |responseRestrict f C i j k|) ≤ b :=
    Finset.single_le_sum (fun p _ => Finset.sum_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => abs_nonneg (C p (f j) (f k))) (Finset.mem_univ i)
  have hb : 0 ≤ b := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => abs_nonneg _
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [hResidual]
  apply IsBigO.trans_isLittleO _ (isLittleO_norm_pow_id (n := 2) (by decide))
  apply IsBigO.of_bound b
  apply Filter.Eventually.of_forall
  intro h
  have hBound := response_quadratic_diff_norm_le (responseRestrict f C) h 0 hb hRow
  rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg h) _)]
  simpa only [responseQuadratic_zero, sub_zero, norm_zero, add_zero, pow_two, mul_assoc] using hBound

end
end QMA1D
