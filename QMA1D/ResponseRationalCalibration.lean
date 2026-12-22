import QMA1D.ResponseCalibrationContraction
import QMA1D.ResponseRationalForms

/-! Rounded executable calibration with a prescribed error in the canonical chart. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def responseRationalChartPoint (x : Fin 9 → ℚ) (j : Fin 12) : ℚ :=
  (responseCenterNumerator j : ℚ)/2^24 + ∑ k : Fin 9, if responseFree k=j then x k else 0

def responseRationalChartInverse (i a : Fin 9) : ℚ := (responseInverseNumerator i a : ℚ)/2^64

def responseRationalCalibrationMap (p : ℕ) (t : Fin 9 → ℚ) : (Fin 9 → ℚ) → Fin 9 → ℚ :=
  let G := responseSparseRationalGram responseInverseScale p
  fun x =>
    let z := eagerFiniteVector (responseRationalChartPoint x)
    let d := eagerFiniteVector fun a : Fin 9 =>
      t a - ∑ j : Fin 12, ∑ k : Fin 12, responseRationalForms G a j k*(z j*z k)
    fun i => x i + ∑ a, responseRationalChartInverse i a*d a

def responseRationalCalibrationIterate (T : (Fin 9 → ℚ) → Fin 9 → ℚ) (r : ℚ) (p : ℕ) : ℕ → Fin 9 → ℚ
  | 0 => 0
  | k+1 =>
    let y := T (responseRationalCalibrationIterate T r p k)
    eagerFiniteVector fun i => clampCoordinate r (roundDyadicRat p (y i))

theorem responseRationalCalibrationIterate_eq (T : (Fin 9 → ℚ) → Fin 9 → ℚ) (r : ℚ) (p k : ℕ) :
    responseRationalCalibrationIterate T r p k = rationalResponseIterate T r p k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [responseRationalCalibrationIterate,eagerFiniteVector_eq,ih,rationalResponseIterate]

def responseRationalCalibration (p : ℕ) (t : Fin 9 → ℚ) : Fin 12 → ℚ :=
  responseRationalChartPoint
    (responseRationalCalibrationIterate (responseRationalCalibrationMap (p+64) t) (1/2^20) (p+3) (p+1))

noncomputable section

private theorem responseRationalChartPoint_exact (x : Fin 9 → ℚ) :
    (fun j => (responseRationalChartPoint x j : ℝ)) =
      responseChartCenter + responseInsert responseFree (fun k => (x k : ℝ)) := by
  funext j
  simp only [responseRationalChartPoint,responseChartCenter,responseInsert,Pi.add_apply,Rat.cast_add,
    Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_intCast,Rat.cast_sum,apply_ite,Rat.cast_zero]

private theorem responseRationalChartInverse_exact (i a : Fin 9) :
    (responseRationalChartInverse i a : ℝ) = responseChartInverse i a := by
  simp [responseRationalChartInverse,responseChartInverse]

private theorem responseChartPoint_box (x : Fin 9 → ℝ) (hx : ‖x‖ ≤ responseChartRadius) :
    responseChartBox (responseChartCenter + responseInsert responseFree x) := by
  refine ⟨?_,?_⟩
  · rw [add_sub_cancel_left]
    exact (responseInsert_norm_le _ _).trans hx
  · intro j hj
    simp only [Pi.add_apply,responseInsert_apply_off_image _ _ hj,add_zero]

private theorem responseChartPoint_image (z : Fin 12 → ℝ) (hz : responseChartBox z) :
    ∃ x : Fin 9 → ℝ, ‖x‖ ≤ responseChartRadius ∧ responseChartCenter + responseInsert responseFree x=z := by
  let x (k : Fin 9) := (z-responseChartCenter) (responseFree k)
  refine ⟨x,(pi_norm_le_iff_of_nonneg (by norm_num [responseChartRadius])).mpr
    (fun k => (norm_le_pi_norm (z-responseChartCenter) (responseFree k)).trans hz.1),?_⟩
  funext j
  by_cases hj : j ∈ Set.range responseFree
  · obtain ⟨k,rfl⟩ := hj
    simp only [Pi.add_apply,responseInsert_apply_image,x,Pi.sub_apply]
    ring
  · rw [Pi.add_apply,responseInsert_apply_off_image _ _ hj,add_zero,hz.2 j hj]

private theorem responseRationalCalibrationMap_error (p : ℕ) (t x : Fin 9 → ℚ)
    (hx : ‖fun i => (x i : ℝ)‖ ≤ responseChartRadius) :
    ‖(fun i => (responseRationalCalibrationMap (p+64) t x i : ℝ)) -
      canonicalResponseMap (fun i => (t i : ℝ)) (fun i => (x i : ℝ))‖ ≤ (1/2 : ℝ)^(p+3) := by
  let z := responseChartCenter + responseInsert responseFree (fun i => (x i : ℝ))
  let C := responseGramForms responseCanonicalGram
  let A (a : Fin 9) (j k : Fin 12) : ℝ := responseComputedForms (p+64) a j k
  let e : ℝ := 1/(2 : ℝ)^(p+64)
  have hZ := (responseChartBox_amplitude z (responseChartPoint_box _ hx)).2.1
  have hNorm (i : Fin 12) : |z i| ≤ 1 := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans hZ.le
  have hD (a : Fin 9) : |responseQuadratic C z a-responseQuadratic A z a| ≤ 144*e := by
    simp only [responseQuadratic,← Finset.sum_sub_distrib,← sub_mul]
    refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ =>
      Finset.abs_sum_le_sum_abs _ _)).trans ?_
    calc
      _ ≤ ∑ j : Fin 12, ∑ k : Fin 12, e := by
        apply Finset.sum_le_sum
        intro j _
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul,abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (responseComputedForms_error (p+64) a j k)
        exact (mul_le_mul (hNorm j) (hNorm k) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
      _ = _ := by norm_num [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  have hExact : (fun i => (responseRationalCalibrationMap (p+64) t x i : ℝ)) -
      canonicalResponseMap (fun i => (t i : ℝ)) (fun i => (x i : ℝ)) =
      responseChartInverse *ᵥ (responseQuadratic C z-responseQuadratic A z) := by
    let tR (i : Fin 9) : ℝ := t i
    let xR (i : Fin 9) : ℝ := x i
    have hCast : (fun i => (responseRationalCalibrationMap (p+64) t x i : ℝ)) =
        xR + responseChartInverse *ᵥ (tR-responseQuadratic A z) := by
      funext i
      have hPoint (j : Fin 12) : (responseRationalChartPoint x j : ℝ) = z j :=
        congrFun (responseRationalChartPoint_exact x) j
      simp only [responseRationalCalibrationMap,eagerFiniteVector_eq,Pi.sub_apply,Pi.add_apply,Rat.cast_add,Rat.cast_sum,
        Rat.cast_mul,Rat.cast_sub,responseRationalChartInverse_exact,hPoint,Matrix.mulVec,dotProduct,
        responseQuadratic,A,xR,tR,responseComputedForms]
    rw [hCast,canonicalResponseMap]
    change (xR+responseChartInverse*ᵥ(tR-responseQuadratic A z)) -
      (xR+responseChartInverse*ᵥ(tR-responseQuadratic C z)) = _
    rw [add_sub_add_left_eq_sub,← Matrix.mulVec_sub]
    have hInner : (tR-responseQuadratic A z)-(tR-responseQuadratic C z) =
        responseQuadratic C z-responseQuadratic A z := by abel
    exact congrArg (fun v => responseChartInverse *ᵥ v) hInner
  rw [hExact]
  have hE : 0 ≤ e := by dsimp [e]; positivity
  have hQ : ‖responseQuadratic C z-responseQuadratic A z‖ ≤ 144*e :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun a => by
      simpa only [Real.norm_eq_abs,Pi.sub_apply] using hD a
  calc
    _ ≤ (2 : ℝ)^52 * ‖responseQuadratic C z-responseQuadratic A z‖ :=
      response_mulVec_norm_le _ _ (by positivity) responseChartInverse_row_bound
    _ ≤ (2 : ℝ)^52 * (144*e) := mul_le_mul_of_nonneg_left hQ (by positivity)
    _ ≤ _ := by
      dsimp [e]
      rw [pow_add,pow_add,_root_.one_div_pow]
      norm_num [one_div,_root_.mul_inv_rev]
      nlinarith [show 0 ≤ ((2 : ℝ)^p)⁻¹ by positivity]

theorem responseRationalCalibration_error (p : ℕ) (t : Fin 9 → ℚ)
    (ht : ‖fun i => (t i : ℝ)‖ ≤ responseChartTargetScale) :
    ∃ z, responseChartBox z ∧
      responseQuadratic (responseGramForms responseCanonicalGram) z = (fun i => (t i : ℝ)) ∧
      ‖(fun j => (responseRationalCalibration p t j : ℝ)) - z‖ ≤ 1/(2 : ℝ)^p := by
  let v (i : Fin 9) : ℝ := t i
  obtain ⟨z,⟨hz,hTarget⟩,_⟩ := (certifiedCanonicalResponseChart v ht).1
  obtain ⟨x,hx,hz'⟩ := responseChartPoint_image z hz
  have hFix : canonicalResponseMap v x = x := by
    rw [canonicalResponseMap,hz',hTarget,sub_self,Matrix.mulVec_zero,add_zero]
  let r : ℚ := 1/2^20
  have hr : (r : ℝ) = responseChartRadius := by norm_num [r,responseChartRadius]
  have H := rationalResponseIterate_error (canonicalResponseMap v) (responseRationalCalibrationMap (p+64) t) r
    (by norm_num [r]) (by norm_num [r]) x (by rwa [hr]) hFix
    (fun y hy => canonicalResponseMap_contraction v y x (by rwa [hr] at hy) hx) p
    (fun y hy => responseRationalCalibrationMap_error p t y (by rwa [hr] at hy))
  refine ⟨z,hz,hTarget,?_⟩
  let y (i : Fin 9) : ℝ := rationalResponseIterate (responseRationalCalibrationMap (p+64) t) r (p+3) (p+1) i
  have hY : ‖y-x‖ ≤ 1/(2 : ℝ)^p := by rwa [← _root_.one_div_pow]
  rw [responseRationalCalibration,responseRationalCalibrationIterate_eq,responseRationalChartPoint_exact,← hz']
  change ‖(responseChartCenter+responseInsert responseFree y) -
    (responseChartCenter+responseInsert responseFree x)‖ ≤ _
  rw [add_sub_add_left_eq_sub]
  have hL : responseInsert responseFree y-responseInsert responseFree x = responseInsert responseFree (y-x) := by
    funext i
    by_cases hi : i ∈ Set.range responseFree
    · obtain ⟨j,rfl⟩ := hi
      simp only [Pi.sub_apply,responseInsert_apply_image]
    · simp only [Pi.sub_apply,responseInsert_apply_off_image _ _ hi,sub_zero]
  rw [hL]
  exact (responseInsert_norm_le _ _).trans hY

end
end QMA1D
