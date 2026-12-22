import QMA1D.ResponseRationalByproducts
import QMA1D.ResponseByproductBounds
import QMA1D.ResponseFieldBounds

/-! Precision of the rational second-order byproducts in the calibrated chart. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def responseComputedSecondOrder (p : ℕ) (t : Fin 9 → ℚ) : Matrix (Fin 4) (Fin 4) GaussianRat :=
  responseRationalSecondOrder (responseSparseRationalGram responseInverseScale p)
    (responseRationalComplexCoordinates (responseRationalCalibration p t))

private def responseByproductPauliInteger (a : Fin 4) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  (![1, !![0, 1; 1, 0], !![0, ⟨0, -1⟩; ⟨0, 1⟩, 0], !![1, 0; 0, -1]] :
    Fin 4 → Matrix (Fin 2) (Fin 2) GaussianInt) a

def responseByproductPauliProductInteger (a : ResponsePauliPair) (u v : Fin 4) : GaussianInt :=
  let e : Fin 2 × Fin 2 ≃ Fin 4 := finProdFinEquiv
  responseByproductPauliInteger a.1 (e.symm u).1 (e.symm v).1 *
    responseByproductPauliInteger a.2 (e.symm u).2 (e.symm v).2

def responseRationalPauliCoordinate (A : Matrix (Fin 4) (Fin 4) GaussianRat)
    (a : ResponsePauliPair) : ℚ :=
  (∑ p : ResponsePauliPair, gaussianIntRat (responseByproductPauliProductInteger a p.1 p.2) * A p.2 p.1).re / 4

noncomputable section

private theorem responseByproductPauliProductInteger_exact (a : ResponsePauliPair) (u v : Fin 4) :
    (responseByproductPauliProductInteger a u v : ℂ)=responsePauliProduct a u v := by
  have hh (r : Fin 4) (i j : Fin 2) :
      (responseByproductPauliInteger r i j : ℂ)=responseSinglePauli r i j := by
    rw [responseSinglePauli_values]
    fin_cases r <;> fin_cases i <;> fin_cases j <;>
      norm_num [responseByproductPauliInteger,Matrix.one_apply,pauliX,pauliY,pauliZ,GaussianInt.toComplex]
  obtain ⟨a,b⟩ := a
  rw [responsePauliProduct_matrix]
  simp [responseByproductPauliProductInteger,hh]

theorem responseRationalPauliCoordinate_exact (A : Matrix (Fin 4) (Fin 4) GaussianRat)
    (a : ResponsePauliPair) :
    (responseRationalPauliCoordinate A a : ℝ)=
      (responsePauliProductCoordinate (A.map gaussianRatComplex) a).re := by
  rw [responseRationalPauliCoordinate,Rat.cast_div,← gaussianRatComplex_re,map_sum,
    responsePauliProductCoordinate]
  simp only [map_mul,gaussianRatComplex_of_gaussianInt,Matrix.map_apply,
    responseByproductPauliProductInteger_exact,Rat.cast_ofNat]
  rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num]
  simp

private theorem triple_error (a b c A B C : ℂ) {M ε : ℝ} (hM : 0≤M)
    (ha : ‖a‖≤M) (hb : ‖b‖≤M) (hB : ‖B‖≤M) (hC : ‖C‖≤M)
    (h₁ : ‖a-A‖≤ε) (h₂ : ‖b-B‖≤ε) (h₃ : ‖c-C‖≤ε) :
    ‖a*b*c-A*B*C‖≤3*M^2*ε := by
  have h : a*b*c-A*B*C=a*b*(c-C)+a*(b-B)*C+(a-A)*B*C := by ring
  rw [h]
  refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (le_refl _))).trans ?_
  simp only [norm_mul]
  have h₁' : ‖a‖*‖b‖*‖c-C‖≤M*M*ε :=
    mul_le_mul (mul_le_mul ha hb (norm_nonneg _) hM) h₃ (norm_nonneg _) (mul_nonneg hM hM)
  have h₂' : ‖a‖*‖b-B‖*‖C‖≤M*ε*M :=
    mul_le_mul (mul_le_mul ha h₂ (norm_nonneg _) hM) hC (norm_nonneg _)
      (mul_nonneg hM ((norm_nonneg _).trans h₂))
  have h₃' : ‖a-A‖*‖B‖*‖C‖≤ε*M*M :=
    mul_le_mul (mul_le_mul h₁ hB (norm_nonneg _) ((norm_nonneg _).trans h₁)) hC (norm_nonneg _)
      (mul_nonneg ((norm_nonneg _).trans h₁) hM)
  exact (add_le_add (add_le_add h₁' h₂') h₃').trans_eq (by ring)

theorem responseSecondOrder_entry_error (G : Matrix (Fin 24) (Fin 24) GaussianRat)
    (y : Fin 6 → GaussianRat) (x : Fin 6 → ℂ) {M ε : ℝ} (hM : 0≤M)
    (hy : ∀ j, ‖gaussianRatComplex (y j)‖≤M) (hx : ∀ j, ‖x j‖≤M)
    (hG : ∀ i j, ‖gaussianRatComplex (G i j)‖≤M)
    (hC : ∀ i j, ‖responseCanonicalGram i j‖≤M)
    (hDiff : ∀ j, ‖gaussianRatComplex (y j)-x j‖≤ε)
    (hGram : ∀ i j, ‖gaussianRatComplex (G i j)-responseCanonicalGram i j‖≤ε)
    (u v : Fin 4) :
    ‖gaussianRatComplex (responseRationalSecondOrder G y u v)-responseCanonicalSecondOrder x u v‖≤
      108*M^2*ε := by
  rw [responseRationalSecondOrder_exact,responseCanonicalSecondOrder_entry,neg_sub_neg,norm_sub_rev,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have h (j : Fin 6) : ‖(∑ k : Fin 6, star (gaussianRatComplex (y j))*
      gaussianRatComplex (G (responseGramIndex j u) (responseGramIndex k v))*gaussianRatComplex (y k)) -
      (∑ k : Fin 6, star (x j)*responseCanonicalGram (responseGramIndex j u) (responseGramIndex k v)*x k)‖≤
      6*(3*M^2*ε) := by
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => 3*M^2*ε) fun k _ => ?_).trans_eq ?_)
    · apply triple_error _ _ _ _ _ _ hM
      · simpa only [norm_star] using hy j
      · exact hG _ _
      · exact hC _ _
      · exact hx k
      · rw [← star_sub,norm_star]; exact hDiff j
      · exact hGram _ _
      · exact hDiff k
    · simp
  have hSum := Finset.sum_le_sum (s := Finset.univ) (fun j (_ : j∈Finset.univ) => h j)
  exact hSum.trans_eq (by simp; ring)

theorem responseComputedSecondOrder_joint_error (p : ℕ) (t : Fin 9 → ℚ)
    (ht : ‖fun i => (t i : ℝ)‖≤responseChartTargetScale) :
    ∃ x : Fin 6 → ℂ, responseChartBox (responseRealCoordinates x) ∧
      responseQuadratic (responseGramForms responseCanonicalGram) (responseRealCoordinates x)=
        (fun i => (t i : ℝ)) ∧
      (∀ j, ‖gaussianRatComplex (responseRationalComplexCoordinates (responseRationalCalibration p t) j)-x j‖≤
        2/(2 : ℝ)^p) ∧
      ∀ u v, ‖gaussianRatComplex (responseComputedSecondOrder p t u v)-responseCanonicalSecondOrder x u v‖≤
        (216*(4+‖responseCanonicalGram‖)^2)/(2 : ℝ)^p := by
  obtain ⟨z,hBox,hQuadratic,hApprox⟩ := responseRationalCalibration_error p t ht
  let G := responseSparseRationalGram responseInverseScale p
  let x := responseComplexCoordinates z
  let y := responseRationalComplexCoordinates (responseRationalCalibration p t)
  let ε := 1/(2 : ℝ)^p
  let M := 4+‖responseCanonicalGram‖
  have hε : 0≤ε := by dsimp only [ε]; positivity
  have hε₁ : ε≤1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hM : 4≤M := le_add_of_nonneg_right (norm_nonneg _)
  have hZ : responseRealCoordinates x=z := responseRealCoordinates_complex z
  have hX (i : Fin 6) : ‖x i‖≤2 := by
    have hz := (responseChartBox_amplitude z hBox).2.1.le
    have hRe := (norm_le_pi_norm z (Fin.castAdd 6 i)).trans hz
    have hIm := (norm_le_pi_norm z (Fin.natAdd 6 i)).trans hz
    have hh := Complex.norm_le_abs_re_add_abs_im (x i)
    change ‖x i‖≤|z (Fin.castAdd 6 i)|+|z (Fin.natAdd 6 i)| at hh
    exact hh.trans ((add_le_add hRe hIm).trans_eq (by norm_num))
  have hY (i : Fin 6) : ‖gaussianRatComplex (y i)-x i‖≤2*ε := by
    have hRe := (norm_le_pi_norm _ (Fin.castAdd 6 i)).trans hApprox
    have hIm := (norm_le_pi_norm _ (Fin.natAdd 6 i)).trans hApprox
    have hh := Complex.norm_le_abs_re_add_abs_im (gaussianRatComplex (y i)-x i)
    rw [Complex.sub_re,Complex.sub_im,gaussianRatComplex_re,gaussianRatComplex_im] at hh
    change ‖gaussianRatComplex (y i)-x i‖≤
      |(responseRationalCalibration p t (Fin.castAdd 6 i) : ℝ)-z (Fin.castAdd 6 i)|+
      |(responseRationalCalibration p t (Fin.natAdd 6 i) : ℝ)-z (Fin.natAdd 6 i)| at hh
    exact hh.trans ((add_le_add hRe hIm).trans_eq (by ring))
  refine ⟨x,by rwa [hZ],by rwa [hZ],fun j => (hY j).trans_eq (by dsimp only [ε]; ring),fun u v => ?_⟩
  have hY' (i : Fin 6) : ‖gaussianRatComplex (y i)‖≤M := by
    have hh := norm_add_le (gaussianRatComplex (y i)-x i) (x i)
    rw [sub_add_cancel] at hh
    exact hh.trans ((add_le_add (hY i) (hX i)).trans ((by linarith only [hε₁] : 2*ε+2≤4).trans hM))
  have hGram : ‖G.map gaussianRatComplex-responseCanonicalGram‖≤ε := by
    rw [norm_sub_rev]
    unfold G
    rw [responseSparseRationalGram_eq _ _ (by decide)]
    exact responseRationalGram_error _ _ (by decide) (responseDyadicStencil_norm_le_scale _)
  have hGram' (i j : Fin 24) : ‖gaussianRatComplex (G i j)-responseCanonicalGram i j‖≤ε :=
    ((matrix_entry_norm_le_operatorNorm (G.map gaussianRatComplex-responseCanonicalGram) i j).trans_eq
      (operatorNorm_eq_l2 _)).trans hGram
  have hC (i j : Fin 24) : ‖responseCanonicalGram i j‖≤‖responseCanonicalGram‖ :=
    (matrix_entry_norm_le_operatorNorm _ i j).trans_eq (operatorNorm_eq_l2 _)
  have hG (i j : Fin 24) : ‖gaussianRatComplex (G i j)‖≤M := by
    have hh := norm_add_le (gaussianRatComplex (G i j)-responseCanonicalGram i j) (responseCanonicalGram i j)
    rw [sub_add_cancel] at hh
    exact hh.trans (add_le_add (hGram' i j |>.trans (hε₁.trans (by norm_num))) (hC i j))
  have hC' (i j : Fin 24) : ‖responseCanonicalGram i j‖≤M :=
    (hC i j).trans (le_add_of_nonneg_left (by norm_num))
  have h := responseSecondOrder_entry_error G y x (ε := 2*ε) (by linarith only [hM]) hY'
    (fun i => (hX i).trans ((by norm_num : (2 : ℝ)≤4).trans hM)) hG hC' hY
    (fun i j => (hGram' i j).trans (by linarith only [hε])) u v
  exact h.trans_eq (by dsimp only [ε,M]; ring)

theorem responseComputedSecondOrder_error (p : ℕ) (t : Fin 9 → ℚ)
    (ht : ‖fun i => (t i : ℝ)‖≤responseChartTargetScale) :
    ∃ x : Fin 6 → ℂ, responseChartBox (responseRealCoordinates x) ∧
      responseQuadratic (responseGramForms responseCanonicalGram) (responseRealCoordinates x)=
        (fun i => (t i : ℝ)) ∧
      ∀ u v, ‖gaussianRatComplex (responseComputedSecondOrder p t u v)-responseCanonicalSecondOrder x u v‖≤
        (216*(4+‖responseCanonicalGram‖)^2)/(2 : ℝ)^p := by
  obtain ⟨x,hBox,hQuadratic,_,hError⟩ := responseComputedSecondOrder_joint_error p t ht
  exact ⟨x,hBox,hQuadratic,hError⟩

end
end QMA1D
