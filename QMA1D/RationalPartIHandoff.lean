import QMA1D.RationalPartICompiler

/-! Record the rational scalar and rescale Part I into the input format of Part II. -/

namespace QMA1D

open Matrix
open scoped Kronecker

def partIRationalNormalize {n : ℕ} (H : RationalXYZChain n) (B : ℚ) : RationalXYZChain n :=
  H.scalarless.scale (1/B)

def partIRationalThresholds {n : ℕ} (H : RationalXYZChain n) (B a b : ℚ) : ℚ × ℚ :=
  ((a+(b-a)/4-H.scalar)/B,(b-(b-a)/4-H.scalar)/B)

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem rationalScalarless_matrix {n : ℕ} (H : RationalXYZChain n) :
    H.scalarless.interpret.toMatrix=H.interpret.toMatrix-((H.scalar : ℝ) : ℂ) • 1 := by
  let e := spinBasis 2 n
  let C := Matrix.reindexLinearEquiv ℂ ℂ e e
  let J : Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ :=
    ∑ i : Fin (n-1), ∑ j : PauliAxis, (((H.exchange i j : ℚ) : ℝ) : ℂ) • embedBond i (pauliMat j ⊗ₖ pauliMat j)
  let F : Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ :=
    ∑ i : Fin n, ∑ j : PauliAxis, (((H.field i j : ℚ) : ℝ) : ℂ) • embedSite i (pauliMat j)
  have hc : C 1=1 := by simp [C,Matrix.coe_reindexLinearEquiv,Matrix.reindex_apply,Matrix.submatrix_one_equiv]
  change C ((((0 : ℚ) : ℝ) : ℂ) • 1+J+F)=
    C (((H.scalar : ℝ) : ℂ) • 1+J+F)-((H.scalar : ℝ) : ℂ) • 1
  simp only [Rat.cast_zero,Complex.ofReal_zero,zero_smul,zero_add,map_add,map_smul,hc]
  abel

theorem partIRationalNormalize_energy {n : ℕ} (H : RationalXYZChain n) (B : ℚ) (hB : 0<B) :
    Emin (partIRationalNormalize H B).interpret.toMatrix =
      (Emin H.interpret.toMatrix-(H.scalar : ℝ))/(B : ℝ) := by
  rw [partIRationalNormalize,RationalXYZChain.interpret_scale,xyzChainScale_toMatrix,rationalScalarless_matrix]
  simp only [Rat.cast_div,Rat.cast_one]
  rw [sub_eq_add_neg,← neg_smul,← Complex.ofReal_neg,smul_add,smul_smul,← Complex.ofReal_mul,
    emin_affine _ (div_nonneg zero_le_one (Rat.cast_nonneg.mpr hB.le))]
  ring

theorem partIRationalThresholds_gap {n : ℕ} (H : RationalXYZChain n) (B a b : ℚ) :
    (partIRationalThresholds H B a b).2-(partIRationalThresholds H B a b).1=(b-a)/(2*B) := by
  unfold partIRationalThresholds
  by_cases h : B=0
  · subst B
    norm_num
  · field_simp [h]
    ring

private theorem partINormalizedCoefficient_bound {B x : ℚ} (hB : 1≤B) (hx : |(x : ℝ)|≤(B : ℝ)) :
    |((1/B*x : ℚ) : ℝ)|≤1 := by
  have hBR : 0<(B : ℝ) := Rat.cast_pos.mpr (zero_lt_one.trans_le hB)
  simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_one,abs_mul,abs_of_nonneg (one_div_nonneg.mpr hBR.le)]
  exact (mul_le_mul_of_nonneg_left hx (one_div_nonneg.mpr hBR.le)).trans_eq (one_div_mul_cancel hBR.ne')

/-- The computed Part I handoff has normalized coefficients and rational thresholds at exactly half
the original gap divided by its uniform power-of-two normalizer. -/
theorem partIRationalHandoff_spec :
    ∃ p : PartIRationalParameters, p.positiveScales ∧ ∀ (inp : HNNInput) {a b : ℚ}, (a : ℝ)=inp.a → (b : ℝ)=inp.b →
      ∀ H : Fin (inp.n-1) → Matrix (Fin 64) (Fin 64) GaussianRat,
        (∀ e, (H e).map gaussianRatComplex=inp.bond e) →
        let out := partIRationalCompute p inp.hn (b-a) H
        let Q := partIRationalNormalize out.1 out.2
        let T := partIRationalThresholds out.1 out.2 a b
        1≤out.2 ∧ Q.scalar=0 ∧
        (∀ e j, |(Q.exchange e j : ℝ)|≤1) ∧ (∀ i j, |(Q.field i j : ℝ)|≤1) ∧
        (Emin inp.totalHamiltonian ≤ inp.a → Emin Q.interpret.toMatrix≤(T.1 : ℝ)) ∧
        (inp.b ≤ Emin inp.totalHamiltonian → (T.2 : ℝ)≤Emin Q.interpret.toMatrix) ∧
        T.2-T.1=(b-a)/(2*out.2) := by
  obtain ⟨p,hPositive,h⟩ := partIRationalCompute_spec
  refine ⟨p,hPositive,?_⟩
  intro inp a b ha hb H hH out Q T
  have hd : ((b-a : ℚ) : ℝ)=inp.δ := by simp only [Rat.cast_sub,hb,ha,HNNInput.δ]
  obtain ⟨hB,hE,_,hJ,hF⟩ := h inp hd H hH
  have hB' : 0<out.2 := zero_lt_one.trans_le hB
  have hEnergy := partIRationalNormalize_energy out.1 out.2 hB'
  have hBR : 0<(out.2 : ℝ) := Rat.cast_pos.mpr hB'
  have hQ : Q.scalar=0 := by simp only [Q,partIRationalNormalize,RationalXYZChain.scale,RationalXYZChain.scalarless,mul_zero]
  change |Emin out.1.interpret.toMatrix-Emin inp.totalHamiltonian| < inp.δ/4 at hE
  have hT := abs_lt.mp hE
  unfold HNNInput.δ at hT
  refine ⟨hB,hQ,fun e j => partINormalizedCoefficient_bound hB (hJ e j),
    fun i j => partINormalizedCoefficient_bound hB (hF i j),?_,?_,partIRationalThresholds_gap out.1 out.2 a b⟩
  · intro hY
    change Emin (partIRationalNormalize out.1 out.2).interpret.toMatrix≤_
    rw [hEnergy]
    simp only [T,partIRationalThresholds,Rat.cast_div,Rat.cast_sub,Rat.cast_add,Rat.cast_ofNat,ha,hb]
    exact div_le_div_of_nonneg_right (by linarith only [hY,hT.2]) hBR.le
  · intro hN
    change _≤Emin (partIRationalNormalize out.1 out.2).interpret.toMatrix
    rw [hEnergy]
    simp only [T,partIRationalThresholds,Rat.cast_div,Rat.cast_sub,Rat.cast_ofNat,ha,hb]
    exact div_le_div_of_nonneg_right (by linarith only [hN,hT.1]) hBR.le

end
end QMA1D
