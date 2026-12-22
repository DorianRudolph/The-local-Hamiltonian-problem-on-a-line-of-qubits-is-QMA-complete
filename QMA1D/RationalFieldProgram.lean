import QMA1D.RationalCoreSiteFields
import QMA1D.ReferenceRationalOutputFields

/-! Assemble all rational drive, counterfield, and shift coefficients at a common precision. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure ReferenceRationalProgram (m : ℕ) where
  drive : ReferenceRationalFields m
  controls : ReferenceRationalFields m
  shift : ℚ

def referenceRationalChartTarget (J : Fin 9 → ℚ) : Fin 9 → ℚ := fun a => -responseTargetRat*J a

def referenceRationalProgram {m : ℕ} (p : ℕ) (J : Fin m → Fin 9 → ℚ)
    (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) GaussianRat) : ReferenceRationalProgram m :=
  let W := eagerFiniteMatrix (responseRationalCoreBasis p)
  let T (e : Fin m) := referenceRationalChartTarget (J e)
  let x (e : Fin m) := responseRationalComplexCoordinates (responseRationalCalibration p (T e))
  let f (i : Fin (m+1)) := referenceRationalSiteFields p (K i)
  let fL (e : Fin m) := referenceRationalByproductFields p (T e) false
  let fR (e : Fin m) := referenceRationalByproductFields p (T e) true
  ⟨referenceMediatorDriveRat x,referenceCoreControlsRat f fL fR,
    (∑ i, (referenceRationalFieldTrace W (f i)-responseTargetRat*(K i).trace.re/2))+
    ∑ e, (referenceRationalFieldTrace W (fL e)+referenceRationalFieldTrace W (fR e)+
      responseRationalPauliCoordinate (responseComputedSecondOrder p (T e)) (0,0))⟩

noncomputable section

private theorem abs_finite_sum_sub_bound {ι : Type*} [Fintype ι] (f g : ι → ℝ) {ε : ℝ}
    (h : ∀ i, |f i-g i|≤ε) : |(∑ i, f i)-∑ i, g i|≤Fintype.card ι*ε := by
  rw [← Finset.sum_sub_distrib]
  exact ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum (g := fun _ => ε) (fun i _ => h i))).trans_eq
    (by simp [nsmul_eq_mul])

private theorem abs_add_sub_add_bound (a b x y : ℝ) {u v : ℝ} (ha : |a-x|≤u) (hb : |b-y|≤v) :
    |a+b-(x+y)|≤u+v := by
  rw [show a+b-(x+y)=(a-x)+(b-y) by ring]
  exact (abs_add_le ..).trans (add_le_add ha hb)

private theorem fieldCoefficientAt_difference {m : ℕ} (q j : Fin (referenceChainLength m)) (a b : PauliAxis)
    (x y : ℝ) {ε : ℝ} (he : 0≤ε) (h : |x-y|≤ε) :
    |fieldCoefficientAt q a x j b-fieldCoefficientAt q a y j b|≤ε := by
  unfold fieldCoefficientAt
  split_ifs
  · exact h
  · simpa only [sub_self,abs_zero] using he

private theorem referenceMediatorDrive_coeff_error {m : ℕ} (x y : Fin m → Fin 6 → ℂ)
    {ε : ℝ} (hε : 0≤ε) (h : ∀ e j, ‖x e j-y e j‖≤ε) (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    |referenceMediatorDriveCoefficients x q a-referenceMediatorDriveCoefficients y q a|≤12*(m : ℝ)*ε := by
  unfold referenceMediatorDriveCoefficients
  simp only [Finset.sum_apply,Pi.add_apply]
  refine (abs_finite_sum_sub_bound _ _ (ε := 6*(2*ε)) (fun e => ?_)).trans_eq (by simp [Fintype.card_fin]; ring)
  refine (abs_finite_sum_sub_bound _ _ (ε := 2*ε) (fun j => ?_)).trans_eq (by norm_num)
  have hre : |(x e j).re-(y e j).re|≤ε := by rw [← Complex.sub_re]; exact (Complex.abs_re_le_norm _).trans (h e j)
  have him : |(x e j).im-(y e j).im|≤ε := by rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans (h e j)
  have hs : |(responseImagSign j).re|=1 := by fin_cases j <;> norm_num [responseImagSign]
  have hI : |(x e j).im*(responseImagSign j).re-(y e j).im*(responseImagSign j).re|≤ε := by
    rw [← sub_mul,abs_mul,hs,mul_one]
    exact him
  exact (abs_add_sub_add_bound _ _ _ _ (fieldCoefficientAt_difference _ _ _ _ _ _ hε hre)
    (fieldCoefficientAt_difference _ _ _ _ _ _ hε hI)).trans_eq (by ring)

private theorem referenceCoreControls_coeff_error {m : ℕ} (f g : Fin (m+1) → PauliAxis → ℝ)
    (fL fR gL gR : Fin m → PauliAxis → ℝ) {ε : ℝ} (he : 0≤ε) (h : ∀ i a, |f i a-g i a|≤ε)
    (hL : ∀ e a, |fL e a-gL e a|≤ε) (hR : ∀ e a, |fR e a-gR e a|≤ε)
    (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    |referenceCoreControls f fL fR q a-referenceCoreControls g gL gR q a|≤9*(m+1 : ℝ)*ε := by
  let T (i : Fin (m+1)) (v : PauliAxis → ℝ) := referenceCoreControlCoefficients i v q a
  have hC (i : Fin (m+1)) (v w : PauliAxis → ℝ) (hv : ∀ b, |v b-w b|≤ε) :
      |T i v-T i w|≤3*ε := by
    change |referenceCoreControlCoefficients i v q a-referenceCoreControlCoefficients i w q a|≤_
    let term (u : PauliAxis → ℝ) (b : PauliAxis) :=
      fieldCoefficientAt (referencePhysicalPosition (.inl i) (if coreControlRight b then 2 else 0)) b (u b) q a
    have hV (u : PauliAxis → ℝ) : referenceCoreControlCoefficients i u q a=∑ b, term u b := by
      simp only [referenceCoreControlCoefficients,Finset.sum_apply,term]
    rw [hV,hV]
    have hCard : Fintype.card PauliAxis=3 := by decide
    have h := abs_finite_sum_sub_bound (term v) (term w) (fun b => fieldCoefficientAt_difference _ _ _ _ _ _ he (hv b))
    simpa only [hCard,Nat.cast_ofNat] using h
  have hTerm (v : Fin (m+1) → PauliAxis → ℝ) (l r : Fin m → PauliAxis → ℝ) :
      referenceCoreControls v l r q a=(∑ i, T i (v i))+(∑ e : Fin m, (T e.castSucc (l e)+T e.succ (r e))) := by
    simp only [referenceCoreControls,Finset.sum_apply,Pi.add_apply,T]
  rw [hTerm,hTerm]
  have hSite := abs_finite_sum_sub_bound (fun i => T i (f i)) (fun i => T i (g i)) (fun i => hC i (f i) (g i) (h i))
  have hEdge := abs_finite_sum_sub_bound (fun e => T e.castSucc (fL e)+T e.succ (fR e))
    (fun e => T e.castSucc (gL e)+T e.succ (gR e)) (fun e => abs_add_sub_add_bound _ _ _ _
      (hC e.castSucc (fL e) (gL e) (hL e)) (hC e.succ (fR e) (gR e) (hR e)))
  refine (abs_add_sub_add_bound _ _ _ _ hSite hEdge).trans ?_
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  nlinarith only [he]

private theorem responseLocalTarget_trace (A : Matrix (Fin 4) (Fin 4) ℂ) :
    (-responsePauliLeft A).trace=0 ∧ (-responsePauliRight A).trace=0 := by
  have h (r : Fin 3) : (responseSinglePauli r.succ).trace=0 := by
    rw [responseSinglePauli_values]
    fin_cases r <;> norm_num [pauliX,pauliY,pauliZ,Matrix.trace,Matrix.diag,Fin.sum_univ_two]
  simp only [responsePauliLeft,responsePauliRight,Matrix.trace_neg,Matrix.trace_sum,
    Matrix.trace_smul,h,smul_zero,Finset.sum_const_zero,neg_zero,and_self]

private theorem referenceRationalSiteScalar_cast (K : Matrix (Fin 2) (Fin 2) GaussianRat) :
    (responseTargetRat*K.trace.re/2 : ℚ).cast =
      ((((responseChartTargetScale : ℂ) • K.map gaussianRatComplex).trace/2).re : ℝ) := by
  have h : (K.map gaussianRatComplex).trace=gaussianRatComplex K.trace := by
    simp only [Matrix.trace,Matrix.diag,Matrix.map_apply,map_sum]
  have h₂ (z : ℂ) : (z/2).re=z.re/2 := by rw [Complex.div_re]; norm_num; ring
  simp only [Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,responseTargetRat_cast,Matrix.trace_smul,h,
    smul_eq_mul,h₂,Complex.re_ofReal_mul,gaussianRatComplex_re]

private theorem siteScalar_error (R : ℚ) (K : Matrix (Fin 2) (Fin 2) GaussianRat)
    (A : Matrix (Fin 2) (Fin 2) ℂ)
    (hK : A=(responseChartTargetScale : ℂ) • K.map gaussianRatComplex)
    {ε : ℝ} (h : |(R : ℝ)-
        ((matrixPullback referenceCanonicalCore (∑ a, (referenceCanonicalFields A a : ℂ) • referenceCoreControl a)).trace/2).re|≤ε) :
    |((R-responseTargetRat*K.trace.re/2 : ℚ) : ℝ)-referenceCanonicalFieldScalar A|≤ε := by
  have hScalar := referenceRationalSiteScalar_cast K
  rw [← hK] at hScalar
  rw [Rat.cast_sub,hScalar,referenceCanonicalFieldScalar,sub_sub_sub_cancel_right]
  exact h

private theorem edgeScalar_error (L R : ℚ) (M : Matrix (Fin 4) (Fin 4) GaussianRat)
    (A : Matrix (Fin 4) (Fin 4) ℂ) {ε η : ℝ} (hη : 0≤η)
    (hM : ∀ i j, ‖(M.map gaussianRatComplex) i j-A i j‖≤η)
    (hL : |(L : ℝ)-((matrixPullback referenceCanonicalCore
      (∑ a, (referenceCanonicalFields (-responsePauliLeft A) a : ℂ) • referenceCoreControl a)).trace/2).re|≤ε)
    (hR : |(R : ℝ)-((matrixPullback referenceCanonicalCore
      (∑ a, (referenceCanonicalFields (-responsePauliRight A) a : ℂ) • referenceCoreControl a)).trace/2).re|≤ε) :
    |((L+R+responseRationalPauliCoordinate M (0,0) : ℚ) : ℝ)-
      (referenceCanonicalFieldScalar (-responsePauliLeft A)+referenceCanonicalFieldScalar (-responsePauliRight A)+
        responsePauliScalar A)|≤2*ε+4*η := by
  obtain ⟨hl,hr⟩ := responseLocalTarget_trace A
  have h := responsePauliCoordinate_error hη hM (0,0)
  rw [← responseRationalPauliCoordinate_exact] at h
  simp only [Rat.cast_add,referenceCanonicalFieldScalar,hl,hr,zero_div,Complex.zero_re,sub_zero,responsePauliScalar]
  exact (abs_add_sub_add_bound _ _ _ _ (abs_add_sub_add_bound _ _ _ _ hL hR) h).trans_eq (by ring)

private theorem summedProgramShift_error {m p : ℕ} (C₀ B G : ℝ)
    (hC₀ : 0≤C₀) (hB : 0≤B) (hG : 0≤G)
    (q₀ : Fin (m+1) → ℚ) (q₁ : Fin m → ℚ) (p₀ : Fin (m+1) → ℝ) (p₁ : Fin m → ℝ)
    (h₀ : ∀ i, |(q₀ i : ℝ)-p₀ i|≤(3*C₀+9*B)/(2 : ℝ)^p)
    (h₁ : ∀ e, |(q₁ e : ℝ)-p₁ e|≤(6*C₀+18*B+4*G)/(2 : ℝ)^p) :
    |(((∑ i, q₀ i)+(∑ e, q₁ e) : ℚ) : ℝ)-((∑ i, p₀ i)+(∑ e, p₁ e))|≤
      (24+18*C₀+27*B+4*G)*(m+1 : ℝ)/(2 : ℝ)^p := by
  simp only [Rat.cast_add,Rat.cast_sum]
  refine (abs_add_sub_add_bound _ _ _ _ (abs_finite_sum_sub_bound _ _ h₀)
    (abs_finite_sum_sub_bound _ _ h₁)).trans ?_
  simp only [Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hm : (0 : ℝ)≤m := Nat.cast_nonneg m
  have hh : (m : ℝ)*(6*C₀+18*B+4*G)≤((m : ℝ)+1)*(6*C₀+18*B+4*G) := by gcongr; linarith
  refine (add_le_add le_rfl hh).trans ?_
  nlinarith only [hC₀,hB,hG,hm,show 0≤(m : ℝ)*C₀ from mul_nonneg hm hC₀]

attribute [local irreducible] responseComputedSecondOrder responseCanonicalSecondOrder
  responseRationalCoreBasis referenceCanonicalFields responseCanonicalGram

/-- The runnable coefficient program uniformly approximates a single exact physical program. -/
theorem referenceRationalProgramCoefficients_error :
    ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧ ∀ {m : ℕ} (p : ℕ), p₀≤p →
      ∀ (J : Fin m → Fin 9 → ℚ) (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) GaussianRat),
        (∀ e, ‖fun a => (J e a : ℝ)‖≤1) →
        (∀ i, ‖(K i).map gaussianRatComplex‖≤3) →
        let Q := referenceRationalProgram p J K
        let V (i : Fin (m+1)) := (K i).map gaussianRatComplex
        ∃ x : Fin m → Fin 6 → ℂ,
          (∀ e, responseChartBox (responseRealCoordinates (x e))) ∧
          (∀ e, responseQuadratic (responseGramForms responseCanonicalGram) (responseRealCoordinates (x e))=
            (-responseChartTargetScale) • (fun a => (J e a : ℝ))) ∧
          (∀ q a, |(Q.drive q a : ℝ)-referenceMediatorDriveCoefficients x q a|≤C*(m+1 : ℝ)/(2 : ℝ)^p) ∧
          (∀ q a, |(Q.controls q a : ℝ)-referenceCoreControls
            (fun i => referenceCanonicalFields (referenceCanonicalSiteTargets V i))
            (fun e => referenceCanonicalFields (referenceCanonicalLeftTarget (x e)))
            (fun e => referenceCanonicalFields (referenceCanonicalRightTarget (x e))) q a|≤C*(m+1 : ℝ)/(2 : ℝ)^p) ∧
          |(Q.shift : ℝ)-referenceCanonicalProgramShift V x|≤C*(m+1 : ℝ)/(2 : ℝ)^p := by
  obtain ⟨C₀,p₀,hC₀,hSite⟩ := referenceRationalSiteFields_error
  obtain ⟨C₁,p₁,hC₁,hEdges⟩ := referenceRationalByproductFields_joint_error
  let C₂ := C₀+C₁
  let B := referenceCanonicalControlBound*768+C₂
  let G := 216*(4+‖responseCanonicalGram‖)^2
  let C := 24+18*C₂+27*B+4*G
  have hC₂ : 0<C₂ := by dsimp only [C₂]; positivity
  have hB : 0<B := by dsimp only [B]; have := referenceCanonicalControlBound_pos; positivity
  have hG : 0≤G := by dsimp only [G]; positivity
  have hC : 0<C := by dsimp only [C]; positivity
  refine ⟨C,max p₀ p₁,hC,?_⟩
  intro m p hp J K hJ hK Q V
  let ε := 1/(2 : ℝ)^p
  let σ := responseChartTargetScale
  let U (e : Fin m) := referenceRationalChartTarget (J e)
  have hε : 0≤ε := by dsimp only [ε]; positivity
  have hε₁ : ε≤1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have hσ : 0≤σ := by norm_num [σ,responseChartTargetScale]
  have hσ₁ : σ≤1 := by norm_num [σ,responseChartTargetScale]
  have hU (e : Fin m) : (fun a => (U e a : ℝ))=(-σ) • (fun a => (J e a : ℝ)) := by
    funext a
    simp only [U,referenceRationalChartTarget,Rat.cast_mul,Rat.cast_neg,responseTargetRat_cast,Pi.smul_apply,smul_eq_mul,σ]
  have hTarget (e : Fin m) : ‖fun a => (U e a : ℝ)‖≤σ := by
    rw [hU,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_nonneg hσ]
    exact mul_le_of_le_one_right hσ (hJ e)
  have hWitness (e : Fin m) := hEdges p ((le_max_right _ _).trans hp) (U e) (hTarget e)
  choose x hBox hChart hDrive hResponse hFields using hWitness
  have hQuadratic (e : Fin m) :
      responseQuadratic (responseGramForms responseCanonicalGram) (responseRealCoordinates (x e))=
      (-σ) • (fun a => (J e a : ℝ)) := (hChart e).trans (hU e)
  let f₀ (i : Fin (m+1)) := referenceRationalSiteFields p (K i)
  let f₁ (e : Fin m) := referenceRationalByproductFields p (U e) false
  let f₂ (e : Fin m) := referenceRationalByproductFields p (U e) true
  let K₀ (i : Fin (m+1)) := referenceCanonicalSiteTargets V i
  let K₁ (e : Fin m) := referenceCanonicalLeftTarget (x e)
  let K₂ (e : Fin m) := referenceCanonicalRightTarget (x e)
  have hF₀ (i : Fin (m+1)) (a : PauliAxis) :
      |(f₀ i a : ℝ)-referenceCanonicalFields (K₀ i) a|≤C₂*ε :=
    (hSite p ((le_max_left _ _).trans hp) (K i) (hK i) a).trans
      (by dsimp only [C₂,ε]; rw [mul_one_div]; gcongr; linarith)
  have hF₁ (e : Fin m) (a : PauliAxis) :
      |(f₁ e a : ℝ)-referenceCanonicalFields (K₁ e) a|≤C₂*ε :=
    (hFields e false a).trans (by dsimp only [C₂,ε]; rw [mul_one_div]; gcongr; linarith)
  have hF₂ (e : Fin m) (a : PauliAxis) :
      |(f₂ e a : ℝ)-referenceCanonicalFields (K₂ e) a|≤C₂*ε :=
    (hFields e true a).trans (by dsimp only [C₂,ε]; rw [mul_one_div]; gcongr; linarith)
  have hFAbs (f : PauliAxis → ℚ) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : ‖A‖≤768)
      (he : ∀ a, |(f a : ℝ)-referenceCanonicalFields A a|≤C₂*ε) (a : PauliAxis) : |(f a : ℝ)|≤B := by
    have h := abs_add_le ((f a : ℝ)-referenceCanonicalFields A a) (referenceCanonicalFields A a)
    rw [sub_add_cancel] at h
    have hNorm := (referenceCanonicalFields_bound A a).trans
      (mul_le_mul_of_nonneg_left hA referenceCanonicalControlBound_pos.le)
    exact h.trans ((add_le_add ((he a).trans (mul_le_of_le_one_right hC₂.le hε₁)) hNorm).trans_eq (add_comm _ _))
  have hKN₀ (i : Fin (m+1)) : ‖K₀ i‖≤768 := by
    change ‖(σ : ℂ) • V i‖≤_
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hσ]
    exact (mul_le_of_le_one_left (norm_nonneg _) hσ₁).trans ((hK i).trans (by norm_num))
  have hKN₁ (e : Fin m) : ‖K₁ e‖≤768 := by
    unfold K₁ referenceCanonicalLeftTarget
    rw [norm_neg]
    exact (responsePauliLeft_norm_le _).trans (by linarith only [referenceCanonicalSecondOrder_norm_le (x e) (hBox e)])
  have hKN₂ (e : Fin m) : ‖K₂ e‖≤768 := by
    unfold K₂ referenceCanonicalRightTarget
    rw [norm_neg]
    exact (responsePauliRight_norm_le _).trans (by linarith only [referenceCanonicalSecondOrder_norm_le (x e) (hBox e)])
  have hTrace (f : PauliAxis → ℚ) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : ‖A‖≤768)
      (hF : ∀ a, |(f a : ℝ)-referenceCanonicalFields A a|≤C₂*ε) :
      |(referenceRationalFieldTrace (responseRationalCoreBasis p) f : ℝ)-
        ((matrixPullback referenceCanonicalCore (∑ a, (referenceCanonicalFields A a : ℂ) • referenceCoreControl a)).trace/2).re|≤
        (3*C₂+9*B)*ε := by
    refine (referenceRationalFieldTrace_error p f _ hB.le (hFAbs f A hA hF) hF).trans_eq ?_
    dsimp only [ε]
    ring
  refine ⟨x,hBox,hQuadratic,?_ ,?_ ,?_⟩
  · intro q a
    let y (e : Fin m) (j : Fin 6) := gaussianRatComplex
      (responseRationalComplexCoordinates (responseRationalCalibration p (U e)) j)
    have hY (e : Fin m) (j : Fin 6) : ‖y e j-x e j‖≤2*ε := by
      change ‖y e j-x e j‖≤2*(1/(2 : ℝ)^p)
      rw [mul_one_div]
      exact hDrive e j
    have hD : (Q.drive q a : ℝ)=referenceMediatorDriveCoefficients y q a :=
      referenceMediatorDriveRat_exact (fun e => responseRationalComplexCoordinates (responseRationalCalibration p (U e))) q a
    rw [hD]
    have hd := referenceMediatorDrive_coeff_error y x (ε := 2*ε) (mul_nonneg (by norm_num) hε) hY q a
    refine hd.trans ?_
    have h₀ : (24 : ℝ)≤C := by dsimp only [C]; linarith only [hC₂,hB,hG]
    have hh := mul_le_mul h₀ (show (m : ℝ)≤(m : ℝ)+1 by linarith) (Nat.cast_nonneg m) hC.le
    change 12*(m : ℝ)*(2*ε)≤C*(m+1 : ℝ)/(2 : ℝ)^p
    calc
      _ = 24*(m : ℝ)*ε := by ring
      _ ≤ C*(m+1 : ℝ)*ε := mul_le_mul_of_nonneg_right hh hε
      _ = _ := by dsimp only [ε]; ring
  · intro q a
    change |(referenceCoreControlsRat f₀ f₁ f₂ q a : ℝ)-referenceCoreControls
      (fun i => referenceCanonicalFields (K₀ i)) (fun e => referenceCanonicalFields (K₁ e))
      (fun e => referenceCanonicalFields (K₂ e)) q a|≤_
    rw [referenceCoreControlsRat_exact]
    have h := referenceCoreControls_coeff_error _ _ _ _ _ _ (mul_nonneg hC₂.le hε) hF₀ hF₁ hF₂ q a
    refine h.trans ?_
    rw [show 9*(m+1 : ℝ)*(C₂*ε)=9*C₂*(m+1 : ℝ)*ε by ring]
    change _≤C*(m+1 : ℝ)/(2 : ℝ)^p
    rw [← mul_one_div]
    gcongr
    dsimp only [C]
    linarith only [hC₂,hB,hG]
  · let Q₀ (i : Fin (m+1)) := referenceRationalFieldTrace (responseRationalCoreBasis p) (f₀ i)-responseTargetRat*(K i).trace.re/2
    let Q₁ (e : Fin m) := referenceRationalFieldTrace (responseRationalCoreBasis p) (f₁ e)+
      referenceRationalFieldTrace (responseRationalCoreBasis p) (f₂ e)+responseRationalPauliCoordinate (responseComputedSecondOrder p (U e)) (0,0)
    let P₀ (i : Fin (m+1)) := referenceCanonicalFieldScalar (K₀ i)
    let P₁ (e : Fin m) := referenceCanonicalFieldScalar (K₁ e)+referenceCanonicalFieldScalar (K₂ e)+responsePauliScalar (responseCanonicalSecondOrder (x e))
    have h₀ (i : Fin (m+1)) : |(Q₀ i : ℝ)-P₀ i|≤(3*C₂+9*B)/(2 : ℝ)^p := by
      rw [← mul_one_div]
      exact siteScalar_error _ (K i) (K₀ i) rfl (hTrace _ _ (hKN₀ i) (hF₀ i))
    have h₁ (e : Fin m) : |(Q₁ e : ℝ)-P₁ e|≤(6*C₂+18*B+4*G)/(2 : ℝ)^p := by
      have hh := edgeScalar_error _ _ (responseComputedSecondOrder p (U e)) (responseCanonicalSecondOrder (x e))
        (η := G/(2 : ℝ)^p) (by positivity) (hResponse e) (hTrace _ _ (hKN₁ e) (hF₁ e)) (hTrace _ _ (hKN₂ e) (hF₂ e))
      refine hh.trans_eq ?_
      dsimp only [ε]
      ring
    have hQ : Q.shift=(∑ i, Q₀ i)+(∑ e, Q₁ e) := by
      simp only [Q,referenceRationalProgram,eagerFiniteMatrix_eq,Q₀,Q₁,f₀,f₁,f₂,U]
    rw [hQ]
    exact summedProgramShift_error C₂ B G hC₂.le hB.le hG Q₀ Q₁ P₀ P₁ h₀ h₁


theorem referenceRationalProgram_error :
    ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧ ∀ {m : ℕ} (p : ℕ), p₀≤p →
      ∀ (J : Fin m → Fin 9 → ℚ) (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) GaussianRat),
        (∀ e, ‖fun a => (J e a : ℝ)‖≤1) →
        (∀ i, (K i |>.map gaussianRatComplex).IsHermitian ∧ ‖(K i).map gaussianRatComplex‖≤3) →
        let T := referenceLogicalHamiltonian (fun e a => (J e a : ℝ)) (fun i => (K i).map gaussianRatComplex)
        let W := referenceCanonicalLogicalChange m
        let Q := referenceRationalProgram p J K
        ∃ P : PartIIFieldProgram referenceCanonicalProgramBound (matrixPullback Wᴴ T),
          (∀ q a, |(Q.drive q a : ℝ)-P.drive q a|≤C*(m+1 : ℝ)/(2 : ℝ)^p) ∧
          (∀ q a, |(Q.controls q a : ℝ)-P.controls q a|≤C*(m+1 : ℝ)/(2 : ℝ)^p) ∧
          |(Q.shift : ℝ)-P.shift|≤C*(m+1 : ℝ)/(2 : ℝ)^p := by
  obtain ⟨C,p₀,hC,h⟩ := referenceRationalProgramCoefficients_error
  refine ⟨C,p₀,hC,?_⟩
  intro m p hp J K hJ hK T W Q
  obtain ⟨x,hbox,hquad,hDrive,hControls,hShift⟩ := h p hp J K hJ (fun i => (hK i).2)
  exact ⟨referenceCanonicalProgram (fun e a => (J e a : ℝ)) (fun i => (K i).map gaussianRatComplex)
    (fun i => (hK i).1) (fun i => (hK i).2) x hbox hquad,hDrive,hControls,hShift⟩

end
end QMA1D
