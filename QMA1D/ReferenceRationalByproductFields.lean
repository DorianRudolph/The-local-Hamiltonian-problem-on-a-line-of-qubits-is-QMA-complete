import QMA1D.ResponseByproductPrecision
import QMA1D.CoreFieldSolvePrecision

/-! The mediator byproducts determine rational counterfields through two three-variable solves. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def referencePauliChartIndex : PauliAxis → Fin 4
  | .X => 1
  | .Y => 2
  | .Z => 3

def referenceRationalByproductFields (p : ℕ) (t : Fin 9 → ℚ) (right : Bool) : PauliAxis → ℚ :=
  let A := eagerFiniteMatrix (responseComputedSecondOrder p t)
  let W := eagerFiniteMatrix (responseRationalCoreBasis p)
  referenceRationalFieldSolve W (fun a =>
    -responseRationalPauliCoordinate A (if right then (0,referencePauliChartIndex a) else (referencePauliChartIndex a,0)))

noncomputable section

private theorem corePauliCoordinate_chart_basis (a : PauliAxis) (r : Fin 3) :
    corePauliCoordinate a (responseSinglePauli r.succ) =
      if referencePauliChartIndex a=r.succ then 1 else 0 := by
  rw [responseSinglePauli_values]
  cases a <;> fin_cases r <;>
    norm_num [corePauliCoordinate,pauliMat,pauliX,pauliY,pauliZ,Matrix.trace,Matrix.mul_apply,
      Fin.sum_univ_two,referencePauliChartIndex,Complex.I_sq]

private theorem corePauliCoordinate_byproduct (A : Matrix (Fin 4) (Fin 4) ℂ) (a : PauliAxis) (right : Bool) :
    (corePauliCoordinate a (if right then -responsePauliRight A else -responsePauliLeft A)).re =
      -(responsePauliProductCoordinate A
        (if right then (0,referencePauliChartIndex a) else (referencePauliChartIndex a,0))).re := by
  have hCoeff (v : Fin 3 → ℝ) :
      (corePauliCoordinate a (∑ r : Fin 3, (v r : ℂ) • responseSinglePauli r.succ)).re =
        v ⟨(referencePauliChartIndex a).val-1,by cases a <;> decide⟩ := by
    let r : Fin 3 := ⟨(referencePauliChartIndex a).val-1,by cases a <;> decide⟩
    have hr : r.succ=referencePauliChartIndex a := by cases a <;> rfl
    simp only [map_sum,map_smul,corePauliCoordinate_chart_basis,Complex.re_sum,← hr,Fin.succ_inj,
      smul_eq_mul]
    rw [Finset.sum_eq_single r]
    · simp
    · intro b _ h
      rw [ite_eq_right (Ne.symm h),mul_zero,Complex.zero_re]
    · simp
  cases right
  · simp only [Bool.false_eq_true,ite_false,map_neg,Complex.neg_re,responsePauliLeft]
    rw [hCoeff]
    cases a <;> rfl
  · simp only [ite_true,map_neg,Complex.neg_re,responsePauliRight]
    rw [hCoeff]
    cases a <;> rfl

private theorem responsePauliProduct_entry_le_one (p : ResponsePauliPair) (i j : Fin 4) :
    ‖responsePauliProduct p i j‖≤1 := by
  obtain ⟨a,b⟩ := p
  rw [responsePauliProduct_matrix,Matrix.reindex_apply,Matrix.submatrix_apply,Matrix.kronecker_apply,norm_mul]
  have h (r : Fin 4) (u v : Fin 2) : ‖responseSinglePauli r u v‖≤1 := by
    rw [responseSinglePauli_values]
    fin_cases r <;> fin_cases u <;> fin_cases v <;>
      simp [pauliX,pauliY,pauliZ,Matrix.one_apply]
  exact mul_le_one₀ (h _ _ _) (norm_nonneg _) (h _ _ _)

theorem responsePauliCoordinate_error {A B : Matrix (Fin 4) (Fin 4) ℂ} {ε : ℝ}
    (hε : 0≤ε) (hDiff : ∀ i j, ‖A i j-B i j‖≤ε) (p : ResponsePauliPair) :
    |(responsePauliProductCoordinate A p).re-(responsePauliProductCoordinate B p).re|≤4*ε := by
  rw [← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold responsePauliProductCoordinate
  rw [← sub_div,← Finset.sum_sub_distrib,norm_div]
  have h (q : ResponsePauliPair) : ‖responsePauliProduct p q.1 q.2*A q.2 q.1 -
      responsePauliProduct p q.1 q.2*B q.2 q.1‖≤ε := by
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (responsePauliProduct_entry_le_one _ _ _)).trans (hDiff _ _)
  have h16 : ‖∑ q : ResponsePauliPair,
      (responsePauliProduct p q.1 q.2*A q.2 q.1-responsePauliProduct p q.1 q.2*B q.2 q.1)‖≤16*ε := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ε) (fun q _ => h q)).trans_eq ?_)
    simp [ResponsePauliPair,nsmul_eq_mul]
  rw [show ‖(4:ℂ)‖=4 by norm_num]
  exact (div_le_div_of_nonneg_right h16 (by norm_num)).trans_eq (by ring)

attribute [local irreducible] responseCanonicalGram referenceCanonicalFieldMatrix
  responseRationalCoreBasis responseComputedSecondOrder responseCanonicalSecondOrder

theorem referenceRationalByproductFields_joint_error :
    ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧ ∀ (p : ℕ), p₀≤p → ∀ (t : Fin 9 → ℚ),
      ‖fun i => (t i : ℝ)‖≤responseChartTargetScale →
      ∃ (x : Fin 6 → ℂ), responseChartBox (responseRealCoordinates x) ∧
        responseQuadratic (responseGramForms responseCanonicalGram) (responseRealCoordinates x)=
          (fun i => (t i : ℝ)) ∧
        (∀ j, ‖gaussianRatComplex (responseRationalComplexCoordinates (responseRationalCalibration p t) j)-x j‖≤
          2/(2 : ℝ)^p) ∧
        (∀ u v, ‖gaussianRatComplex (responseComputedSecondOrder p t u v)-responseCanonicalSecondOrder x u v‖≤
          (216*(4+‖responseCanonicalGram‖)^2)/(2 : ℝ)^p) ∧
        ∀ (r : Bool) (a : PauliAxis),
        |(referenceRationalByproductFields p t r a : ℝ)-
          referenceCanonicalFields (if r then referenceCanonicalRightTarget x else referenceCanonicalLeftTarget x) a|≤
          C/(2 : ℝ)^p := by
  let G := 216*(4+‖responseCanonicalGram‖)^2
  let D := 3+4*G
  let A := referenceCanonicalFieldMatrix
  let B := |A.det|
  let Z := ∑ b : PauliAxis, ∑ c : PauliAxis, |A b c|
  let M := 260+D+Z
  let F := (2/B+2*(6*M^3)/B^2)*(18*M^2*D)
  have hB : 0<B := abs_pos.mpr (isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det A).mp referenceCanonicalFieldMatrix_isUnit))
  have hG : 0<G := by dsimp only [G]; positivity
  have hD : 0<D := by dsimp only [D]; positivity
  have hZ : 0≤Z := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 0<M := by dsimp only [M]; linarith only [hZ,hD]
  have hAZ (b c : PauliAxis) : |A b c|≤Z := by
    have h₁ : |A b c|≤∑ j : PauliAxis, |A b j| :=
      Finset.single_le_sum (f := fun j => |A b j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    have h₂ : (∑ j : PauliAxis, |A b j|)≤Z :=
      Finset.single_le_sum (f := fun i : PauliAxis => ∑ j : PauliAxis, |A i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    exact h₁.trans h₂
  have hF : 0≤F := by dsimp only [F]; positivity
  let S := 18*M^2*D
  have hS : 0<S := by dsimp only [S]; positivity
  obtain ⟨p₀,hp₀⟩ := exists_pow_lt_of_lt_one (div_pos (half_pos hB) hS : 0<B/2/S)
    (by norm_num : (1/2 : ℝ)<1)
  refine ⟨1+F,p₀,by linarith only [hF],fun p hp t ht => ?_⟩
  obtain ⟨x,hBox,hQuadratic,hDrive,hApprox⟩ := responseComputedSecondOrder_joint_error p t ht
  refine ⟨x,hBox,hQuadratic,hDrive,hApprox,fun r a => ?_⟩
  let Q := responseComputedSecondOrder p t
  let R := responseCanonicalSecondOrder x
  let idx (b : PauliAxis) : ResponsePauliPair :=
    if r then (0,referencePauliChartIndex b) else (referencePauliChartIndex b,0)
  let u (b : PauliAxis) := -responseRationalPauliCoordinate Q (idx b)
  let v (b : PauliAxis) := -(responsePauliProductCoordinate R (idx b)).re
  let ε := D/(2 : ℝ)^p
  have hε : 0≤ε := by dsimp only [ε]; positivity
  have hεD : ε≤D := div_le_self hD.le (one_le_pow₀ (by norm_num))
  have hA (b c : PauliAxis) : |A b c|≤M :=
    (hAZ b c).trans (by dsimp only [M]; linarith only [hD])
  have hAp (b c : PauliAxis) : |(referenceRationalFieldMatrix (responseRationalCoreBasis p) b c : ℝ)|≤M := by
    have h := referenceRationalFieldMatrix_error p b c
    let q := (referenceRationalFieldMatrix (responseRationalCoreBasis p) b c : ℝ)
    have h₃ : 3*(1/(2 : ℝ)^p)≤3 :=
      (mul_le_mul_of_nonneg_left (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)) (by norm_num)).trans_eq
        (mul_one _)
    have hAdd := abs_add_le (q-A b c) (A b c)
    rw [sub_add_cancel] at hAdd
    exact hAdd.trans ((add_le_add (h.trans h₃) (hAZ b c)).trans (by dsimp only [M]; linarith only [hD]))
  have hErr (b : PauliAxis) : |(u b : ℝ)-v b|≤ε := by
    have h := responsePauliCoordinate_error (A := Q.map gaussianRatComplex) (B := R)
      (ε := G/(2 : ℝ)^p) (by positivity) hApprox (idx b)
    rw [show (u b : ℝ)=-(responsePauliProductCoordinate (Q.map gaussianRatComplex) (idx b)).re by
      dsimp only [u]; rw [Rat.cast_neg,responseRationalPauliCoordinate_exact],show v b=-(responsePauliProductCoordinate R (idx b)).re from rfl,
      neg_sub_neg,abs_sub_comm]
    exact h.trans (by
      change 4*(G/(2 : ℝ)^p)≤(3+4*G)/(2 : ℝ)^p
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (show 4*G≤3+4*G by linarith only []) (pow_nonneg (by norm_num : (0 : ℝ)≤2) p))
  have hV (b : PauliAxis) : |v b|≤256 := by
    have h := responsePauliCoordinate_error (A := R) (B := 0) (ε := 64) (by norm_num)
      (fun i j => by
        simp only [Matrix.zero_apply,sub_zero]
        exact ((matrix_entry_norm_le_operatorNorm R i j).trans_eq (operatorNorm_eq_l2 R)).trans
          (referenceCanonicalSecondOrder_norm_le x hBox)) (idx b)
    simpa [v,responsePauliProductCoordinate,show (4 : ℝ)*64=256 by norm_num] using h
  have hv (b : PauliAxis) : |v b|≤M := (hV b).trans (by dsimp only [M]; linarith only [hD,hZ])
  have hu (b : PauliAxis) : |(u b : ℝ)|≤M := by
    have h := abs_add_le ((u b : ℝ)-v b) (v b)
    rw [sub_add_cancel] at h
    exact h.trans ((add_le_add ((hErr b).trans hεD) (hV b)).trans (by
      dsimp only [M]; linarith only [hZ]))
  have hp' : 3*(1/(2 : ℝ)^p)≤ε := by
    dsimp only [ε,D]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith only [hG]) (by positivity)
  have hNear : 18*M^2*ε≤B/2 := by
    change 18*M^2*(D/(2 : ℝ)^p)≤_
    rw [← mul_div_assoc,show 18*M^2*D=S from rfl,← mul_one_div,← _root_.one_div_pow]
    have hPower := (pow_le_pow_of_le_one (by norm_num : (0 : ℝ)≤1/2) (by norm_num) hp).trans hp₀.le
    exact (mul_le_mul_of_nonneg_left hPower hS.le).trans_eq (by field_simp)
  have hSol := referenceRationalFieldSolve_error p u v hM.le hA hAp hv hu hErr hp' hNear a
  have hTarget : referenceCanonicalFields (if r then referenceCanonicalRightTarget x else referenceCanonicalLeftTarget x) a =
      referenceCanonicalFieldSolve v a := by
    unfold referenceCanonicalFields
    congr 1
    funext b
    simpa only [referenceCanonicalRightTarget,referenceCanonicalLeftTarget,R,idx,v] using corePauliCoordinate_byproduct R b r
  have hDet : |(A.updateCol a v).det|≤6*M^3 := by
    rw [← corePauliDeterminant_exact]
    let B := A.updateCol a v
    have hEntries (b c : PauliAxis) : |B b c|≤M := by
      by_cases h : c=a <;> simp [B,Matrix.updateCol,h,hA,hv]
    have hTriple (i j k : PauliAxis) : |B .X i*B .Y j*B .Z k|≤M^3 := by
      simp only [abs_mul,pow_succ,pow_zero,one_mul]
      gcongr <;> exact hEntries _ _
    unfold corePauliDeterminant
    exact ((abs_sub _ _).trans (add_le_add ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_sub _ _).trans (add_le_add (hTriple ..) (hTriple ..))) (hTriple ..))) (hTriple ..)))
      (hTriple ..))) (hTriple ..))).trans_eq (by ring)
  rw [hTarget]
  simp only [referenceRationalByproductFields,eagerFiniteMatrix_eq]
  change |(referenceRationalFieldSolve (responseRationalCoreBasis p) u a : ℝ)-referenceCanonicalFieldSolve v a|≤_
  refine hSol.trans ?_
  calc
    _ ≤ (2/B+2*(6*M^3)/B^2)*(18*M^2*ε) := by
      gcongr
    _ = F/(2 : ℝ)^p := by dsimp only [F,ε]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem referenceRationalByproductFields_error :
    ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧ ∀ (p : ℕ), p₀≤p → ∀ (t : Fin 9 → ℚ),
      ‖fun i => (t i : ℝ)‖≤responseChartTargetScale →
      ∃ (x : Fin 6 → ℂ), responseChartBox (responseRealCoordinates x) ∧
        responseQuadratic (responseGramForms responseCanonicalGram) (responseRealCoordinates x)=
          (fun i => (t i : ℝ)) ∧ ∀ (r : Bool) (a : PauliAxis),
        |(referenceRationalByproductFields p t r a : ℝ)-
          referenceCanonicalFields (if r then referenceCanonicalRightTarget x else referenceCanonicalLeftTarget x) a|≤
          C/(2 : ℝ)^p := by
  obtain ⟨C,p₀,hC,h⟩ := referenceRationalByproductFields_joint_error
  refine ⟨C,p₀,hC,fun p hp t ht => ?_⟩
  obtain ⟨x,hBox,hQ,_,_,hFields⟩ := h p hp t ht
  exact ⟨x,hBox,hQ,hFields⟩

end
end QMA1D
