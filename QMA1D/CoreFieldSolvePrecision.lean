import QMA1D.ReferenceRationalCounterfieldError

/-! Quantitative stability for the fixed, real three-control field solve. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem abs_product_three_difference (a b c x y z B ε : ℝ) (hB : 0≤B)
    (ha : |a|≤B) (hb : |b|≤B) (hc : |c|≤B) (hx : |x|≤B) (hy : |y|≤B) (hz : |z|≤B)
    (hax : |a-x|≤ε) (hby : |b-y|≤ε) (hcz : |c-z|≤ε) :
    |a*b*c-x*y*z|≤3*B^2*ε := by
  rw [show a*b*c-x*y*z=((a-x)*b*c+x*(b-y)*c)+x*y*(c-z) by ring]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) (le_refl _)).trans ?_)
  simp only [abs_mul]
  have he : 0 ≤ ε := (abs_nonneg _).trans hax
  calc
    _ ≤ ε*B*B+B*ε*B+B*B*ε := by gcongr
    _ = _ := by ring

theorem corePauliDeterminant_difference (A B : Matrix PauliAxis PauliAxis ℝ) {M ε : ℝ}
    (hM : 0≤M) (hA : ∀ i j, |A i j|≤M) (hB : ∀ i j, |B i j|≤M)
    (he : ∀ i j, |A i j-B i j|≤ε) :
    |corePauliDeterminant A-corePauliDeterminant B|≤18*M^2*ε := by
  have hh (i j k l u v : PauliAxis) :
      |A i j*A k l*A u v-B i j*B k l*B u v|≤3*M^2*ε :=
    abs_product_three_difference _ _ _ _ _ _ _ _ hM
      (hA i j) (hA k l) (hA u v) (hB i j) (hB k l) (hB u v) (he i j) (he k l) (he u v)
  let d (i j k l u v : PauliAxis) := A i j*A k l*A u v-B i j*B k l*B u v
  have hD : corePauliDeterminant A-corePauliDeterminant B =
      d .X .X .Y .Y .Z .Z - d .X .X .Y .Z .Z .Y -
      d .X .Y .Y .X .Z .Z + d .X .Y .Y .Z .Z .X +
      d .X .Z .Y .X .Z .Y - d .X .Z .Y .Y .Z .X := by unfold corePauliDeterminant d; ring
  rw [hD]
  refine (abs_sub _ _).trans ((add_le_add
    ((abs_add_le ..).trans (add_le_add
      ((abs_add_le ..).trans (add_le_add
        ((abs_sub _ _).trans (add_le_add
          ((abs_sub _ _).trans (add_le_add (hh ..) (hh ..))) (hh ..))) (hh ..))) (hh ..)))
    (hh ..)).trans_eq (by ring))

private theorem ratio_error (N D n d : ℝ) (hd : d≠0) (h : |D-d|≤|d|/2) :
    |N/D-n/d| ≤ (2/|d|)*|N-n|+ (2 * |n|/|d|^2)*|D-d| := by
  have hL : |d|/2≤|D| := by
    have hh := abs_add_le D (d-D)
    rw [add_sub_cancel,abs_sub_comm d D] at hh
    linarith
  have hAbs : 0 < |d| := abs_pos.mpr hd
  have hD : D≠0 := abs_ne_zero.mp (ne_of_gt ((half_pos hAbs).trans_le hL))
  rw [show N/D-n/d=(N-n)/D+n*(d-D)/(D*d) by field_simp <;> ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_div,abs_div,abs_mul,abs_mul,abs_sub_comm d D]
  have hFirst : |N-n|/|D|≤(2/|d|)*|N-n| := by
    calc
      _ ≤ |N-n|/(|d|/2) := div_le_div_of_nonneg_left (abs_nonneg _) (half_pos hAbs) hL
      _ = _ := by field_simp
  have hSecond : |n| * |D-d| / (|D| * |d|)≤(2 * |n|/|d|^2)*|D-d| := by
    calc
      _ ≤ |n| * |D-d| / ((|d|/2) * |d|) := div_le_div_of_nonneg_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
        (mul_pos (half_pos hAbs) hAbs) (mul_le_mul_of_nonneg_right hL hAbs.le)
      _ = _ := by field_simp
  exact add_le_add hFirst hSecond

noncomputable section

theorem referenceCanonicalFieldSolve_cramer (k : PauliAxis → ℝ) (a : PauliAxis) :
    referenceCanonicalFieldSolve k a =
      corePauliDeterminant (referenceCanonicalFieldMatrix.updateCol a k)/
        corePauliDeterminant referenceCanonicalFieldMatrix := by
  rw [corePauliDeterminant_exact,corePauliDeterminant_exact,← Matrix.cramer_apply,
    ← Matrix.det_smul_inv_mulVec_eq_cramer _ _
      ((Matrix.isUnit_iff_isUnit_det referenceCanonicalFieldMatrix).mp referenceCanonicalFieldMatrix_isUnit),
    Pi.smul_apply,smul_eq_mul,referenceCanonicalFieldSolve]
  have hD : referenceCanonicalFieldMatrix.det≠0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det referenceCanonicalFieldMatrix).mp referenceCanonicalFieldMatrix_isUnit)
  field_simp

theorem referenceRationalFieldSolve_cast_cramer (W : Matrix (Fin 8) (Fin 2) GaussianRat)
    (k : PauliAxis → ℚ) (a : PauliAxis) :
    let A := (referenceRationalFieldMatrix W).map (fun q : ℚ => (q : ℝ))
    (referenceRationalFieldSolve W k a : ℝ) =
      corePauliDeterminant (A.updateCol a (fun b => (k b : ℝ))) / corePauliDeterminant A := by
  dsimp only [referenceRationalFieldSolve,corePauliDeterminant]
  have h (i j : PauliAxis) :
      (((referenceRationalFieldMatrix W).updateCol a k i j : ℚ) : ℝ)=
        ((referenceRationalFieldMatrix W).map (fun q : ℚ => (q : ℝ))).updateCol a (fun b => (k b : ℝ)) i j := by
    by_cases hj : j=a <;> simp [Matrix.updateCol,Matrix.map_apply,hj,apply_ite]
  simp only [Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_mul,h,Matrix.map_apply]

theorem referenceRationalFieldSolve_error (p : ℕ) (u : PauliAxis → ℚ) (v : PauliAxis → ℝ)
    {M ε : ℝ} (hM : 0≤M)
    (hA : ∀ a b, |referenceCanonicalFieldMatrix a b|≤M)
    (hA' : ∀ a b, |(referenceRationalFieldMatrix (responseRationalCoreBasis p) a b : ℝ)|≤M)
    (hv : ∀ a, |v a|≤M) (hu : ∀ a, |(u a : ℝ)|≤M)
    (he : ∀ a, |(u a : ℝ)-v a|≤ε) (hp : 3*(1/(2 : ℝ)^p)≤ε)
    (hNear : 18*M^2*ε≤|referenceCanonicalFieldMatrix.det|/2) (a : PauliAxis) :
    |(referenceRationalFieldSolve (responseRationalCoreBasis p) u a : ℝ)-referenceCanonicalFieldSolve v a|≤
      ((2/|referenceCanonicalFieldMatrix.det|)+
        2 * |(referenceCanonicalFieldMatrix.updateCol a v).det|/|referenceCanonicalFieldMatrix.det|^2)*(18*M^2*ε) := by
  rw [referenceRationalFieldSolve_cast_cramer,referenceCanonicalFieldSolve_cramer]
  let A := referenceCanonicalFieldMatrix
  let B := (referenceRationalFieldMatrix (responseRationalCoreBasis p)).map (fun q : ℚ => (q : ℝ))
  let u' (i : PauliAxis) : ℝ := u i
  have hE (i j : PauliAxis) : |B i j-A i j|≤ε :=
    (referenceRationalFieldMatrix_error p i j).trans hp
  have hN := corePauliDeterminant_difference (B.updateCol a u') (A.updateCol a v) (ε := ε) hM
    (by intro i j; by_cases h : j=a <;> simp [Matrix.updateCol,h,u',hu,hA',B])
    (by intro i j; by_cases h : j=a <;> simp [Matrix.updateCol,h,hv,hA,A])
    (by intro i j; by_cases h : j=a <;> simp [Matrix.updateCol,h,he,u',hE])
  have hD := corePauliDeterminant_difference B A hM hA' hA hE
  have hd : A.det≠0 :=
    isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A).mp referenceCanonicalFieldMatrix_isUnit)
  simp only [corePauliDeterminant_exact] at hN hD ⊢
  refine (ratio_error (B.updateCol a u').det B.det (A.updateCol a v).det A.det hd (hD.trans hNear)).trans ?_
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hN (by positivity))
    (mul_le_mul_of_nonneg_left hD (by positivity))

end
end QMA1D
