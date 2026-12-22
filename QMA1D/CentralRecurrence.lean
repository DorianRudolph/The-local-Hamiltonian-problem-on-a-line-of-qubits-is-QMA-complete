import QMA1D.Step0_Toolkit
import QMA1D.Step2a_ElemSymm
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Instances.Matrix

/-! The exact finite recurrence and terminal penalty from AI-12, Section 5. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder
open Filter Topology

noncomputable section

/-- Unnormalized ladder amplitudes, with the vacuum coordinate fixed to one. -/
def centralAmplitude (f : ℕ → ℂ) (z : ℂ) (r : ℕ) : ℂ :=
  (-z) ^ r / ∏ q ∈ Finset.range r, f q

@[simp] theorem centralAmplitude_zero (f : ℕ → ℂ) (z : ℂ) :
    centralAmplitude f z 0 = 1 := by
  simp [centralAmplitude]

theorem centralAmplitude_step (f : ℕ → ℂ) (z : ℂ) (r : ℕ) (hf : f r ≠ 0) :
    f r * centralAmplitude f z (r + 1) + z * centralAmplitude f z r = 0 := by
  simp only [centralAmplitude, pow_succ, Finset.prod_range_succ, div_mul_eq_div_div]
  rw [← mul_div_assoc, mul_comm (f r), mul_div_cancel_right₀ _ hf, ← mul_div_assoc,
    ← add_div]
  ring

/-- The interior rows of F + zI on a ladder with D+1 rungs. -/
def centralRows (D : ℕ) (f : ℕ → ℂ) (z : ℂ) : Matrix (Fin D) (Fin (D + 1)) ℂ :=
  Matrix.of fun r s =>
    (if s = r.castSucc then z else 0) + (if s = r.succ then f r else 0)

theorem centralRows_mulVec {D : ℕ} (f : ℕ → ℂ) (z : ℂ)
    (ψ : Fin (D + 1) → ℂ) (r : Fin D) :
    ((centralRows D f z).mulVec ψ) r = f r * ψ r.succ + z * ψ r.castSucc := by
  simp [Matrix.mulVec, dotProduct, centralRows, add_mul, Finset.sum_add_distrib,
    ite_mul, add_comm]

/-- The interior comparison operator is the Gram matrix of the retained rows. -/
def centralComparison (D : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ :=
  (centralRows D f z)ᴴ * centralRows D f z

/-- Dropping the terminal row gives a one-dimensional kernel, with the explicit
amplitudes from the paper. The result holds for every finite number of rungs. -/
theorem centralComparison_kernel {D : ℕ} (f : ℕ → ℂ) (z : ℂ)
    (hf : ∀ r < D, f r ≠ 0) (ψ : Fin (D + 1) → ℂ) :
    (centralComparison D f z).mulVec ψ = 0 ↔
      ∃ c : ℂ, ∀ r, ψ r = c * centralAmplitude f z r := by
  rw [centralComparison, Matrix.conjTranspose_mul_self_mulVec_eq_zero]
  constructor
  · intro h
    refine ⟨ψ 0, ?_⟩
    intro r
    induction r using Fin.induction with
    | zero => simp
    | succ r ih =>
      have hrow := congrFun h r
      rw [centralRows_mulVec] at hrow
      rw [ih] at hrow
      have hformula := congrArg (ψ 0 * ·) (centralAmplitude_step f z (r : ℕ) (hf r r.isLt))
      apply mul_left_cancel₀ (hf r r.isLt)
      simp only [Fin.val_succ, Pi.zero_apply] at hrow ⊢
      calc
        f (r : ℕ) * ψ r.succ = -(z * (ψ 0 * centralAmplitude f z r)) :=
          eq_neg_of_add_eq_zero_left hrow
        _ = f (r : ℕ) * (ψ 0 * centralAmplitude f z ((r : ℕ) + 1)) := by
          rw [mul_add, mul_zero] at hformula
          linear_combination -hformula
  · rintro ⟨c, hc⟩
    ext r
    rw [centralRows_mulVec, hc, hc]
    simp only [Fin.val_succ, Fin.val_castSucc, Pi.zero_apply]
    linear_combination c * centralAmplitude_step f z (r : ℕ) (hf r r.isLt)

/-- The retained physical terminal term in Section 5.3 of AI-12. -/
def centralPhysical (D : ℕ) (f : ℕ → ℂ) (z : ℂ) (v : ℝ) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) ℂ :=
  centralComparison D f z +
    Matrix.diagonal (fun r => if r = Fin.last D then ((v + Complex.normSq z : ℝ) : ℂ) else 0)

theorem centralPhysical_rayleigh (D : ℕ) (f : ℕ → ℂ) (z : ℂ) (v : ℝ)
    (ψ : Fin (D + 1) → ℂ) :
    rayleigh (centralPhysical D f z v) ψ = rayleigh (centralComparison D f z) ψ +
      (v + Complex.normSq z) * Complex.normSq (ψ (Fin.last D)) := by
  unfold centralPhysical rayleigh
  simp only [Matrix.add_mulVec, innerVec_add_right, Complex.add_re, add_right_inj]
  unfold innerVec
  rw [Complex.re_sum, Finset.sum_eq_single (Fin.last D)]
  · simp [Matrix.mulVec_diagonal, Complex.mul_re, Complex.normSq_apply]
    ring
  · intro r _ hr
    simp [Matrix.mulVec_diagonal, hr]
  · simp

theorem centralComparison_le_physical (D : ℕ) (f : ℕ → ℂ) (z : ℂ) (v : ℝ)
    (hv : 0 ≤ v) :
    matLe (centralComparison D f z) (centralPhysical D f z v) := by
  intro ψ
  rw [centralPhysical_rayleigh, le_add_iff_nonneg_right]
  exact mul_nonneg (add_nonneg hv (Complex.normSq_nonneg z))
    (Complex.normSq_nonneg (ψ (Fin.last D)))

/-- The products of squared ladder coefficients appearing in the partition sum. -/
def centralProduct (f : ℕ → ℂ) (r : ℕ) : ℝ :=
  ∏ q ∈ Finset.range r, Complex.normSq (f q)

theorem centralProduct_pos {f : ℕ → ℂ} {D : ℕ} (hf : ∀ q < D, f q ≠ 0) :
    0 < centralProduct f D :=
  Finset.prod_pos fun q hq => Complex.normSq_pos.mpr (hf q (Finset.mem_range.mp hq))

theorem centralAmplitude_normSq (f : ℕ → ℂ) (z : ℂ) (r : ℕ) :
    Complex.normSq (centralAmplitude f z r) = Complex.normSq z ^ r / centralProduct f r := by
  simp only [centralAmplitude, centralProduct, Complex.normSq_div, map_pow,
    map_prod, Complex.normSq_neg]

def centralPartition (D : ℕ) (f : ℕ → ℂ) (x : ℝ) : ℝ :=
  ∑ r : Fin (D + 1), x ^ (r : ℕ) / centralProduct f r

theorem centralPartition_ge_one (D : ℕ) (f : ℕ → ℂ) {x : ℝ} (hx : 0 ≤ x) :
    1 ≤ centralPartition D f x := by
  have hr (r : Fin (D + 1)) : 0 ≤ x ^ (r : ℕ) / centralProduct f r :=
    div_nonneg (pow_nonneg hx _) (Finset.prod_nonneg fun q _ => Complex.normSq_nonneg (f q))
  simpa [centralPartition, centralProduct] using
    (Finset.single_le_sum (fun r _ => hr r) (Finset.mem_univ (0 : Fin (D + 1))))

theorem centralPartition_zero (D : ℕ) (f : ℕ → ℂ) : centralPartition D f 0 = 1 := by
  unfold centralPartition
  rw [Finset.sum_eq_single (0 : Fin (D + 1))]
  · simp [centralProduct]
  · intro r _ hr
    have hval : (r : ℕ) ≠ 0 := fun h => hr (Fin.ext h)
    simp [zero_pow hval]
  · simp

/-- The normalized kernel vector, whose vacuum coordinate is positive real. -/
def centralState (D : ℕ) (f : ℕ → ℂ) (z : ℂ) (r : Fin (D + 1)) : ℂ :=
  centralAmplitude f z r / (Real.sqrt (centralPartition D f (Complex.normSq z)) : ℂ)

theorem centralState_occupation (D : ℕ) (f : ℕ → ℂ) (z : ℂ) (r : Fin (D + 1)) :
    Complex.normSq (centralState D f z r) =
      (Complex.normSq z ^ (r : ℕ) / centralProduct f r) /
        centralPartition D f (Complex.normSq z) := by
  rw [centralState, Complex.normSq_div, centralAmplitude_normSq, Complex.normSq_ofReal,
    Real.mul_self_sqrt (le_trans zero_le_one (centralPartition_ge_one _ _ (Complex.normSq_nonneg z)))]

theorem centralState_norm (D : ℕ) (f : ℕ → ℂ) (z : ℂ) :
    vecNormSq (centralState D f z) = 1 := by
  unfold vecNormSq innerVec
  simp only [Complex.re_sum, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, centralState_occupation, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (lt_of_lt_of_le zero_lt_one
    (centralPartition_ge_one _ _ (Complex.normSq_nonneg z))))

theorem centralState_in_kernel (D : ℕ) (f : ℕ → ℂ) (z : ℂ)
    (hf : ∀ r < D, f r ≠ 0) :
    (centralComparison D f z).mulVec (centralState D f z) = 0 := by
  apply (centralComparison_kernel f z hf _).2
  refine ⟨(Real.sqrt (centralPartition D f (Complex.normSq z)) : ℂ)⁻¹, fun r => ?_⟩
  simp [centralState, div_eq_mul_inv, mul_comm]

/-- The exact terminal energy of the normalized recurrence vector. -/
theorem central_terminal_energy (D : ℕ) (f : ℕ → ℂ) (z : ℂ) (v : ℝ)
    (hf : ∀ r < D, f r ≠ 0) :
    rayleigh (centralPhysical D f z v) (centralState D f z) =
      (v + Complex.normSq z) * ((Complex.normSq z ^ D / centralProduct f D) /
        centralPartition D f (Complex.normSq z)) := by
  rw [centralPhysical_rayleigh, centralState_occupation]
  have hzero : rayleigh (centralComparison D f z) (centralState D f z) = 0 := by
    simp [rayleigh, centralState_in_kernel D f z hf, innerVec]
  rw [hzero, zero_add]
  rfl

/-- In particular, if the squared drive is bounded by A τ², the terminal
energy is bounded by a constant times τ^(2D). -/
theorem central_terminal_bound (D : ℕ) (f : ℕ → ℂ) (z : ℂ) (v A τ : ℝ)
    (hf : ∀ r < D, f r ≠ 0) (hv : 0 ≤ v) (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (hz : Complex.normSq z ≤ A * τ ^ 2) :
    rayleigh (centralPhysical D f z v) (centralState D f z) ≤
      ((v + A) * A ^ D / centralProduct f D) * τ ^ (2 * D) := by
  rw [central_terminal_energy D f z v hf]
  have hz0 := Complex.normSq_nonneg z
  have hpart := centralPartition_ge_one D f hz0
  have hc : 0 ≤ centralProduct f D := Finset.prod_nonneg fun q _ => Complex.normSq_nonneg (f q)
  have hτsq : τ ^ 2 ≤ 1 := by nlinarith
  have hzA : Complex.normSq z ≤ A := hz.trans (by nlinarith [mul_nonneg hA (sub_nonneg.mpr hτsq)])
  have hpow : Complex.normSq z ^ D ≤ (A * τ ^ 2) ^ D := pow_le_pow_left₀ hz0 hz _
  have hprob : (Complex.normSq z ^ D / centralProduct f D) /
      centralPartition D f (Complex.normSq z) ≤ (A * τ ^ 2) ^ D / centralProduct f D :=
    (div_le_self (div_nonneg (pow_nonneg hz0 _) hc) hpart).trans
      (div_le_div_of_nonneg_right hpow hc)
  calc
    _ ≤ (v + A) * ((A * τ ^ 2) ^ D / centralProduct f D) :=
      mul_le_mul (add_le_add (le_refl v) hzA) hprob (by positivity) (add_nonneg hv hA)
    _ = _ := by rw [mul_pow, pow_mul]; ring

/-- The corrected response matrix from Section 5.4. The coefficients in
terminalCorrection are the fixed ratios of ladder products and hyperplane coefficients. -/
def centralReadout {D : ℕ} (f : ℕ → ℂ) (address terminalCorrection : Fin D → ℝ)
    (h : ℝ) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun j r =>
    (address j ^ (r : ℕ) - terminalCorrection r * h ^ (D - (r : ℕ)) * address j ^ D) /
      centralPartition D f (h * address j)

/-- For sufficiently small positive h, every target table has a unique readout
coefficient vector. This uses the continuity of the determinant at the Vandermonde limit. -/
theorem centralReadout_synthesis {D : ℕ} (f : ℕ → ℂ)
    (address terminalCorrection : Fin D → ℝ) (ha : Function.Injective address) :
    ∃ h₀ > (0 : ℝ), ∀ h ∈ Set.Ioo 0 h₀, ∀ g : Fin D → ℝ,
      ∃! u, (centralReadout f address terminalCorrection h).mulVec u = g := by
  have hzero : centralReadout f address terminalCorrection 0 = Matrix.vandermonde address := by
    ext j r
    have hr : D - (r : ℕ) ≠ 0 := by omega
    simp [centralReadout, centralPartition_zero, Matrix.vandermonde, zero_pow hr]
  have hcont : ContinuousAt (centralReadout f address terminalCorrection) 0 := by
    apply continuousAt_pi.2
    intro j
    apply continuousAt_pi.2
    intro r
    have hnum : Continuous (fun h : ℝ =>
        address j ^ (r : ℕ) - terminalCorrection r * h ^ (D - (r : ℕ)) * address j ^ D) := by
      fun_prop
    have hden : Continuous (fun h : ℝ => centralPartition D f (h * address j)) := by
      simp only [centralPartition]
      exact continuous_finsetSum _ (fun k _ => by fun_prop)
    have hden0 : centralPartition D f (0 * address j) ≠ 0 := by
      rw [zero_mul, centralPartition_zero]
      exact one_ne_zero
    exact hnum.continuousAt.div hden.continuousAt hden0
  have hdetContinuous : Continuous (Matrix.det : Matrix (Fin D) (Fin D) ℝ → ℝ) :=
    continuous_id.matrix_det
  have hdet : ContinuousAt (fun h => (centralReadout f address terminalCorrection h).det) 0 :=
    hdetContinuous.continuousAt.comp hcont
  have hne : (centralReadout f address terminalCorrection 0).det ≠ 0 := by
    rw [hzero, Matrix.det_vandermonde_ne_zero_iff]
    exact ha
  have hnear : ∀ᶠ h in 𝓝 (0 : ℝ), (centralReadout f address terminalCorrection h).det ≠ 0 :=
    hdet.eventually_ne hne
  obtain ⟨h₀, hh₀, hnear⟩ := Metric.eventually_nhds_iff.1 hnear
  refine ⟨h₀, hh₀, fun h hh g => ?_⟩
  let A := centralReadout f address terminalCorrection h
  have hA : IsUnit A.det :=
    isUnit_iff_ne_zero.mpr (hnear (by simpa [Real.dist_eq, abs_of_pos hh.1] using hh.2))
  refine ⟨A⁻¹.mulVec g, ?_, ?_⟩
  · change A.mulVec (A⁻¹.mulVec g) = g
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hA, Matrix.one_mulVec]
  · intro u hu
    change A.mulVec u = g at hu
    rw [← hu, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hA, Matrix.one_mulVec]

/-- Expected value of a rescaled diagonal control E_r. This is the matrix entry
of the interpolation problem, including the contribution at the top rung. -/
theorem centralReadout_entry {D : ℕ} (f : ℕ → ℂ) (hf : ∀ q < D, f q ≠ 0)
    {h : ℝ} (hh : h ≠ 0) (address ratio : Fin D → ℝ) (j r : Fin D)
    (z : ℂ) (hz : Complex.normSq z = h * address j) :
    centralProduct f r / h ^ (r : ℕ) *
      (Complex.normSq (centralState D f z r.castSucc) -
        ratio r * Complex.normSq (centralState D f z (Fin.last D))) =
      centralReadout f address (fun k => ratio k * centralProduct f k / centralProduct f D)
        h j r := by
  have hcr := centralProduct_pos (f := f) (D := (r : ℕ)) (fun q hq => hf q (hq.trans r.isLt))
  have hcD := centralProduct_pos hf
  have hpart : 0 < centralPartition D f (h * address j) := by
    rw [← hz]
    exact zero_lt_one.trans_le (centralPartition_ge_one _ _ (Complex.normSq_nonneg z))
  have hsplit : h ^ D = h ^ (r : ℕ) * h ^ (D - (r : ℕ)) := by
    rw [← pow_add, Nat.add_sub_of_le r.isLt.le]
  simp only [centralState_occupation, Fin.val_castSucc, Fin.val_last, hz, centralReadout,
    Matrix.of_apply, mul_pow]
  rw [hsplit]
  field_simp [hh, hcr.ne', hcD.ne', hpart.ne']

/-- Expected diagonal table evaluated in the normalized recurrence states. -/
def centralExpectedTable {D : ℕ} (f : ℕ → ℂ) (ratio : Fin D → ℝ)
    (z : Fin D → ℂ) (h : ℝ) (u : Fin D → ℝ) (j : Fin D) : ℝ :=
  ∑ r : Fin D, (centralProduct f r / h ^ (r : ℕ) *
    (Complex.normSq (centralState D f (z j) r.castSucc) -
      ratio r * Complex.normSq (centralState D f (z j) (Fin.last D)))) * u r

theorem centralExpectedTable_synthesis {D : ℕ} (f : ℕ → ℂ) (hf : ∀ q < D, f q ≠ 0)
    (address ratio : Fin D → ℝ) (ha : Function.Injective address) :
    ∃ h₀ > (0 : ℝ), ∀ h ∈ Set.Ioo 0 h₀, ∀ z : Fin D → ℂ,
      (∀ j, Complex.normSq (z j) = h * address j) → ∀ g : Fin D → ℝ,
        ∃! u, centralExpectedTable f ratio z h u = g := by
  let correction (k : Fin D) := ratio k * centralProduct f k / centralProduct f D
  obtain ⟨h₀, hh₀, hsolve⟩ := centralReadout_synthesis f address correction ha
  refine ⟨h₀, hh₀, fun h hh z hz g => ?_⟩
  have heq (u : Fin D → ℝ) :
      centralExpectedTable f ratio z h u = (centralReadout f address correction h).mulVec u := by
    funext j
    unfold centralExpectedTable Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [centralReadout_entry f hf hh.1.ne' address ratio j r (z j) (hz j)]
  simp_rw [heq]
  exact hsolve h hh g

/-- The AI-12 mediator uses unit weights at its ends and square weights in its interior. -/
def centralWeight (D : ℕ) (j : Fin D) : ℝ :=
  if j.val = 0 ∨ j.val + 1 = D then 1 else ((4 * D + j.val + 1 : ℕ) : ℝ) ^ 2

theorem centralWeight_pos (D : ℕ) (j : Fin D) : 0 < centralWeight D j := by
  unfold centralWeight
  split_ifs <;> positivity

/-- In the occupation basis the lowering operator has coefficients
b_r / sqrt(e_r e_(r+1)), with b_r obtained by deleting the first weight. -/
def centralLadder (D r : ℕ) : ℂ :=
  let w := List.ofFn (centralWeight D)
  let b := listElemSymm w.tail (r : ℤ)
  let e := listElemSymm w (r : ℤ)
  let eNext := listElemSymm w ((r : ℤ) + 1)
  (b / Real.sqrt (e * eNext) : ℝ)

theorem centralLadder_ne_zero {D r : ℕ} (hr : r < D) : centralLadder D r ≠ 0 := by
  let w := List.ofFn (centralWeight D)
  have hw : ∀ x ∈ w, 0 < x := by
    intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact centralWeight_pos D j
  have hlen : w.length = D := by simp [w]
  have htail : w.tail.length = D - 1 := by rw [List.length_tail, hlen]
  have hb : 0 < listElemSymm w.tail (r : ℤ) :=
    listElemSymm_pos _ (fun x hx => hw x (List.tail_subset _ hx)) _ (by omega) (by omega)
  have he : 0 < listElemSymm w (r : ℤ) :=
    listElemSymm_pos _ hw _ (by omega) (by omega)
  have heNext : 0 < listElemSymm w ((r : ℤ) + 1) :=
    listElemSymm_pos _ hw _ (by omega) (by omega)
  exact Complex.ofReal_ne_zero.mpr
    (div_pos hb (Real.sqrt_pos.mpr (mul_pos he heNext))).ne'

/-- The one-dimensional recurrence kernel at the mediator length used in AI-12. -/
theorem centralComparison_4096_kernel (z : ℂ) (ψ : Fin 4097 → ℂ) :
    (centralComparison 4096 (centralLadder 4096) z).mulVec ψ = 0 ↔
      ∃ c : ℂ, ∀ r, ψ r = c * centralAmplitude (centralLadder 4096) z r :=
  centralComparison_kernel _ z (fun _ hr => centralLadder_ne_zero hr) ψ

end
end QMA1D
