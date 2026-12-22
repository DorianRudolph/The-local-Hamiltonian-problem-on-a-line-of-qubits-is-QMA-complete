import QMA1D.RationalSquareRoot
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Rational evaluation with an exponentially decreasing absolute error. -/

namespace QMA1D

noncomputable section

def RationalConvergence (q : ℕ → ℚ) (x : ℝ) : Prop :=
  ∃ (C : ℝ) (p₀ : ℕ), 0<C ∧ ∀ p, p₀≤p → |(q p : ℝ)-x|≤C/(2 : ℝ)^p

theorem RationalConvergence.constant (q : ℚ) : RationalConvergence (fun _ => q) (q : ℝ) :=
  ⟨1,0,zero_lt_one,fun p _ => by rw [sub_self,abs_zero]; positivity⟩

theorem RationalConvergence.neg {f : ℕ → ℚ} {x : ℝ} (h : RationalConvergence f x) :
    RationalConvergence (fun p => -f p) (-x) := by
  obtain ⟨C,p₀,hC,h⟩ := h
  exact ⟨C,p₀,hC,fun p hp => by simpa only [Rat.cast_neg,neg_sub_neg,abs_sub_comm] using h p hp⟩

theorem RationalConvergence.add {f g : ℕ → ℚ} {x y : ℝ} (hf : RationalConvergence f x)
    (hg : RationalConvergence g y) : RationalConvergence (fun p => f p+g p) (x+y) := by
  obtain ⟨C,p₀,hC,hf⟩ := hf
  obtain ⟨D,p₁,hD,hg⟩ := hg
  refine ⟨C+D,max p₀ p₁,add_pos hC hD,fun p hp => ?_⟩
  rw [Rat.cast_add,show (f p : ℝ)+(g p : ℝ)-(x+y)=((f p : ℝ)-x)+((g p : ℝ)-y) by ring,add_div]
  exact (abs_add_le ..).trans (add_le_add (hf p ((le_max_left _ _).trans hp)) (hg p ((le_max_right _ _).trans hp)))

theorem RationalConvergence.sub {f g : ℕ → ℚ} {x y : ℝ} (hf : RationalConvergence f x)
    (hg : RationalConvergence g y) : RationalConvergence (fun p => f p-g p) (x-y) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem RationalConvergence.mul {f g : ℕ → ℚ} {x y : ℝ} (hf : RationalConvergence f x)
    (hg : RationalConvergence g y) : RationalConvergence (fun p => f p*g p) (x*y) := by
  obtain ⟨C,p₀,hC,hf⟩ := hf
  obtain ⟨D,p₁,hD,hg⟩ := hg
  refine ⟨1+(|x|+C)*D+C*|y|,max p₀ p₁,by positivity,?_⟩
  intro p hp
  have hx := hf p ((le_max_left _ _).trans hp)
  have hy := hg p ((le_max_right _ _).trans hp)
  have hF : |(f p : ℝ)|≤|x|+C := by
    have hh := abs_add_le x ((f p : ℝ)-x)
    rw [show x+((f p : ℝ)-x)=(f p : ℝ) by ring] at hh
    exact hh.trans (add_le_add le_rfl
      (hx.trans (div_le_self hC.le (one_le_pow₀ (by norm_num)))))
  rw [Rat.cast_mul,show (f p : ℝ)*(g p : ℝ)-x*y=
    (f p : ℝ)*((g p : ℝ)-y)+((f p : ℝ)-x)*y by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  calc
    _ ≤ (|x|+C)*(D/(2 : ℝ)^p)+(C/(2 : ℝ)^p)*|y| :=
      add_le_add (mul_le_mul hF hy (abs_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_right hx (abs_nonneg _))
    _ = ((|x|+C)*D+C*|y|)/(2 : ℝ)^p := by ring
    _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (pow_nonneg (by norm_num) _)

theorem RationalConvergence.square {f : ℕ → ℚ} {x : ℝ} (h : RationalConvergence f x) :
    RationalConvergence (fun p => f p^2) (x^2) := by
  simpa only [pow_two] using h.mul h

theorem RationalConvergence.inv {f : ℕ → ℚ} {x : ℝ} (h : RationalConvergence f x) (hx : x≠0) :
    RationalConvergence (fun p => (f p)⁻¹) x⁻¹ := by
  obtain ⟨C,p₀,hC,h⟩ := h
  obtain ⟨p₁,hp₁⟩ := pow_unbounded_of_one_lt (2*C/|x|) (by norm_num : (1 : ℝ)<2)
  have hx₀ : 0 < |x| := abs_pos.mpr hx
  refine ⟨2*C/|x|^2,max p₀ p₁,by positivity,?_⟩
  intro p hp
  have hP : (2*C/|x|)≤(2 : ℝ)^p :=
    hp₁.le.trans (pow_le_pow_right₀ (by norm_num) ((le_max_right _ _).trans hp))
  have hSmall : C/(2 : ℝ)^p≤|x|/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := (div_le_iff₀ hx₀).mp hP
    nlinarith only [hh]
  have hDiff := h p ((le_max_left _ _).trans hp)
  have hLower : |x|/2≤|(f p : ℝ)| := by
    have hTri := abs_add_le (x-(f p : ℝ)) (f p : ℝ)
    rw [sub_add_cancel,abs_sub_comm] at hTri
    linarith only [hTri,hDiff.trans hSmall]
  have hf₀ : (f p : ℝ)≠0 := abs_pos.mp ((half_pos hx₀).trans_le hLower)
  rw [Rat.cast_inv,inv_sub_inv hf₀ hx,abs_div,abs_mul,abs_sub_comm x (f p : ℝ)]
  calc
    _ ≤ (C/(2 : ℝ)^p)/(|(f p : ℝ)| * |x|) := div_le_div_of_nonneg_right hDiff (by positivity)
    _ ≤ (C/(2 : ℝ)^p)/((|x|/2) * |x|) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul_of_nonneg_right hLower hx₀.le)
    _ = _ := by field_simp [hx₀.ne'] <;> ring

private theorem abs_max_zero_sub_le {x y : ℝ} (hy : 0≤y) : |max 0 x-y|≤|x-y| := by
  by_cases hx : 0≤x
  · rw [max_eq_right hx]
  · rw [max_eq_left (le_of_not_ge hx),zero_sub,abs_neg,abs_of_nonneg hy,abs_of_nonpos (by linarith)]
    linarith

theorem RationalConvergence.sqrt {f : ℕ → ℚ} {x : ℝ} (h : RationalConvergence f x) (hx : 0<x) :
    RationalConvergence (fun p => rationalSqrtDyadic (max 0 (f p)) p) (Real.sqrt x) := by
  obtain ⟨C,p₀,hC,h⟩ := h
  have hs : 0<Real.sqrt x := Real.sqrt_pos.mpr hx
  refine ⟨1+C/Real.sqrt x,p₀,by positivity,?_⟩
  intro p hp
  let z := max 0 (f p)
  have hz : 0≤z := le_max_left _ _
  have hzR : 0≤(z : ℝ) := Rat.cast_nonneg.mpr hz
  have hZ : |(z : ℝ)-x|≤C/(2 : ℝ)^p := by
    have he : (z : ℝ)=max 0 ((f p : ℚ) : ℝ) := by simp only [z,Rat.cast_max,Rat.cast_zero]
    rw [he]
    exact (abs_max_zero_sub_le hx.le).trans (h p hp)
  have hS : |Real.sqrt (z : ℝ)-Real.sqrt x|≤(C/(2 : ℝ)^p)/Real.sqrt x := by
    apply (le_div_iff₀ hs).mpr
    have he : |Real.sqrt (z : ℝ)-Real.sqrt x| * (Real.sqrt (z : ℝ)+Real.sqrt x) = |(z : ℝ)-x| := by
      rw [← abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) hs.le),← abs_mul]
      have hDiff : (Real.sqrt (z : ℝ)-Real.sqrt x)*(Real.sqrt (z : ℝ)+Real.sqrt x)=(z : ℝ)-x := by
        nlinarith only [Real.sq_sqrt hzR,Real.sq_sqrt hx.le]
      rw [hDiff]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Real.sqrt_nonneg _)) (abs_nonneg _)).trans (he.trans_le hZ)
  change |(rationalSqrtDyadic z p : ℝ)-Real.sqrt x|≤_
  rw [show (rationalSqrtDyadic z p : ℝ)-Real.sqrt x=
    ((rationalSqrtDyadic z p : ℝ)-Real.sqrt (z : ℝ))+(Real.sqrt (z : ℝ)-Real.sqrt x) by ring]
  refine (abs_add_le ..).trans ((add_le_add (rationalSqrtDyadic_error hz p).le hS).trans_eq ?_)
  ring

end
end QMA1D
