import QMA1D.ExactDyadicScales

/-! Polynomial magnitude bounds for the positive scale calculations in the reductions. -/

namespace QMA1D

section

variable {ι : Type*} {X : ι → ℚ}

/-- Bound a positive scale and its reciprocal by a common power of the input parameter. -/
def PositiveScaleGrowth (X f : ι → ℚ) : Prop :=
  ∃ (C : ℚ) (k : ℕ), 0<C ∧ ∀ i, 0<f i ∧ f i≤C*X i^k ∧ 1/f i≤C*X i^k

theorem PositiveScaleGrowth.constant {c : ℚ} (hc : 0<c) :
    PositiveScaleGrowth X (fun _ => c) := by
  refine ⟨c+1/c,0,by positivity,?_⟩
  intro i
  simp only [pow_zero,mul_one]
  exact ⟨hc,le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left hc.le⟩

theorem PositiveScaleGrowth.reciprocal {f : ι → ℚ} (h : PositiveScaleGrowth X f) :
    PositiveScaleGrowth X (fun i => 1/f i) := by
  obtain ⟨C,k,hC,h⟩ := h
  refine ⟨C,k,hC,fun i => ?_⟩
  obtain ⟨hf,hu,hl⟩ := h i
  exact ⟨one_div_pos.mpr hf,hl,by rw [one_div_div,div_one]; exact hu⟩

theorem PositiveScaleGrowth.mul {f g : ι → ℚ} (h₁ : PositiveScaleGrowth X f)
    (h₂ : PositiveScaleGrowth X g) : PositiveScaleGrowth X (fun i => f i*g i) := by
  obtain ⟨C,k,hC,hf⟩ := h₁
  obtain ⟨D,l,hD,hg⟩ := h₂
  refine ⟨C*D,k+l,mul_pos hC hD,fun i => ?_⟩
  obtain ⟨hf₀,hfu,hfl⟩ := hf i
  obtain ⟨hg₀,hgu,hgl⟩ := hg i
  refine ⟨mul_pos hf₀ hg₀,?_,?_⟩
  · exact (mul_le_mul hfu hgu hg₀.le (hf₀.le.trans hfu)).trans_eq (by rw [pow_add]; ring)
  · rw [← one_div_mul_one_div]
    exact (mul_le_mul hfl hgl (by positivity) ((one_div_pos.mpr hf₀).le.trans hfl)).trans_eq
      (by rw [pow_add]; ring)

theorem PositiveScaleGrowth.div {f g : ι → ℚ} (h₁ : PositiveScaleGrowth X f)
    (h₂ : PositiveScaleGrowth X g) : PositiveScaleGrowth X (fun i => f i/g i) := by
  simpa only [one_div,div_eq_mul_inv,one_mul] using h₁.mul h₂.reciprocal

theorem PositiveScaleGrowth.pow {f : ι → ℚ} (h : PositiveScaleGrowth X f) (k : ℕ) :
    PositiveScaleGrowth X (fun i => f i^k) := by
  induction k with
  | zero => simpa only [pow_zero] using constant (X := X) (c := 1) zero_lt_one
  | succ k ih => simpa only [pow_succ] using ih.mul h

private theorem scaleGrowth_promote (hX : ∀ i, 1≤X i) {C : ℚ} (hC : 0≤C)
    {k l : ℕ} (hkl : k≤l) (i : ι) :
    C*X i^k≤C*X i^l := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (hX i) hkl) hC

theorem PositiveScaleGrowth.add (hX : ∀ i, 1≤X i) {f g : ι → ℚ} (h₁ : PositiveScaleGrowth X f)
    (h₂ : PositiveScaleGrowth X g) : PositiveScaleGrowth X (fun i => f i+g i) := by
  obtain ⟨C,k,hC,hf⟩ := h₁
  obtain ⟨D,l,hD,hg⟩ := h₂
  refine ⟨C+D,max k l,add_pos hC hD,fun i => ?_⟩
  obtain ⟨hf₀,hfu,hfl⟩ := hf i
  obtain ⟨hg₀,hgu,hgl⟩ := hg i
  have hc := scaleGrowth_promote hX hC.le (le_max_left k l) i
  have hd := scaleGrowth_promote hX hD.le (le_max_right k l) i
  refine ⟨add_pos hf₀ hg₀,?_,?_⟩
  · rw [add_mul]
    exact add_le_add (hfu.trans hc) (hgu.trans hd)
  · refine (one_div_le_one_div_of_le hf₀ (le_add_of_nonneg_right hg₀.le)).trans
      (hfl.trans (hc.trans ?_))
    rw [add_mul]
    exact le_add_of_nonneg_right (mul_nonneg hD.le (pow_nonneg (zero_le_one.trans (hX i)) _))

theorem PositiveScaleGrowth.maximum (hX : ∀ i, 1≤X i) {f g : ι → ℚ} (h₁ : PositiveScaleGrowth X f)
    (h₂ : PositiveScaleGrowth X g) : PositiveScaleGrowth X (fun i => max (f i) (g i)) := by
  obtain ⟨C,k,hC,hf⟩ := h₁
  obtain ⟨D,l,hD,hg⟩ := h₂
  refine ⟨max C D,max k l,hC.trans_le (le_max_left _ _),fun i => ?_⟩
  obtain ⟨hf₀,hfu,hfl⟩ := hf i
  obtain ⟨hg₀,hgu,hgl⟩ := hg i
  have hXi : 0≤X i ^ max k l := pow_nonneg (zero_le_one.trans (hX i)) _
  have hc := (scaleGrowth_promote hX hC.le (le_max_left k l) i).trans
    (mul_le_mul_of_nonneg_right (le_max_left C D) hXi)
  have hd := (scaleGrowth_promote hX hD.le (le_max_right k l) i).trans
    (mul_le_mul_of_nonneg_right (le_max_right C D) hXi)
  exact ⟨hf₀.trans_le (le_max_left _ _),max_le (hfu.trans hc) (hgu.trans hd),
    (one_div_le_one_div_of_le hf₀ (le_max_left _ _)).trans (hfl.trans hc)⟩

theorem PositiveScaleGrowth.floorDyadic (hX : ∀ i, 1≤X i) {f : ι → ℚ}
    (h : PositiveScaleGrowth X f) : PositiveScaleGrowth X (fun i => floorDyadicScale (f i)) := by
  obtain ⟨C,k,hC,hf⟩ := h
  refine ⟨1+2*C,k,by positivity,fun i => ?_⟩
  obtain ⟨hf₀,hfu,hfl⟩ := hf i
  have hXi : 1≤X i^k := one_le_pow₀ (hX i)
  have hOne : 1≤(1+2*C)*X i^k := one_le_mul_of_one_le_of_one_le (by linarith) hXi
  have hScale : 0<floorDyadicScale (f i) ∧ floorDyadicScale (f i)≤1 := by
    unfold floorDyadicScale
    exact ⟨pow_pos (by norm_num) _,pow_le_one₀ (by norm_num) (by norm_num)⟩
  refine ⟨hScale.1,hScale.2.trans hOne,?_⟩
  by_cases hi : f i≤1
  · have hh := (floorDyadicScale_spec hf₀ hi).1
    calc
      _ ≤ 1/(f i/2) := one_div_le_one_div_of_le (by positivity) hh.le
      _ = 2*(1/f i) := by ring
      _ ≤ 2*(C*X i^k) := mul_le_mul_of_nonneg_left hfl (by norm_num)
      _ ≤ _ := by nlinarith only [hXi]
  · have hh : ceilDyadicExponent (1/f i)=0 := by
      unfold ceilDyadicExponent
      rw [if_pos (div_le_one_of_le₀ (le_of_not_ge hi) hf₀.le)]
    simpa only [floorDyadicScale,hh,pow_zero,div_one] using hOne

theorem PositiveScaleGrowth.ceilNat (hX : ∀ i, 1≤X i) {f : ι → ℚ}
    (h : PositiveScaleGrowth X f) : PositiveScaleGrowth X (fun i => (⌈f i⌉₊ : ℚ)) := by
  obtain ⟨C,k,hC,hf⟩ := h
  refine ⟨C+1,k,by positivity,fun i => ?_⟩
  obtain ⟨hf₀,hfu,hfl⟩ := hf i
  have hc : 0<(⌈f i⌉₊ : ℚ) := hf₀.trans_le (Nat.le_ceil _)
  have hc₁ : 1≤(⌈f i⌉₊ : ℚ) := by
    exact_mod_cast (show 1≤⌈f i⌉₊ from Nat.cast_pos.mp hc)
  have hXi : 1≤X i^k := one_le_pow₀ (hX i)
  have hCap : 1≤(C+1)*X i^k := one_le_mul_of_one_le_of_one_le (by linarith) hXi
  refine ⟨hc,?_,(div_le_one_of_le₀ hc₁ hc.le).trans hCap⟩
  exact (Nat.ceil_lt_add_one hf₀.le).le.trans (by nlinarith only [hfu,hXi])

theorem PositiveScaleGrowth.ceilPowerTwo (hX : ∀ i, 1≤X i) {f : ι → ℚ}
    (h : PositiveScaleGrowth X f) : PositiveScaleGrowth X (fun i => (2 : ℚ)^ceilDyadicExponent (f i)) := by
  obtain ⟨C,k,hC,hf⟩ := h
  refine ⟨1+2*C,k,by positivity,fun i => ?_⟩
  obtain ⟨hf₀,hfu,hfl⟩ := hf i
  have hP : (1 : ℚ)≤(2 : ℚ)^ceilDyadicExponent (f i) := one_le_pow₀ (by norm_num)
  have hXi : 1≤X i^k := one_le_pow₀ (hX i)
  have hOne : 1≤(1+2*C)*X i^k := one_le_mul_of_one_le_of_one_le (by linarith) hXi
  refine ⟨zero_lt_one.trans_le hP,?_,(div_le_one_of_le₀ hP (by positivity)).trans hOne⟩
  by_cases hi : 1≤f i
  · exact (ceilDyadicExponent_spec hi).2.le.trans ((mul_le_mul_of_nonneg_left hfu (by norm_num)).trans
      (by nlinarith only [hXi]))
  · simpa only [ceilDyadicExponent,if_pos (le_of_not_ge hi),pow_zero] using hOne

end
end QMA1D
