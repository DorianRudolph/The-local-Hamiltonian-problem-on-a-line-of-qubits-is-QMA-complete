import QMA1D.RationalArithmeticBits
import QMA1D.DyadicBitBounds
import QMA1D.ExactDyadicScales

/-! Binary operand lengths for the exact scalings, floors, and precision counters in both reductions. -/

namespace QMA1D

theorem ratFitsBits_intCast (k : ℤ) {b : ℕ} (h : k.natAbs<2^b) (hb : 0<b) :
    RatFitsBits b (k : ℚ) := by
  refine ⟨by simpa only [Rat.num_intCast] using h,?_⟩
  rw [Rat.den_intCast]
  exact one_lt_pow₀ (by decide) hb.ne'

theorem ratFitsBits_natCast (k : ℕ) {b : ℕ} (h : k<2^b) (hb : 0<b) :
    RatFitsBits b (k : ℚ) := by
  exact_mod_cast ratFitsBits_intCast (k : ℤ) (by simpa only [Int.natAbs_natCast] using h) hb

theorem ratFitsBits_pos {x : ℚ} {b : ℕ} (h : RatFitsBits b x) : 0<b := by
  by_contra! hle
  have hb : b=0 := by omega
  have hh := h.2
  rw [hb,pow_zero] at hh
  exact (not_lt_of_ge x.den_pos) hh

theorem ratFitsBits_abs {x : ℚ} {b : ℕ} (h : RatFitsBits b x) : RatFitsBits b |x| := by
  by_cases hx : 0≤x
  · rwa [abs_of_nonneg hx]
  · rw [abs_of_neg (lt_of_not_ge hx)]
    exact ratFitsBits_neg h

theorem ratFitsBits_pow {x : ℚ} {b : ℕ} (h : RatFitsBits b x) (k : ℕ) :
    RatFitsBits (1+k*b) (x^k) := by
  induction k with
  | zero => simp only [zero_mul,add_zero,pow_zero]; unfold RatFitsBits; decide
  | succ k ih =>
    rw [pow_succ,Nat.succ_mul,← add_assoc]
    exact ratFitsBits_mul ih h

theorem ratFitsBits_floor {x : ℚ} {b : ℕ} (h : RatFitsBits b x) : RatFitsBits b (⌊x⌋ : ℚ) := by
  apply ratFitsBits_intCast _ _ (ratFitsBits_pos h)
  rw [Rat.floor_def']
  exact (Int.natAbs_ediv_le_natAbs _ _).trans_lt h.1

theorem ratFitsBits_two_pow (p : ℕ) : RatFitsBits (p+1) ((2 : ℚ)^p) := by
  rw [← (Nat.cast_ofNat (R := ℚ) : ((2 : ℕ) : ℚ)=2), ← Nat.cast_pow]
  exact ratFitsBits_natCast _ (by rw [pow_succ]; have h : 0<(2 : ℕ)^p := Nat.pow_pos (by decide); omega) (by omega)

theorem ratFitsBits_roundDyadic {x : ℚ} {b : ℕ} (h : RatFitsBits b x) (p : ℕ) :
    RatFitsBits (b+2*p+2) (roundDyadicRat p x) := by
  unfold roundDyadicRat
  have hP := ratFitsBits_two_pow p
  have he := ratFitsBits_div (ratFitsBits_floor (ratFitsBits_mul hP h)) hP (by positivity)
  exact ratFitsBits_mono (by omega) he

theorem sufficientDyadicBits_le_of_fitsBits (L : ℕ) {x : ℚ} {b : ℕ} (h : RatFitsBits b x) :
    sufficientDyadicBits L x≤L+b := by
  have hD : x.den.log2<b := (Nat.log2_lt x.den_ne_zero).mpr h.2
  unfold sufficientDyadicBits
  omega

theorem ceilDyadicExponent_reciprocal_le {x : ℚ} {b : ℕ} (h : RatFitsBits b x) (hx : 0<x) :
    ceilDyadicExponent (1/x)≤b := by
  apply ceilDyadicExponent_minimal
  have hd : (0 : ℚ)<x.den := Nat.cast_pos.mpr x.den_pos
  have hn : (0 : ℤ)<x.num := by
    have hh := hx
    rw [← Rat.num_div_den x] at hh
    exact_mod_cast (div_pos_iff_of_pos_right hd).mp hh
  have hn₁ : (1 : ℚ)≤x.num := by exact_mod_cast (show (1 : ℤ)≤x.num by omega)
  calc
    _ = (x.den : ℚ)/(x.num : ℚ) := by
      conv_lhs => rw [← Rat.num_div_den x]
      rw [one_div_div]
    _ ≤ (x.den : ℚ) := div_le_self hd.le hn₁
    _ ≤ _ := by exact_mod_cast h.2.le

theorem ratFitsBits_floorDyadicScale {x : ℚ} {b : ℕ} (h : RatFitsBits b x) (hx : 0<x) :
    RatFitsBits (b+1) (floorDyadicScale x) := by
  let k := ceilDyadicExponent (1/x)
  change RatFitsBits (b+1) ((1/2 : ℚ)^k)
  rw [one_div_pow,one_div]
  exact ratFitsBits_mono (Nat.succ_le_succ (ceilDyadicExponent_reciprocal_le h hx))
    (ratFitsBits_inv (ratFitsBits_two_pow k) (by positivity))

theorem ratFitsBits_dyadicUnit {p : ℕ} {x : ℚ} (h : |x|≤1) (hx : ∃ z : ℤ, x=(z : ℚ)/2^p) :
    RatFitsBits (p+1) x := by
  obtain ⟨z,hz⟩ := hx
  let d : ℤ := 2^p
  have hd : d≠0 := by dsimp only [d]; positivity
  have hd' : d.natAbs=(2 : ℕ)^p := by simp [d]
  have ha : x=Rat.divInt z d := by
    rw [Rat.divInt_eq_div,Int.cast_pow,Int.cast_ofNat]
    exact hz
  have hNum : z.natAbs≤2^p := by
    rw [hz,abs_div,abs_of_nonneg (by positivity : 0≤(2 : ℚ)^p)] at h
    have hZ := (div_le_iff₀ (by positivity : 0<(2 : ℚ)^p)).mp h
    rw [one_mul,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast,← Nat.cast_ofNat (R := ℚ),← Nat.cast_pow] at hZ
    exact Nat.cast_le.mp hZ
  have hPow : (2 : ℕ)^p<2^(p+1) := by
    rw [pow_succ]
    have h : 0<(2 : ℕ)^p := by positivity
    omega
  have hDen : x.den≤2^p := by
    rw [ha]
    have hD := Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd z d) hd
    simpa only [Int.natAbs_natCast,hd'] using hD
  refine ⟨?_,hDen.trans_lt hPow⟩
  by_cases hz₀ : z=0
  · simp [hz,hz₀]
  · rw [ha]
    exact (Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd z hd) hz₀).trans_lt (hNum.trans_lt hPow)

theorem ratFitsBits_natCeil {x : ℚ} {b : ℕ} (h : RatFitsBits b x) :
    RatFitsBits b (⌈x⌉₊ : ℚ) := by
  apply ratFitsBits_natCast _ _ (ratFitsBits_pos h)
  refine (Nat.ceil_le.mpr ?_).trans_lt h.1
  have hd : (1 : ℚ)≤x.den := Nat.cast_le.mpr x.den_pos
  have hn : (x.num : ℚ)≤(x.num.natAbs : ℚ) := by
    have h : x.num≤(x.num.natAbs : ℤ) := by rw [← Int.abs_eq_natAbs]; exact le_abs_self _
    simpa only [Int.cast_natCast] using (Int.cast_le (R := ℚ)).mpr h
  calc
    x = (x.num : ℚ)/x.den := (Rat.num_div_den x).symm
    _ ≤ (x.num.natAbs : ℚ)/x.den := div_le_div_of_nonneg_right hn (zero_le_one.trans hd)
    _ ≤ (x.num.natAbs : ℚ) := div_le_self (Nat.cast_nonneg _) hd

theorem ceilDyadicExponent_le_of_fitsBits {x : ℚ} {b : ℕ} (h : RatFitsBits b x) :
    ceilDyadicExponent x≤b := by
  apply ceilDyadicExponent_minimal
  rw [← Nat.cast_ofNat (R := ℚ),← Nat.cast_pow]
  apply (Nat.ceil_le.mp _)
  exact (ratFitsBits_natCeil h).1.le

/-- A family whose reduced numerator and denominator lengths are linear in the input bit budget. -/
def LinearRatBits {ι : Type*} (size : ι → ℕ) (f : ι → ℚ) : Prop :=
  ∃ K : ℕ, ∀ i, RatFitsBits (K*(size i+1)) (f i)

namespace LinearRatBits

variable {ι : Type*} {size : ι → ℕ} {f g : ι → ℚ}

theorem constant (q : ℚ) : LinearRatBits size (fun _ => q) := by
  let k := max (q.num.natAbs.log2+1) (q.den.log2+1)
  refine ⟨k,fun i => ratFitsBits_mono (Nat.le_mul_of_pos_right _ (by omega)) ?_⟩
  exact ⟨Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _)),
    Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))⟩

theorem of_fits (h : ∀ i, RatFitsBits (size i+1) (f i)) : LinearRatBits size f :=
  ⟨1,by simpa only [one_mul] using h⟩

theorem mul (hf : LinearRatBits size f) (hg : LinearRatBits size g) :
    LinearRatBits size (fun i => f i*g i) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun i => by rw [Nat.add_mul]; exact ratFitsBits_mul (ha i) (hb i)⟩

theorem add (hf : LinearRatBits size f) (hg : LinearRatBits size g) :
    LinearRatBits size (fun i => f i+g i) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨a+b+1,fun i => ratFitsBits_mono ?_ (ratFitsBits_add (ha i) (hb i))⟩
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  omega

theorem div (hf : LinearRatBits size f) (hg : LinearRatBits size g) (h : ∀ i, g i≠0) :
    LinearRatBits size (fun i => f i/g i) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  exact ⟨a+b,fun i => by rw [Nat.add_mul]; exact ratFitsBits_div (ha i) (hb i) (h i)⟩

theorem pow (hf : LinearRatBits size f) (k : ℕ) : LinearRatBits size (fun i => f i^k) := by
  induction k with
  | zero => simpa only [pow_zero] using constant (size := size) 1
  | succ k h => simpa only [pow_succ] using h.mul hf

theorem abs (hf : LinearRatBits size f) : LinearRatBits size (fun i => |f i|) :=
  hf.imp fun _ h i => ratFitsBits_abs (h i)

theorem maximum (hf : LinearRatBits size f) (hg : LinearRatBits size g) :
    LinearRatBits size (fun i => max (f i) (g i)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b,fun i => ?_⟩
  change RatFitsBits _ (max (f i) (g i))
  rcases le_total (f i) (g i) with h | h
  · rw [max_eq_right h]
    exact ratFitsBits_mono (Nat.mul_le_mul_right _ (le_max_right _ _)) (hb i)
  · rw [max_eq_left h]
    exact ratFitsBits_mono (Nat.mul_le_mul_right _ (le_max_left _ _)) (ha i)

theorem minimum (hf : LinearRatBits size f) (hg : LinearRatBits size g) :
    LinearRatBits size (fun i => min (f i) (g i)) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨max a b,fun i => ?_⟩
  change RatFitsBits _ (min (f i) (g i))
  rcases le_total (f i) (g i) with h | h
  · rw [min_eq_left h]
    exact ratFitsBits_mono (Nat.mul_le_mul_right _ (le_max_left _ _)) (ha i)
  · rw [min_eq_right h]
    exact ratFitsBits_mono (Nat.mul_le_mul_right _ (le_max_right _ _)) (hb i)

theorem floorDyadic (hf : LinearRatBits size f) (h : ∀ i, 0<f i) :
    LinearRatBits size (fun i => floorDyadicScale (f i)) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a+1,fun i => ratFitsBits_mono ?_ (ratFitsBits_floorDyadicScale (ha i) (h i))⟩
  rw [Nat.add_mul,one_mul]
  omega

theorem natCeil (hf : LinearRatBits size f) : LinearRatBits size (fun i => (⌈f i⌉₊ : ℚ)) :=
  hf.imp fun _ h i => ratFitsBits_natCeil (h i)

theorem twoPow {p : ι → ℕ} (h : ∃ K : ℕ, ∀ i, p i≤K*(size i+1)) :
    LinearRatBits size (fun i => (2 : ℚ)^p i) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a+1,fun i => ratFitsBits_mono ?_ (ratFitsBits_two_pow (p i))⟩
  rw [Nat.add_mul,one_mul]
  have hi := ha i
  omega

theorem ceilPowerTwo (hf : LinearRatBits size f) :
    LinearRatBits size (fun i => (2 : ℚ)^ceilDyadicExponent (f i)) :=
  twoPow (hf.imp fun _ h i => ceilDyadicExponent_le_of_fitsBits (h i))

theorem guardBits (hf : LinearRatBits size f) (p₀ : ℕ) :
    ∃ K : ℕ, ∀ i, sufficientDyadicBits p₀ (f i)≤K*(size i+1) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a+p₀,fun i => (sufficientDyadicBits_le_of_fitsBits p₀ (ha i)).trans ?_⟩
  rw [Nat.add_mul]
  have h := Nat.le_mul_of_pos_right p₀ (show 0<size i+1 by omega)
  omega

end LinearRatBits

end QMA1D
