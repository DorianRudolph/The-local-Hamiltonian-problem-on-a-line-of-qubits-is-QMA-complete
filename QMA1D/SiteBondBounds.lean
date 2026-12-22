import QMA1D.SiteBondTable
import QMA1D.KroneckerNorm

/-! Norm estimates for a bond before and after the first site compression. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

namespace SitePort

def occupationFactor (p : SitePort) (k : Fin 64) : ℝ :=
  match p with
  | .single => siteOccupationOneFactor auxSiteLadder contactA k
  | .first | .second => siteOccupationTwoFactor 63 auxSiteLadder contactA k

set_option maxRecDepth 4096 in
theorem occupationFactor_nonneg (p : SitePort) (k : Fin 64) : 0 ≤ p.occupationFactor k := by
  have hP (r : ℕ) : 0 ≤ centralProduct auxSiteLadder r :=
    Finset.prod_nonneg fun _ _ => Complex.normSq_nonneg _
  have h₁ : 0 ≤ siteOccupationOneFactor auxSiteLadder contactA k := div_nonneg (sq_nonneg _) (hP _)
  have h₂ : 0 ≤ siteOccupationTwoFactor 63 auxSiteLadder contactA k :=
    Finset.sum_nonneg fun s _ => div_nonneg (sq_nonneg _) (mul_nonneg (hP k) (hP s))
  cases p <;> simp only [occupationFactor]
  · exact h₁
  · exact h₂
  · exact h₂

attribute [local irreducible] auxSiteLadder contactA siteOccupationOneFactor siteOccupationTwoFactor

theorem projector_norm_le_one (p : SitePort) (k : Fin 64) : opNorm (p.projector k) ≤ 1 := by
  unfold projector siteOccupationProjection
  apply operatorNorm_diagonal_le _ zero_le_one
  intro i
  split <;> simp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem occupation_norm_bounds (p : SitePort) (t : ℝ) (k : Fin 64) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) :
    opNorm (p.effect t k) ≤ p.occupationFactor k * t ^ (2 * k.val) ∧
      opNorm (p.projector k * p.encoding t) ≤ Real.sqrt (p.occupationFactor k) * t ^ k.val := by
  have ht_pow : Complex.normSq (t : ℂ) ^ k.val = t ^ (2 * k.val) := by
    rw [Complex.normSq_ofReal, ← pow_two, pow_mul]
  have ht_norm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg h₀]
  have ht : Complex.normSq (t : ℂ) ≤ 1 := by
    rw [Complex.normSq_ofReal, ← pow_two]
    simpa only [one_pow] using (sq_le_sq₀ h₀ zero_le_one).mpr h₁
  cases p <;> simp only [SitePort.effect, SitePort.encoding, SitePort.projector,
    SitePort.occupationFactor]
  · simpa only [ht_pow, ht_norm] using! siteOne_occupation_bounds auxSiteLadder (t : ℂ) contactA k
  · simpa only [ht_pow, ht_norm] using! (siteTwo_occupation_bounds auxSiteLadder (t : ℂ) contactA k ht).1
  · simpa only [ht_pow, ht_norm] using! (siteTwo_occupation_bounds auxSiteLadder (t : ℂ) contactA k ht).2

end SitePort

/-- After compressing the first site, the coefficient of the second site's occupation projector is a data matrix. -/
def siteBondColumn (p : SitePort) (t : ℂ) (g : Fin 64 × Fin 64 → ℝ) (l : Fin 64) : Matrix (Fin 8) (Fin 8) ℂ :=
  ∑ k : Fin 64, (g (k, l) : ℂ) • p.effect t k

def siteBondHalf (p q : SitePort) (t : ℂ) (g : Fin 64 × Fin 64 → ℝ) :
    Matrix (Fin 8 × q.Index) (Fin 8 × q.Index) ℂ :=
  matrixPullback (p.encoding t ⊗ₖ (1 : Matrix q.Index q.Index ℂ)) (siteBondLookup p q g)

private theorem sum_kronecker_tensor {α ι κ : Type*} [Fintype α]
    (A : α → Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    (∑ a, A a) ⊗ₖ B = ∑ a, A a ⊗ₖ B := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.kronecker_apply, Matrix.sum_apply, Finset.sum_mul]

theorem siteBondHalf_eq_sum (p q : SitePort) (t : ℂ) (g : Fin 64 × Fin 64 → ℝ) :
    siteBondHalf p q t g = ∑ l, siteBondColumn p t g l ⊗ₖ q.projector l := by
  have hid (l : Fin 64) : matrixPullback (1 : Matrix q.Index q.Index ℂ) (q.projector l) = q.projector l := by
    change (1 : Matrix q.Index q.Index ℂ)ᴴ * q.projector l * 1 = q.projector l
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [siteBondHalf, siteBondLookup_eq_sum, map_sum]
  simp only [map_smul, matrixPullback_kronecker, hid, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [siteBondColumn, sum_kronecker_tensor]
  simp only [Matrix.smul_kronecker, SitePort.effect]

private theorem bond_exponent_le (k : Fin 64) : 2 * k.val ≤ 126 := by omega

set_option maxRecDepth 4096 in
/-- Bound on the complete uncompressed table. -/
theorem siteBondLookup_norm_le (p q : SitePort) (g : Fin 64 × Fin 64 → ℝ) {G t s : ℝ}
    (hG : 0 ≤ G) (ht : 0 < t) (htt : t ≤ 1) (hs : 0 < s) (hss : s ≤ 1)
    (hg : ∀ a, |g a| ≤ G / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) :
    opNorm (siteBondLookup p q g) ≤ G / (t ^ 126 * s ^ 126) := by
  unfold siteBondLookup
  apply operatorNorm_diagonal_le _ (div_nonneg hG (mul_nonneg (pow_nonneg ht.le _) (pow_nonneg hs.le _)))
  intro x
  rw [Complex.norm_real, Real.norm_eq_abs]
  refine (hg (p.label x.1, q.label x.2)).trans (div_le_div_of_nonneg_left hG (mul_pos (pow_pos ht _) (pow_pos hs _)) ?_)
  exact mul_le_mul (pow_le_pow_of_le_one ht.le htt (bond_exponent_le _))
    (pow_le_pow_of_le_one hs.le hss (bond_exponent_le _)) (pow_nonneg hs.le _) (pow_nonneg ht.le _)

private theorem siteBond_two_sided_cancel (G B x y : ℝ) (hx : x ≠ 0) :
    G / (x * y) * (B * x) = G * B / y := by
  calc
    _ = x * (G * B) / (x * y) := by rw [div_mul_eq_mul_div]; ring
    _ = _ := mul_div_mul_left _ _ hx

private theorem siteBond_one_sided_cancel (G B t y : ℝ) (k : ℕ) (ht : t ≠ 0) :
    G / (t ^ (2 * k) * y) * (B * t ^ k) = G * B / (t ^ k * y) := by
  rw [Nat.mul_comm 2 k, pow_mul, pow_two, mul_assoc (t ^ k) (t ^ k) y,
    siteBond_two_sided_cancel _ _ _ _ (pow_ne_zero _ ht)]

def SitePort.occupationMass (p : SitePort) : ℝ := ∑ k : Fin 64, p.occupationFactor k

def SitePort.occupationActionMass (p : SitePort) : ℝ := ∑ k : Fin 64, Real.sqrt (p.occupationFactor k)

private theorem sitePort_occupationMass_nonneg (p : SitePort) : 0 ≤ p.occupationMass :=
  Finset.sum_nonneg fun k _ => p.occupationFactor_nonneg k

set_option maxRecDepth 4096 in
/-- Compression at the first site cancels its occupation-dependent inverse power. -/
theorem siteBondColumn_norm_le (p : SitePort) (g : Fin 64 × Fin 64 → ℝ) (l : Fin 64) {G t s : ℝ}
    (hG : 0 ≤ G) (ht : 0 < t) (htt : t ≤ 1) (hs : 0 < s)
    (hg : ∀ a, |g a| ≤ G / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) :
    opNorm (siteBondColumn p (t : ℂ) g l) ≤ G * p.occupationMass / s ^ (2 * l.val) := by
  rw [siteBondColumn, SitePort.occupationMass, Finset.mul_sum, Finset.sum_div]
  refine (operatorNorm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (operatorNorm_smul_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, ← siteBond_two_sided_cancel G (p.occupationFactor k)
    (t ^ (2 * k.val)) (s ^ (2 * l.val)) (pow_ne_zero _ ht.ne')]
  exact mul_le_mul (hg (k, l)) (p.occupation_norm_bounds t k ht.le htt).1 (operatorNorm_nonneg _)
    (div_nonneg hG (mul_nonneg (pow_nonneg ht.le _) (pow_nonneg hs.le _)))

set_option maxRecDepth 4096 in
/-- The first compression leaves only the scale of the second site in the full norm. -/
theorem siteBondHalf_norm_le (p q : SitePort) (g : Fin 64 × Fin 64 → ℝ) {G t s : ℝ}
    (hG : 0 ≤ G) (ht : 0 < t) (htt : t ≤ 1) (hs : 0 < s) (hss : s ≤ 1)
    (hg : ∀ a, |g a| ≤ G / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) :
    opNorm (siteBondHalf p q (t : ℂ) g) ≤ 64 * (G * p.occupationMass / s ^ 126) := by
  rw [siteBondHalf_eq_sum]
  refine (operatorNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 64, G * p.occupationMass / s ^ 126 := by
      refine Finset.sum_le_sum fun l _ => ?_
      refine (operatorNorm_kronecker_le _ _).trans ((mul_le_of_le_one_right (operatorNorm_nonneg _)
        (q.projector_norm_le_one l)).trans ((siteBondColumn_norm_le p g l hG ht htt hs hg).trans ?_))
      exact div_le_div_of_nonneg_left (mul_nonneg hG (sitePort_occupationMass_nonneg p)) (pow_pos hs _)
        (pow_le_pow_of_le_one hs.le hss (bond_exponent_le l))
    _ = _ := by simp

set_option maxRecDepth 4096 in
/-- Acting on the first site's recurrence code cancels one power per occupied rung. -/
theorem siteBondLookup_first_action_norm_le (p q : SitePort) (g : Fin 64 × Fin 64 → ℝ) {G t s : ℝ}
    (hG : 0 ≤ G) (ht : 0 < t) (htt : t ≤ 1) (hs : 0 < s) (hss : s ≤ 1)
    (hg : ∀ a, |g a| ≤ G / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) :
    opNorm (siteBondLookup p q g * (p.encoding t ⊗ₖ (1 : Matrix q.Index q.Index ℂ))) ≤
      64 * (G * p.occupationActionMass / (t ^ 63 * s ^ 126)) := by
  rw [siteBondLookup_eq_sum, Matrix.sum_mul]
  simp_rw [Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
  refine (operatorNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ a : Fin 64 × Fin 64, G * Real.sqrt (p.occupationFactor a.1) / (t ^ 63 * s ^ 126) := by
      refine Finset.sum_le_sum fun ⟨k, l⟩ _ => ?_
      let S := p.projector k * p.encoding t
      have hA : opNorm (S ⊗ₖ q.projector l) ≤ Real.sqrt (p.occupationFactor k) * t ^ k.val :=
        (operatorNorm_kronecker_le _ _).trans ((mul_le_of_le_one_right (operatorNorm_nonneg S)
          (q.projector_norm_le_one l)).trans (p.occupation_norm_bounds t k ht.le htt).2)
      have hnon := div_nonneg hG (mul_nonneg (pow_nonneg ht.le (2 * k.val)) (pow_nonneg hs.le (2 * l.val)))
      refine (operatorNorm_smul_le _ _).trans ?_
      rw [Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ G / (t ^ (2 * k.val) * s ^ (2 * l.val)) * (Real.sqrt (p.occupationFactor k) * t ^ k.val) :=
          mul_le_mul (hg (k, l)) hA (operatorNorm_nonneg _) hnon
        _ = G * Real.sqrt (p.occupationFactor k) / (t ^ k.val * s ^ (2 * l.val)) :=
          siteBond_one_sided_cancel _ _ _ _ _ ht.ne'
        _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hG (Real.sqrt_nonneg _))
          (mul_pos (pow_pos ht _) (pow_pos hs _))
          (mul_le_mul (pow_le_pow_of_le_one ht.le htt (Nat.le_of_lt_succ k.isLt))
            (pow_le_pow_of_le_one hs.le hss (bond_exponent_le l)) (pow_nonneg hs.le _) (pow_nonneg ht.le _))
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      rw [← Finset.mul_sum, ← Finset.sum_div, ← Finset.mul_sum, SitePort.occupationActionMass]

set_option maxRecDepth 4096 in
/-- The first compression and second restriction leave only a single power per rung of the second site. -/
theorem siteBondHalf_second_action_norm_le (p q : SitePort) (g : Fin 64 × Fin 64 → ℝ) {G t s : ℝ}
    (hG : 0 ≤ G) (ht : 0 < t) (htt : t ≤ 1) (hs : 0 < s) (hss : s ≤ 1)
    (hg : ∀ a, |g a| ≤ G / (t ^ (2 * a.1.val) * s ^ (2 * a.2.val))) :
    opNorm (siteBondHalf p q (t : ℂ) g * ((1 : Matrix (Fin 8) (Fin 8) ℂ) ⊗ₖ q.encoding s)) ≤
      G * p.occupationMass * q.occupationActionMass / s ^ 63 := by
  rw [siteBondHalf_eq_sum, Matrix.sum_mul]
  simp_rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
  refine (operatorNorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ l : Fin 64, G * p.occupationMass * Real.sqrt (q.occupationFactor l) / s ^ 63 := by
      refine Finset.sum_le_sum fun l _ => ?_
      let X := siteBondColumn p (t : ℂ) g l
      let Y := q.projector l * q.encoding s
      have hG' := mul_nonneg hG (sitePort_occupationMass_nonneg p)
      calc
        opNorm (X ⊗ₖ Y) ≤ opNorm X * opNorm Y := operatorNorm_kronecker_le _ _
        _ ≤ G * p.occupationMass / s ^ (2 * l.val) * (Real.sqrt (q.occupationFactor l) * s ^ l.val) :=
          mul_le_mul (siteBondColumn_norm_le p g l hG ht htt hs hg)
            (q.occupation_norm_bounds s l hs.le hss).2 (operatorNorm_nonneg _) (div_nonneg hG' (pow_nonneg hs.le _))
        _ = G * p.occupationMass * Real.sqrt (q.occupationFactor l) / s ^ l.val := by
          simpa only [mul_one] using siteBond_one_sided_cancel (G * p.occupationMass)
            (Real.sqrt (q.occupationFactor l)) s 1 l.val hs.ne'
        _ ≤ _ := div_le_div_of_nonneg_left (mul_nonneg hG' (Real.sqrt_nonneg _)) (pow_pos hs _)
          (pow_le_pow_of_le_one hs.le hss (Nat.le_of_lt_succ l.isLt))
    _ = _ := by rw [← Finset.sum_div, ← Finset.mul_sum, SitePort.occupationActionMass]

end
end QMA1D
