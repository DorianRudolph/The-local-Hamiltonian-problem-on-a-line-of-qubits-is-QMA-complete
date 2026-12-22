import QMA1D.FintypeSiteEnergy

/-! Polynomial magnitude bounds for the dyadic scales of the first reduction. -/

namespace QMA1D

set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

theorem partI_path_scale_inverse_le {n η c s : ℝ} (hn : 1 ≤ n) (hη : 0 < η) (hη₁ : η ≤ 1) (hc : 0 < c)
    (hs : c * η / (2 * n^2) ≤ s) :
    1 / s ≤ (2 / c) * (n / η)^2 := by
  have hn₂ : 0 < 2 * n^2 := by have : 0 < n := lt_of_lt_of_le zero_lt_one hn; positivity
  have hcη : 0 < c * η := by positivity
  have h := one_div_le_one_div_of_le (div_pos hcη hn₂) hs
  calc
    _ ≤ 1 / (c * η / (2 * n^2)) := h
    _ = (2 / c) * (n / η)^2 * η := by field_simp
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hη₁

theorem partI_mediator_scale_inverse_le {n η c τ r k : ℝ}
    (hn : 1 ≤ n) (hη : 0 < η) (hc : 0 < c) (hr : 0 < r)
    {d : ℕ} (hR : r ≤ k * (n / η)^d)
    (hτ : c * η / (2 * r^2) ≤ τ) :
    1 / τ ≤ (2 / c) * k^2 * (n / η)^(2*d + 1) := by
  have hn₀ : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hX : 0 ≤ n / η := by positivity
  have hK : 0 ≤ k := nonneg_of_mul_nonneg_left (hr.le.trans hR) (pow_pos (div_pos hn₀ hη) _)
  have hInv : 1 / η ≤ n / η := div_le_div_of_nonneg_right hn hη.le
  have hR₂ : r^2 ≤ (k * (n / η)^d)^2 := by gcongr
  calc
    _ ≤ 1 / (c * η / (2 * r^2)) := one_div_le_one_div_of_le (by positivity) hτ
    _ = (2 / c) * r^2 * (1 / η) := by field_simp
    _ ≤ (2 / c) * (k * (n / η)^d)^2 * (n / η) := by gcongr
    _ = _ := by rw [pow_add, pow_one, pow_mul]; ring

theorem parentPenaltyScale_growth {γ M η C X : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hX : 1 ≤ X) {d : ℕ}
    (hBound : M ≤ C * X^d) (hInv : 1 / η ≤ X) :
    (parentPenaltyScale γ M η : ℝ) ≤ ((2*C + C^2 + 1) / γ + 1) * X^(2*d + 1) := by
  let Y := X^(2*d + 1)
  have hY : 1 ≤ Y := one_le_pow₀ hX
  have hXY : X^d ≤ Y := pow_le_pow_right₀ hX (by omega)
  have hX₀ : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hM₂ : M^2 ≤ (C * X^d)^2 := by gcongr
  have hT : M^2 / η ≤ C^2 * Y := by
    calc
      _ = M^2 * (1 / η) := by ring
      _ ≤ (C * X^d)^2 * X := by gcongr
      _ = _ := by dsimp only [Y]; rw [pow_add, pow_one, pow_mul]; ring
  have hU : 2*M + M^2 / η + 1 ≤ (2*C + C^2 + 1) * Y := by
    have h' := hBound.trans (mul_le_mul_of_nonneg_left hXY hC)
    linarith
  have hNonneg : 0 ≤ (2 * M + M^2 / η + 1) / γ := by positivity
  calc
    _ ≤ (2*M + M^2 / η + 1) / γ + 1 := by
      unfold parentPenaltyScale
      exact (Nat.ceil_lt_add_one hNonneg).le
    _ ≤ ((2*C + C^2 + 1) * Y) / γ + Y :=
      add_le_add (div_le_div_of_nonneg_right hU hγ.le) hY
    _ = _ := by ring

/-- Inverse site and auxiliary scales give polynomial bounds for the table amplification
and for the total site penalty. The same constant and exponent bound both quantities. -/
theorem partI_site_terms_growth {G Cparent c : ℝ} (hG : 0 < G) (hC : 0 < Cparent) (hc : 0 < c) :
    ∃ B : ℝ, 0 < B ∧ ∃ q : ℕ, ∀ {n η s : ℝ}, 1 ≤ n → 0 < η → η ≤ 1 →
      c * η / (2 * n^2) ≤ s →
      let t := s^253
      let R := n * (Cparent / t^127)
      let Gtab := G / (t^126 * s^126)
      R ≤ B * (n / η)^q ∧ Gtab ≤ B * (n / η)^q := by
  let dR : ℕ := 253 * 127
  let dG : ℕ := 253 * 126 + 126
  let q := 2 * (dR + dG) + 1
  let S : ℝ := 2 / c
  let B := Cparent * S^dR + G * S^dG
  have hS : 0 < S := by dsimp only [S]; positivity
  refine ⟨B, by dsimp only [B]; positivity, q, ?_⟩
  intro n η s hn hη hη₁ hs t R Gtab
  let X : ℝ := n / η
  have hn₀ : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hX : 1 ≤ X := (le_div_iff₀ hη).2 (by linarith)
  have hnX : n ≤ X := by
    change n ≤ n / η
    exact (le_div_iff₀ hη).2 ((mul_le_of_le_one_right hn₀.le hη₁))
  have hs₀ : 0 < s := lt_of_lt_of_le (by positivity) hs
  have hInv : 1 / s ≤ S * X^2 := partI_path_scale_inverse_le hn hη hη₁ hc hs
  have hPow (d : ℕ) : (1 / s)^d ≤ S^d * X^(2*d) := by
    calc
      _ ≤ (S * X^2)^d := pow_le_pow_left₀ (one_div_nonneg.mpr hs₀.le) hInv _
      _ = _ := by rw [mul_pow, pow_mul]
  have hR : R ≤ (Cparent * S^dR) * X^(2*dR + 1) := by
    have hId : 1 / t^127 = (1 / s)^dR := by
      dsimp only [t, dR]
      rw [one_div_pow, pow_mul]
    calc
      _ = n * (Cparent * (1 / s)^dR) := by
        dsimp only [R]
        rw [← hId]
        ring
      _ ≤ X * (Cparent * (S^dR * X^(2*dR))) := by gcongr; exact hPow dR
      _ = _ := by rw [pow_add, pow_one]; ring
  have hGtab : Gtab ≤ (G * S^dG) * X^(2*dG) := by
    have hId : 1 / (t^126 * s^126) = (1 / s)^dG := by
      dsimp only [t, dG]
      rw [one_div_pow, pow_add, pow_mul]
    calc
      _ = G * (1 / s)^dG := by dsimp only [Gtab]; rw [← hId]; ring
      _ ≤ G * (S^dG * X^(2*dG)) := mul_le_mul_of_nonneg_left (hPow dG) hG.le
      _ = _ := by ring
  refine ⟨hR.trans ?_, hGtab.trans ?_⟩
  · refine mul_le_mul ?_ (pow_le_pow_right₀ hX (by dsimp only [q]; omega)) (by positivity) (by dsimp [B]; positivity)
    exact le_add_of_nonneg_right (by positivity)
  · refine mul_le_mul ?_ (pow_le_pow_right₀ hX (by dsimp only [q]; omega)) (by positivity) (by dsimp [B]; positivity)
    exact le_add_of_nonneg_left (by positivity)

/-- Once the site terms are bounded, the mediator and final readout penalties also
have a fixed polynomial magnitude in the normalized length and gap. -/
theorem partI_mediator_terms_growth {Bmed Cread cMed Bsite : ℝ}
    (hBmed : 0 < Bmed) (hCread : 0 < Cread) (hcMed : 0 < cMed) (hBsite : 0 < Bsite)
    (q mStar : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∃ d : ℕ, ∀ {n N η R Gtab τ : ℝ},
      1 ≤ n → 0 ≤ N → N ≤ n → 0 < η → η ≤ 1 → 0 ≤ R → 0 ≤ Gtab →
      R ≤ Bsite * (n / η)^q → Gtab ≤ Bsite * (n / η)^q →
      cMed * η / (2 * (1 + R + n * max 1 Gtab)^2) ≤ τ →
        N * (Bmed / τ^8191) + (R + N * (Cread * Gtab / τ^mStar)) ≤ B * (n / η)^d := by
  generalize (8191 : ℕ) = pDrive
  let Br := 2 + 2 * Bsite
  let qτ := 2 * (q + 1) + 1
  let Bτ := (2 / cMed) * Br^2
  let d := q + (pDrive + mStar + 1) * qτ + 1
  let B := Bmed * Bτ^pDrive + Bsite + Cread * Bsite * Bτ^mStar
  have hBτ : 0 < Bτ := by dsimp only [Bτ, Br]; positivity
  refine ⟨B, by dsimp only [B]; positivity, d, ?_⟩
  intro n N η R Gtab τ hn hN hNn hη hη₁ hR₀ hG₀ hR hG hτ
  let X := n / η
  let r := 1 + R + n * max 1 Gtab
  have hn₀ : 0 < n := lt_of_lt_of_le zero_lt_one hn
  have hX : 1 ≤ X := (le_div_iff₀ hη).2 (by linarith)
  have hX₀ : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hnX : n ≤ X := (le_div_iff₀ hη).2 (mul_le_of_le_one_right hn₀.le hη₁)
  have hNX : N ≤ X := hNn.trans hnX
  have hr : 0 < r := by dsimp only [r]; positivity
  have hτ₀ : 0 < τ := lt_of_lt_of_le (by change 0 < cMed * η / (2 * r^2); positivity) hτ
  have hq : 1 ≤ X^q := one_le_pow₀ hX
  have hq' : 1 ≤ X^(q+1) := one_le_pow₀ hX
  have hR' : R ≤ Bsite * X^(q+1) :=
    hR.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (by omega)) hBsite.le)
  have hMax : max 1 Gtab ≤ (1 + Bsite) * X^q := by
    rw [add_mul, one_mul]
    exact max_le (hq.trans (le_add_of_nonneg_right (by positivity)))
      (hG.trans (le_add_of_nonneg_left (pow_nonneg hX₀.le _)))
  have hrBound : r ≤ Br * X^(q+1) := by
    have hMul := mul_le_mul hnX hMax (le_trans zero_le_one (le_max_left _ _)) hX₀.le
    have hXN : X * ((1+Bsite) * X^q) = (1+Bsite) * X^(q+1) := by rw [pow_succ]; ring
    rw [hXN] at hMul
    dsimp only [r, Br]
    linarith
  have hτInv : 1 / τ ≤ Bτ * X^qτ := partI_mediator_scale_inverse_le hn hη hcMed hr hrBound hτ
  have hPow (p : ℕ) : 1 / τ^p ≤ Bτ^p * X^(p*qτ) := by
    rw [← one_div_pow]
    calc
      _ ≤ (Bτ * X^qτ)^p := pow_le_pow_left₀ (one_div_nonneg.mpr hτ₀.le) hτInv _
      _ = _ := by rw [mul_pow, Nat.mul_comm p qτ, pow_mul]
  have hPad (p : ℕ) (hp : p ≤ d) : X^p ≤ X^d := pow_le_pow_right₀ hX hp
  have hD : d = q + (pDrive*qτ + mStar*qτ + qτ) + 1 := by dsimp only [d]; ring
  have hDrive : N * (Bmed / τ^pDrive) ≤ (Bmed * Bτ^pDrive) * X^d := by
    calc
      _ = N * (Bmed * (1 / τ^pDrive)) := by ring
      _ ≤ X * (Bmed * (Bτ^pDrive * X^(pDrive*qτ))) := by
        have h := hPow pDrive
        gcongr
      _ = (Bmed * Bτ^pDrive) * X^(pDrive*qτ+1) := by rw [pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPad _ (by rw [hD]; omega)) (by positivity)
  have hRead : N * (Cread * Gtab / τ^mStar) ≤ (Cread * Bsite * Bτ^mStar) * X^d := by
    calc
      _ = N * (Cread * Gtab * (1 / τ^mStar)) := by ring
      _ ≤ X * (Cread * (Bsite * X^q) * (Bτ^mStar * X^(mStar*qτ))) := by
        have h := hPow mStar
        gcongr
      _ = (Cread * Bsite * Bτ^mStar) * X^(q+mStar*qτ+1) := by rw [pow_succ, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hPad _ (by rw [hD]; omega)) (by positivity)
  have hSite : R ≤ Bsite * X^d := hR.trans
    (mul_le_mul_of_nonneg_left (hPad _ (by dsimp only [d]; omega)) hBsite.le)
  calc
    _ ≤ (Bmed * Bτ^pDrive) * X^d + (Bsite * X^d + (Cread * Bsite * Bτ^mStar) * X^d) :=
      add_le_add hDrive (add_le_add hSite hRead)
    _ = _ := by dsimp only [B]; ring

end QMA1D
