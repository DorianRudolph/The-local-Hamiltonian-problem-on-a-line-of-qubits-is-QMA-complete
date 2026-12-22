import QMA1D.ComposedPolynomialMargin
import QMA1D.BondTensorBasis

/-! Dyadic normalization of an eight-state bond Hamiltonian and its thresholds. -/

namespace QMA1D

open Matrix

noncomputable section

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

/-- An eight-state chain of positive length after site terms have been grouped into bonds. -/
structure RawHNNBondInput where
  n : ℕ
  hn : 2 ≤ n
  bond : Fin (n - 1) → Matrix (Fin 64) (Fin 64) ℂ
  bond_hermitian : ∀ i, (bond i).IsHermitian
  a : ℝ
  b : ℝ
  hGap : a < b

def RawHNNBondInput.toMatrix (H : RawHNNBondInput) : Matrix (Fin (8^H.n)) (Fin (8^H.n)) ℂ :=
  Matrix.reindex (spinBasis 8 H.n) (spinBasis 8 H.n)
    (∑ e : Fin (H.n-1), embedBond e (Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (H.bond e)))

/-- A sufficient entrywise norm bound using real and imaginary parts. -/
def rawHNNBondBudget (A : Matrix (Fin 64) (Fin 64) ℂ) : ℝ :=
  4096 * ∑ i, ∑ j, (|(A i j).re| + |(A i j).im|)

theorem rawHNNBondBudget_norm_le (A : Matrix (Fin 64) (Fin 64) ℂ) : opNorm A ≤ rawHNNBondBudget A := by
  have hEntry (i j : Fin 64) : ‖A i j‖ ≤ ∑ u, ∑ v, (|(A u v).re| + |(A u v).im|) := by
    calc
      _ ≤ |(A i j).re| + |(A i j).im| := Complex.norm_le_abs_re_add_abs_im _
      _ ≤ ∑ v, (|(A i v).re| + |(A i v).im|) :=
        Finset.single_le_sum (f := fun v : Fin 64 => |(A i v).re| + |(A i v).im|)
          (fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
      _ ≤ _ := Finset.single_le_sum (f := fun u : Fin 64 => ∑ v : Fin 64, (|(A u v).re| + |(A u v).im|))
        (fun _ _ => Finset.sum_nonneg fun _ _ =>
        add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
  simpa [rawHNNBondBudget, show (64 : ℝ) * 64 = 4096 by norm_num] using operatorNorm_le_card_mul_entry_bound A hEntry

/-- A common power-of-two normalization preserves both promises and bounds every input bond. -/
def normalizeRawHNN (H : RawHNNBondInput) (B : ℝ) (hB : 1 ≤ B)
    (hBound : ∀ i, opNorm (H.bond i) ≤ B) (hGap : H.b - H.a ≤ B) : HNNInput where
  n := H.n
  hn := H.hn
  bond := fun i => ((1 / B : ℝ) : ℂ) • H.bond i
  bond_herm := fun i => (H.bond_hermitian i).smul (k := ((1 / B : ℝ) : ℂ)) (Complex.conj_ofReal _)
  bond_norm := fun i => by
    have hB₀ : 0 < B := zero_lt_one.trans_le hB
    have hb : 0 ≤ 1 / B := one_div_nonneg.mpr hB₀.le
    calc
      _ ≤ ‖((1 / B : ℝ) : ℂ)‖ * opNorm (H.bond i) := operatorNorm_smul_le _ _
      _ ≤ (1 / B) * B := by rw [Complex.norm_real, Real.norm_of_nonneg hb]; exact mul_le_mul_of_nonneg_left (hBound i) hb
      _ = 1 := one_div_mul_cancel hB₀.ne'
  a := H.a / B
  b := H.b / B
  hδ_pos := by rw [← sub_div]; exact div_pos (sub_pos.mpr H.hGap) (zero_lt_one.trans_le hB)
  hδ_le := by
    rw [← sub_div]
    exact (div_le_iff₀ (zero_lt_one.trans_le hB)).mpr (by simpa only [one_mul] using hGap)

theorem normalizeRawHNN_matrix (H : RawHNNBondInput) (B : ℝ) (hB : 1 ≤ B)
    (hBound : ∀ i, opNorm (H.bond i) ≤ B) (hGap : H.b - H.a ≤ B) :
    (normalizeRawHNN H B hB hBound hGap).totalHamiltonian = ((1 / B : ℝ) : ℂ) • H.toMatrix := by
  let e := spinBasis 8 H.n
  let f : Fin 64 ≃ Fin 8 × Fin 8 := (@finProdFinEquiv 8 8).symm
  have hEmbed (j : Fin (H.n-1)) (A : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ) (c : ℂ) :
      embedBond j (c • A) = c • embedBond j A := by
    ext x y : 1
    simp only [embedBond, localMatrix, Matrix.of_apply, Matrix.smul_apply, smul_ite, smul_zero]
  change Matrix.reindex e e (∑ j, embedBond j (Matrix.reindex f f (((1 / B : ℝ) : ℂ) • H.bond j))) =
    ((1 / B : ℝ) : ℂ) • Matrix.reindex e e (∑ j, embedBond j (Matrix.reindex f f (H.bond j)))
  change Matrix.reindexLinearEquiv ℂ ℂ e e (∑ j, embedBond j
    (Matrix.reindexLinearEquiv ℂ ℂ f f (((1 / B : ℝ) : ℂ) • H.bond j))) = _
  simp only [map_smul, Matrix.coe_reindexLinearEquiv, hEmbed, ← Finset.smul_sum]

theorem normalizeRawHNN_promises (H : RawHNNBondInput) (B : ℝ) (hB : 1 ≤ B)
    (hBound : ∀ i, opNorm (H.bond i) ≤ B) (hGap : H.b - H.a ≤ B) :
    let K := normalizeRawHNN H B hB hBound hGap
    (Emin K.totalHamiltonian ≤ K.a ↔ Emin H.toMatrix ≤ H.a) ∧
    (K.b ≤ Emin K.totalHamiltonian ↔ H.b ≤ Emin H.toMatrix) ∧
    K.δ = (H.b - H.a) / B := by
  intro K
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have h := emin_affine H.toMatrix (one_div_nonneg.mpr hB₀.le) 0
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at h
  have hE : Emin K.totalHamiltonian = Emin H.toMatrix / B := by
    calc
      _ = Emin (((1 / B : ℝ) : ℂ) • H.toMatrix) := congrArg (fun A => Emin A)
        (normalizeRawHNN_matrix H B hB hBound hGap)
      _ = _ := h.trans (by ring)
  change (Emin K.totalHamiltonian ≤ H.a / B ↔ Emin H.toMatrix ≤ H.a) ∧
    (H.b / B ≤ Emin K.totalHamiltonian ↔ H.b ≤ Emin H.toMatrix) ∧ H.b / B - H.a / B = _
  simp only [hE, div_le_div_iff_of_pos_right hB₀, iff_self, true_and, sub_div]

/-- A dyadic normalizer exists within a factor two of the entrywise rational budget. -/
theorem exists_rawHNN_normalizer (H : RawHNNBondInput) :
    let r := max 1 (max (H.b-H.a) (∑ i, rawHNNBondBudget (H.bond i)))
    ∃ k : ℕ, let B := (2 : ℝ)^k
      1 ≤ B ∧ B ≤ 2*r ∧ (∀ i, opNorm (H.bond i) ≤ B) ∧ H.b-H.a ≤ B := by
  intro r
  have hr : 1 ≤ r := le_max_left _ _
  obtain ⟨k, hk, hk'⟩ := exists_pow_two_in_interval hr
  refine ⟨k, hr.trans hk, hk', fun i => (rawHNNBondBudget_norm_le (H.bond i)).trans ?_, ?_⟩
  · have hSum (j : Fin (H.n-1)) : 0 ≤ rawHNNBondBudget (H.bond j) := by unfold rawHNNBondBudget; positivity
    have h := Finset.single_le_sum (f := fun j => rawHNNBondBudget (H.bond j)) (fun j _ => hSum j) (Finset.mem_univ i)
    exact h.trans ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans hk)

end

end QMA1D
