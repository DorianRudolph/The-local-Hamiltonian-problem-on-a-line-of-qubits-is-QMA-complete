import QMA1D.SecondOrderSchur
import QMA1D.SecondOrderOperatorError
import QMA1D.ResponseInverseBound
import QMA1D.MediatorPathVacuum
import QMA1D.FintypeSiteEnergy

/-! The second-order ground-energy estimate of AI-12, Tool 2, in block coordinates. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

set_option maxHeartbeats 1500000

private theorem secondOrder_emin_perturbation_bound {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (A C : Matrix ι ι ℂ) :
    |Emin A - Emin C| ≤ ‖A - C‖ := by
  let e := Fintype.equivFin ι
  letI : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  have he : Matrix.reindex e e A - Matrix.reindex e e C = Matrix.reindex e e (A - C) := by
    ext i j
    rfl
  have h := emin_sub_abs_le_opNorm (Matrix.reindex e e A) (Matrix.reindex e e C)
  rw [emin_reindex, emin_reindex, he, operatorNorm_reindex, operatorNorm_eq_l2] at h
  exact h

private theorem secondOrder_rayleigh_one {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℂ) :
    rayleigh (1 : Matrix ι ι ℂ) x = vecNormSq x := by simp [rayleigh, vecNormSq]

private theorem secondOrder_rayleigh_add {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (x : ι → ℂ) :
    rayleigh (A + B) x = rayleigh A x + rayleigh B x := by
  simp only [rayleigh, Matrix.add_mulVec, innerVec_add_right, Complex.add_re]

private theorem secondOrder_posDef_of_gap {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {D : Matrix ι ι ℂ} {g : ℝ} (hg : 0 < g)
    (hD : (D - (g : ℂ) • 1).PosSemidef) : D.PosDef := by
  have hI : ((g : ℂ) • (1 : Matrix ι ι ℂ)).IsHermitian :=
    Matrix.isHermitian_one.smul (Complex.conj_ofReal g)
  have hH : D.IsHermitian := by
    simpa only [sub_add_cancel] using hD.isHermitian.add hI
  have hgE := (shift_posSemidef_iff_le_emin hH g).1 hD
  have h := shift_posDef_of_lt_emin hH (hg.trans_le hgE)
  simpa only [Complex.ofReal_zero, zero_smul, sub_zero] using h

private theorem secondOrder_reference_emin {d k : ℕ} [NeZero d]
    (C : Matrix (Fin k) (Fin k) ℂ) (hC : C.PosDef) :
    Emin (blockHerm (0 : Matrix (Fin d) (Fin d) ℂ) 0 C) = 0 := by
  let H := blockHerm (0 : Matrix (Fin d) (Fin d) ℂ) 0 C
  have hH : H.IsHermitian :=
    Matrix.IsHermitian.fromBlocks Matrix.isHermitian_zero rfl hC.isHermitian
  letI : Invertible C := hC.isUnit.invertible
  have hP : H.PosSemidef := by
    change (Matrix.fromBlocks (0 : Matrix (Fin d) (Fin d) ℂ) 0 (0 : Matrix (Fin d) (Fin k) ℂ)ᴴ C).PosSemidef
    rw [Matrix.PosDef.fromBlocks₂₂ 0 0 hC, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
    exact Matrix.PosSemidef.zero
  have hLower : 0 ≤ Emin H := (shift_posSemidef_iff_le_emin hH 0).1 (by simpa using hP)
  let u : Fin d → ℂ := Pi.single 0 1
  let v : Fin d ⊕ Fin k → ℂ := Sum.elim u 0
  have hu : vecNormSq u = 1 := vecNormSq_single
  have hv : vecNormSq v = 1 := by
    rw [vecNormSq_sum_normSq, Fintype.sum_sum_type]
    change (∑ i : Fin d, Complex.normSq (u i)) +
      (∑ _ : Fin k, Complex.normSq (0 : ℂ)) = 1
    rw [← vecNormSq_sum_normSq, hu]
    simp
  have hZ : H.mulVec v = 0 := by
    ext i
    rcases i with i | i <;>
      simp [H, v, blockHerm, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  have hUpper : Emin H ≤ 0 := by
    have h : Emin H ≤ rayleigh H v := csInf_le (rayleigh_bddBelow H) ⟨v, hv, rfl⟩
    exact h.trans_eq (by simp [rayleigh, hZ, innerVec])
  exact le_antisymm hUpper hLower

/-- The linear and quadratic perturbations expressed in ground-space/complement block coordinates. -/
def secondOrderPerturbation {d k : ℕ} (e : ℝ)
    (A₂ : Matrix (Fin d) (Fin d) ℂ) (B₁ B₂ : Matrix (Fin d) (Fin k) ℂ)
    (C₁ C₂ : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℂ :=
  blockHerm (((e^2 : ℝ) : ℂ) • A₂) (secondOrderCross e B₁ B₂) ((e : ℂ) • C₁ + ((e^2 : ℝ) : ℂ) • C₂)

/-- The ground energy differs from the second-order effective ground energy by an explicit
cubic-plus-quartic bound. The off-diagonal block norms may be used directly. -/
theorem secondOrder_block_ground_energy {d k : ℕ} [NeZero d] [NeZero k]
    (A₂ : Matrix (Fin d) (Fin d) ℂ) (B₁ B₂ : Matrix (Fin d) (Fin k) ℂ)
    (C₀ C₁ C₂ : Matrix (Fin k) (Fin k) ℂ) (hA₂ : A₂.IsHermitian)
    (hC₁ : C₁.IsHermitian) (hC₂ : C₂.IsHermitian)
    {e g v : ℝ} (he : 0 ≤ e) (hg : 0 < g) (hv : v ≤ g / 4)
    (hGap : (C₀ - (g : ℂ) • 1).PosSemidef)
    (hPert : ‖secondOrderPerturbation e A₂ B₁ B₂ C₁ C₂‖ ≤ v) :
    let H₀ := blockHerm (0 : Matrix (Fin d) (Fin d) ℂ) 0 C₀
    let H := H₀ + secondOrderPerturbation e A₂ B₁ B₂ C₁ C₂
    let T := ((e^2 : ℝ) : ℂ) • (A₂ - B₁ * C₀⁻¹ * B₁ᴴ)
    |Emin H - Emin T| ≤
      4 * e^2 * ‖B₁‖^2 * v / g^2 +
        (2 / g) * (2 * e^3 * ‖B₁‖ * ‖B₂‖ + e^4 * ‖B₂‖^2) := by
  intro H₀ H T
  let A := ((e^2 : ℝ) : ℂ) • A₂
  let B := secondOrderCross e B₁ B₂
  let E := (e : ℂ) • C₁ + ((e^2 : ℝ) : ℂ) • C₂
  let z := Emin H
  let D := C₀ + E - (z : ℂ) • 1
  have hC₀ := secondOrder_posDef_of_gap hg hGap
  have hE : E.IsHermitian := (hC₁.smul (Complex.conj_ofReal e)).add
    (hC₂.smul (Complex.conj_ofReal (e^2)))
  have hH : H = blockHerm A B (C₀ + E) := by
    simp only [H, H₀, secondOrderPerturbation, A, B, E, blockHerm, Matrix.fromBlocks_add,
      Matrix.conjTranspose_zero, zero_add]
  have hZ : |z| ≤ v := by
    have hh := secondOrder_emin_perturbation_bound H H₀
    have hSub : H - H₀ = secondOrderPerturbation e A₂ B₁ B₂ C₁ C₂ := by dsimp only [H]; abel
    have h₀ : Emin H₀ = 0 := secondOrder_reference_emin C₀ hC₀
    rw [hSub, h₀, sub_zero] at hh
    exact hh.trans hPert
  have hEbound : ‖E‖ ≤ v := by
    have h := operatorNorm_submatrix_embedding_le (Sum.inr : Fin k → Fin d ⊕ Fin k)
      Sum.inr_injective (secondOrderPerturbation e A₂ B₁ B₂ C₁ C₂)
    change opNorm E ≤ opNorm (secondOrderPerturbation e A₂ B₁ B₂ C₁ C₂) at h
    rw [operatorNorm_eq_l2, operatorNorm_eq_l2] at h
    exact h.trans hPert
  have hDH : D.IsHermitian := (hC₀.isHermitian.add hE).sub
    (Matrix.isHermitian_one.smul (Complex.conj_ofReal z))
  have hg' : 0 < g / 2 := by positivity
  have hDGap : (D - ((g / 2 : ℝ) : ℂ) • 1).PosSemidef := by
    refine posSemidef_sub_of_matLe
      (Matrix.isHermitian_one.smul (Complex.conj_ofReal (g / 2))) hDH ?_
    intro x
    have h0 := matLe_of_posSemidef_sub hGap x
    have h₁ := rayleigh_abs_le_opNorm E x
    rw [operatorNorm_eq_l2] at h₁
    have h₂ := (abs_le.mp (h₁.trans (mul_le_mul_of_nonneg_right hEbound (vecNormSq_nonneg x)))).1
    have hz := (abs_le.mp hZ).2
    rw [rayleigh_real_smul, secondOrder_rayleigh_one] at h0
    simp only [D, rayleigh_sub, secondOrder_rayleigh_add, rayleigh_real_smul, secondOrder_rayleigh_one]
    linarith [mul_le_mul_of_nonneg_right hv (vecNormSq_nonneg x),
      mul_le_mul_of_nonneg_right hz (vecNormSq_nonneg x)]
  obtain ⟨hDUnit, hDNorm⟩ := response_inverse_bound_of_gap D hg' hDGap
  obtain ⟨hCUnit, hCNorm⟩ := response_inverse_bound_of_gap C₀ hg hGap
  have hDNorm' : ‖D⁻¹‖ ≤ 2 / g := by
    have heq : (g / 2)⁻¹ = 2 / g := by rw [inv_div]
    rwa [heq] at hDNorm
  have hCD : ‖C₀ - D‖ ≤ 2 * v := by
    have heq : C₀ - D = (z : ℂ) • 1 - E := by dsimp only [D]; abel
    rw [heq]
    calc
      _ ≤ ‖(z : ℂ) • (1 : Matrix (Fin k) (Fin k) ℂ)‖ + ‖E‖ := norm_sub_le _ _
      _ = |z| + ‖E‖ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_one, mul_one]
      _ ≤ _ := by linarith
  have hVnonneg : 0 ≤ v := (norm_nonneg _).trans hPert
  have hInv : ‖D⁻¹ - C₀⁻¹‖ ≤ 4 * v / g^2 := by
    calc
      _ ≤ ‖D⁻¹‖ * ‖C₀ - D‖ * ‖C₀⁻¹‖ := inverse_sub_inverse_norm_le _ _ hDUnit hCUnit
      _ ≤ (2 / g) * (2 * v) * g⁻¹ :=
        mul_le_mul (mul_le_mul hDNorm' hCD (norm_nonneg _) (by positivity)) hCNorm
          (norm_nonneg _) (by positivity)
      _ = _ := by field_simp; ring
  have hSchur : z = Emin (A - B * D⁻¹ * Bᴴ) := by
    have hDpos := secondOrder_posDef_of_gap hg' hDGap
    have hp : (C₀ + E - (Emin (blockHerm A B (C₀ + E)) : ℂ) • 1).PosDef := by
      rw [← hH]
      exact hDpos
    have h := emin_schur_at_ground A B (C₀ + E)
      (hA₂.smul (Complex.conj_ofReal (e^2))) (hC₀.isHermitian.add hE) hp
    rw [← hH] at h
    exact h
  change |z - Emin T| ≤ _
  rw [hSchur]
  calc
    _ ≤ ‖(A - B * D⁻¹ * Bᴴ) - T‖ := secondOrder_emin_perturbation_bound _ _
    _ ≤ _ := by
      have hh := secondOrder_schur_error A B₁ B₂ D⁻¹ C₀⁻¹ he hDNorm' hInv
      simpa only [A, T, smul_sub] using hh

end

end QMA1D
