import QMA1D.Step4_MainTheoremPartI
import QMA1D.PartIIScale

/-! Normalize the Part I energy reduction and propagate its decision thresholds. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

private theorem scalarlessXYZ_toMatrix {n : ℕ} (H : XYZChain n) :
    ({ H with scalar := 0 } : XYZChain n).toMatrix = H.toMatrix - (H.scalar : ℂ) • 1 := by
  let e := spinBasis 2 n
  let C := Matrix.reindexLinearEquiv ℂ ℂ e e
  let L : Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ :=
    ∑ i : Fin (n - 1), ∑ a : PauliAxis, (H.exchange i a : ℂ) • embedBond i (pauliMat a ⊗ₖ pauliMat a)
  let S : Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ :=
    ∑ i : Fin n, ∑ a : PauliAxis, (H.field i a : ℂ) • embedSite i (pauliMat a)
  change C (((0 : ℝ) : ℂ) • 1 + L + S) = C ((H.scalar : ℂ) • 1 + L + S) - (H.scalar : ℂ) • 1
  have hOne : C 1 = 1 := by dsimp only [C]; simp [Matrix.reindexLinearEquiv_apply, Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  simp only [Complex.ofReal_zero, zero_smul, zero_add, map_add, map_smul, hOne]
  abel

/-- Scale the rounded Part I output after recording its scalar separately. -/
def normalizedPathInput (inp : HNNInput) (B : ℝ) : XYZChain (nPath inp.n) :=
  xyzChainScale (1 / B) { buildPathChain inp with scalar := 0 }

/-- The two thresholds after the scalar removal and normalization. -/
def normalizedPathThresholds (inp : HNNInput) (B : ℝ) : ℝ × ℝ :=
  ((inp.a + inp.δ / 4 - (buildPathChain inp).scalar) / B,
    (inp.b - inp.δ / 4 - (buildPathChain inp).scalar) / B)

theorem normalizedPathInput_energy (inp : HNNInput) {B : ℝ} (hB : 0 < B) :
    Emin (normalizedPathInput inp B).toMatrix =
      (Emin (buildPathChain inp).toMatrix - (buildPathChain inp).scalar) / B := by
  change Emin (xyzChainScale (1 / B) { buildPathChain inp with scalar := 0 }).toMatrix = _
  rw [xyzChainScale_toMatrix, scalarlessXYZ_toMatrix, sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg, smul_add, smul_smul,
    ← Complex.ofReal_mul, emin_affine _ (div_nonneg zero_le_one hB.le)]
  ring

theorem normalizedPathInput_bounds (inp : HNNInput) {B : ℝ} (hB : 1 ≤ B)
    (hEx : ∀ i a, |(buildPathChain inp).exchange i a| ≤ B)
    (hField : ∀ i a, |(buildPathChain inp).field i a| ≤ B) :
    (normalizedPathInput inp B).scalar = 0 ∧
      (∀ i a, |(normalizedPathInput inp B).exchange i a| ≤ 1) ∧
      (∀ i a, |(normalizedPathInput inp B).field i a| ≤ 1) := by
  have hB₀ : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hMul {x : ℝ} (hx : |x| ≤ B) : |(1 / B) * x| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (one_div_nonneg.mpr hB₀.le)]
    calc
      _ ≤ (1 / B) * B := mul_le_mul_of_nonneg_left hx (one_div_nonneg.mpr hB₀.le)
      _ = 1 := one_div_mul_cancel hB₀.ne'
  exact ⟨by simp [normalizedPathInput, xyzChainScale], fun i a => hMul (hEx i a),
    fun i a => hMul (hField i a)⟩

theorem normalizedPathThresholds_gap (inp : HNNInput) (B : ℝ) :
    (normalizedPathThresholds inp B).2 - (normalizedPathThresholds inp B).1 = inp.δ / (2 * B) := by
  unfold normalizedPathThresholds HNNInput.δ
  ring

theorem normalizedPathThresholds_preserve (inp : HNNInput) {B : ℝ} (hB : 0 < B) :
    (Emin inp.totalHamiltonian ≤ inp.a →
      Emin (normalizedPathInput inp B).toMatrix ≤ (normalizedPathThresholds inp B).1) ∧
    (inp.b ≤ Emin inp.totalHamiltonian →
      (normalizedPathThresholds inp B).2 ≤ Emin (normalizedPathInput inp B).toMatrix) := by
  have hPath := (thm_main_part1 inp).2
  obtain ⟨hLo, hHi⟩ := abs_lt.mp hPath
  rw [normalizedPathInput_energy inp hB]
  unfold normalizedPathThresholds
  constructor
  · intro h
    exact div_le_div_of_nonneg_right (by linarith) hB.le
  · intro h
    exact div_le_div_of_nonneg_right (by linarith) hB.le

end

end QMA1D
