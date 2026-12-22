import QMA1D.RotatedCore
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.Polynomial.RingDivision

/-! The exact eigenvalue multiplicities and the gap of the rotated core. -/

namespace QMA1D

open Matrix Polynomial

noncomputable section

private theorem realCore_charpoly_eval (x : ℝ) :
    rotatedCoreBlock.charpoly.eval x = coreCubic x := by
  have hs : Matrix.scalar (Fin 3) x = x • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.scalar, h]
  rw [Matrix.eval_charpoly, hs, rotatedCoreBlock_det]

private theorem realCore_charpoly_factor {a b c : ℝ}
    (ha : coreCubic a = 0) (hb : coreCubic b = 0) (hc : coreCubic c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    rotatedCoreBlock.charpoly = (X - C a) * (X - C b) * (X - C c) := by
  have hd (x : ℝ) (hx : coreCubic x = 0) : X - C x ∣ rotatedCoreBlock.charpoly :=
    dvd_iff_isRoot.mpr ((realCore_charpoly_eval x).trans hx)
  have hp {x y : ℝ} (h : x ≠ y) : IsCoprime (X - C x) (X - C y) :=
    isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero_of_ne h).isUnit
  have hdab := (hp hab).mul_dvd (hd a ha) (hd b hb)
  have hdabc := ((hp hac).mul_left (hp hbc)).mul_dvd hdab (hd c hc)
  apply eq_of_monic_of_dvd_of_natDegree_le
    (((monic_X_sub_C a).mul (monic_X_sub_C b)).mul (monic_X_sub_C c))
    rotatedCoreBlock.charpoly_monic hdabc
  simp [natDegree_mul, X_sub_C_ne_zero]

/-- Eigenvalues of the rotated core counted with multiplicity. -/
def rotatedCoreLevels : Multiset ℝ :=
  Finset.univ.val.map rotatedCoreXYZ.toMatrix_isHermitian.eigenvalues

private def coreLevels (a b c : ℝ) : Multiset ℝ :=
  ([-2, -2, a, b, c, a, b, c] : List ℝ)

private theorem polarized_charpoly :
    ((-2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).charpoly =
      (X - C (-2)) * (X - C (-2)) := by
  have h : (-2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal (fun _ => -2) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [h, Matrix.charpoly_diagonal, Fin.prod_univ_two]

private theorem rotatedCoreLevels_eq {a b c : ℝ}
    (ha : coreCubic a = 0) (hb : coreCubic b = 0) (hc : coreCubic c = 0)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : rotatedCoreLevels = coreLevels a b c := by
  have hBasis := Matrix.charpoly_reindex (rotatedCoreBasis.trans (spinBasis 2 3)).symm rotatedCoreXYZ.toMatrix
  rw [rotatedCoreXYZ_sector_blocks] at hBasis
  let L : Multiset ℂ := (coreLevels a b c).map Complex.ofReal
  have hFactor : rotatedCoreXYZ.toMatrix.charpoly = (L.map (fun t => X - C t)).prod := by
    rw [← hBasis, rotatedCoreBlocks, Matrix.charpoly_fromBlocks_zero₂₁, Matrix.charpoly_fromBlocks_zero₂₁,
      polarized_charpoly]
    change _ * ((rotatedCoreBlock.map Complex.ofRealHom).charpoly *
      (rotatedCoreBlock.map Complex.ofRealHom).charpoly) = _
    rw [Matrix.charpoly_map, realCore_charpoly_factor ha hb hc hab hac hbc]
    simp [L, coreLevels, mul_assoc]
  have hRoots : rotatedCoreXYZ.toMatrix.charpoly.roots = L := by
    rw [hFactor, roots_multiset_prod_X_sub_C]
  rw [rotatedCoreXYZ.toMatrix_isHermitian.roots_charpoly_eq_eigenvalues] at hRoots
  have hRe := congrArg (fun m : Multiset ℂ => m.map Complex.re) hRoots
  simpa [rotatedCoreLevels, L, Multiset.map_map, Function.comp_def] using hRe

/-- The two polarized states have energy −2, and each of the three distinct cubic roots occurs twice. -/
theorem rotatedCoreLevels_exact :
    ∃ a ∈ Set.Ioo (-5 : ℝ) (-4), ∃ b ∈ Set.Ioo (1 : ℝ) 2, ∃ c ∈ Set.Ioo (5 : ℝ) 6,
      coreCubic a = 0 ∧ rotatedCoreLevels = ([-2, -2, a, b, c, a, b, c] : List ℝ) := by
  obtain ⟨⟨a, ha, hp⟩, ⟨b, hb, hq⟩, ⟨c, hc, hr⟩⟩ := coreCubic_roots
  have hab : a < b := by linarith [ha.2, hb.1]
  have hac : a < c := by linarith [ha.2, hc.1]
  have hbc : b < c := by linarith [hb.2, hc.1]
  exact ⟨a, ha, b, hb, c, hc, hp, rotatedCoreLevels_eq hp hq hr hab.ne hac.ne hbc.ne⟩

/-- The lowest eigenvalue has multiplicity two, and every other level is more than two units above it. -/
theorem rotatedCore_groundDoublet :
    ∃ a ∈ Set.Ioo (-5 : ℝ) (-4), coreCubic a = 0 ∧ rotatedCoreLevels.count a = 2 ∧
      ∀ x ∈ rotatedCoreLevels, x = a ∨ 2 < x - a := by
  obtain ⟨a, ha, b, hb, c, hc, hp, he⟩ := rotatedCoreLevels_exact
  have ha₂ : a ≠ -2 := by linarith [ha.2]
  have hab : a ≠ b := by linarith [ha.2, hb.1]
  have hac : a ≠ c := by linarith [ha.2, hc.1]
  refine ⟨a, ha, hp, ?_, ?_⟩
  · rw [he]
    simp [Ne.symm ha₂, Ne.symm hab, Ne.symm hac]
  · intro x hx
    rw [he] at hx
    simp at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact Or.inl rfl | exact Or.inr (by linarith [ha.2, hb.1, hc.1])

end
end QMA1D
