import QMA1D.CoreFieldMap
import QMA1D.EncodedGroundGap

/-! The exact physical core ground code and its operator gap. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder

noncomputable section

/-- The lowest level of the three-qubit core, in the interval (−5, −4). -/
def coreGroundLevel : ℝ := Classical.choose physicalCoreXYZ_groundDoublet

theorem coreGroundLevel_spec :
    coreGroundLevel ∈ Set.Ioo (-5 : ℝ) (-4) ∧ coreCubic coreGroundLevel = 0 ∧
      (Finset.univ.val.map physicalCoreXYZ.toMatrix_isHermitian.eigenvalues).count coreGroundLevel = 2 ∧
      ∀ x ∈ Finset.univ.val.map physicalCoreXYZ.toMatrix_isHermitian.eigenvalues,
        x = coreGroundLevel ∨ 2 < x - coreGroundLevel :=
  Classical.choose_spec physicalCoreXYZ_groundDoublet

/-- The two columns of the normalized, physical ground doublet. -/
def coreGroundCode : Isometry (2 ^ 3) 2 where
  mat := physicalCoreEncoding coreGroundLevel
  is_iso := physicalCoreEncoding_isometry coreGroundLevel

/-- The shifted core annihilates both encoded states. -/
theorem coreGroundCode_annihilated :
    (physicalCoreXYZ.toMatrix - (coreGroundLevel : ℂ) • 1) * coreGroundCode.mat = 0 := by
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  change physicalCoreXYZ.toMatrix * physicalCoreEncoding coreGroundLevel -
    (coreGroundLevel : ℂ) • physicalCoreEncoding coreGroundLevel = _
  rw [physicalCoreEncoding_eigen coreGroundLevel_spec.1.2 coreGroundLevel_spec.2.1, sub_self]

private theorem physicalCore_ground_gap {g : ℝ} (hg : 0 ≤ g) (hg₂ : g ≤ 2) :
    (physicalCoreXYZ.toMatrix - (coreGroundLevel : ℂ) • 1 -
      (g : ℂ) • coreGroundCode.perpProj).PosSemidef := by
  let hA := physicalCoreXYZ.toMatrix_isHermitian
  have hSpec (i : Fin (2 ^ 3)) :
      hA.eigenvalues i = coreGroundLevel ∨ coreGroundLevel + g ≤ hA.eigenvalues i := by
    have hi : hA.eigenvalues i ∈ Finset.univ.val.map hA.eigenvalues :=
      Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    rcases coreGroundLevel_spec.2.2.2 _ hi with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  have hc : (Finset.univ.filter fun i => hA.eigenvalues i = coreGroundLevel).card = Fintype.card (Fin 2) := by
    have h := coreGroundLevel_spec.2.2.1
    rw [Multiset.count_map, ← Finset.filter_val] at h
    simpa only [Finset.card, Fintype.card_fin, eq_comm (a := coreGroundLevel)] using h
  have hw : physicalCoreXYZ.toMatrix * coreGroundCode.mat =
      (coreGroundLevel : ℂ) • coreGroundCode.mat :=
    physicalCoreEncoding_eigen coreGroundLevel_spec.1.2 coreGroundLevel_spec.2.1
  exact encodedGroundGap physicalCoreXYZ.toMatrix hA coreGroundCode.mat hg hSpec hc coreGroundCode.is_iso hw

/-- The physical core is bounded below by the ground energy plus two times the complement projector. -/
theorem physicalCore_groundGap :
    (physicalCoreXYZ.toMatrix - (coreGroundLevel : ℂ) • 1 -
      (2 : ℂ) • coreGroundCode.perpProj).PosSemidef :=
  physicalCore_ground_gap (by norm_num : (0 : ℝ) ≤ 2) le_rfl

/-- The two columns span the entire kernel of the shifted physical core. -/
theorem physicalCore_groundKernel :
    LinearMap.ker (physicalCoreXYZ.toMatrix - (coreGroundLevel : ℂ) • 1).mulVecLin =
      LinearMap.range coreGroundCode.mat.mulVecLin := by
  let W := coreGroundCode.mat
  let P := W * Wᴴ
  let Q : Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℂ := 1 - P
  let L := physicalCoreXYZ.toMatrix - (coreGroundLevel : ℂ) • 1
  have hPP : P * P = P := by
    simp only [P]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, show Wᴴ * W = 1 from coreGroundCode.is_iso, Matrix.one_mul]
  have hPH : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hQQ : Qᴴ * Q = Q := by
    change (1 - P)ᴴ * (1 - P) = 1 - P
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH, Matrix.sub_mul,
      Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP, sub_self, sub_zero]
  have hRayleigh (v : Fin (2 ^ 3) → ℂ) : rayleigh Q v = vecNormSq (Q.mulVec v) := by
    unfold rayleigh vecNormSq
    rw [innerVec_mulVec_conjTranspose, Matrix.mulVec_mulVec, hQQ]
  ext v
  change L.mulVec v = 0 ↔ ∃ z, W.mulVec z = v
  constructor
  · intro hv
    have h := matLe_of_posSemidef_sub physicalCore_groundGap v
    change rayleigh ((↑(2 : ℝ) : ℂ) • Q) v ≤ rayleigh L v at h
    rw [rayleigh_real_smul, hRayleigh, show rayleigh L v = 0 by simp [rayleigh, hv, innerVec]] at h
    have hz : Q.mulVec v = 0 := vecNormSq_eq_zero (by linarith [vecNormSq_nonneg (Q.mulVec v)])
    change (1 - P).mulVec v = 0 at hz
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hz
    refine ⟨Wᴴ.mulVec v, ?_⟩
    rw [Matrix.mulVec_mulVec]
    exact (sub_eq_zero.mp hz).symm
  · rintro ⟨z, rfl⟩
    rw [Matrix.mulVec_mulVec, show L * W = 0 from coreGroundCode_annihilated, Matrix.zero_mulVec]

/-- The three physical control fields generate every traceless field on the actual ground doublet. -/
theorem coreGroundFieldMatrix_isUnit : IsUnit (physicalCoreFieldMatrix coreGroundLevel) :=
  physicalCoreFieldMatrix_isUnit coreGroundLevel_spec.1.2

theorem physicalCore_Emin : Emin physicalCoreXYZ.toMatrix = coreGroundLevel := by
  let H := physicalCoreXYZ.toMatrix
  let a := coreGroundLevel
  let W := coreGroundCode.mat
  let v : Fin (2 ^ 3) → ℂ := fun i => W i 0
  have hn : vecNormSq v = 1 := by
    have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 0 0) coreGroundCode.is_iso
    have hInner : innerVec v v = 1 := by
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, ite_true, innerVec, v, W] using h
    simp [vecNormSq, hInner]
  have hw : H * W = (a : ℂ) • W :=
    physicalCoreEncoding_eigen coreGroundLevel_spec.1.2 coreGroundLevel_spec.2.1
  have hVec : H.mulVec v = (a : ℂ) • v := by
    funext j
    exact congrArg (fun M : Matrix (Fin (2 ^ 3)) (Fin 2) ℂ => M j 0) hw
  have hRay : rayleigh H v = a := by
    unfold rayleigh
    rw [hVec, innerVec_smul_right]
    change (innerVec v v).re = 1 at hn
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hn, mul_one]
  have hPos : (H - (a : ℂ) • 1).PosSemidef := by
    simpa using physicalCore_ground_gap (g := 0) le_rfl (by norm_num)
  have hLower (ψ : Fin (2 ^ 3) → ℂ) (hψ : vecNormSq ψ = 1) : a ≤ rayleigh H ψ := by
    have h := (Complex.nonneg_iff.mp (hPos.dotProduct_mulVec_nonneg ψ)).1
    change 0 ≤ rayleigh (H - (a : ℂ) • 1) ψ at h
    rw [rayleigh_sub, rayleigh_real_smul] at h
    have hOne : rayleigh 1 ψ = 1 := by simpa only [rayleigh, Matrix.one_mulVec, vecNormSq] using hψ
    rw [hOne, mul_one] at h
    exact sub_nonneg.mp h
  change Emin H = a
  unfold Emin
  exact le_antisymm (csInf_le ⟨a, by rintro _ ⟨ψ, hψ, rfl⟩; exact hLower ψ hψ⟩ ⟨v, hn, hRay.symm⟩)
    (le_csInf ⟨a, v, hn, hRay.symm⟩ (by rintro _ ⟨ψ, hψ, rfl⟩; exact hLower ψ hψ))

end
end QMA1D
