import QMA1D.EncodedBlockCoordinates
import QMA1D.ReferenceVacuumSectors
import QMA1D.PartIIScale

/-! Apply the cubic second-order estimate to the physical reference chain. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 16384

/-- The basis-free second-order energy estimate for the reference chain.
The encoding columns may be supplied in any orthonormal coordinates on the ground space. -/
theorem referenceChain_secondOrder_energy {m d k : ℕ} [NeZero d] [NeZero k]
    (W : Matrix (ReferenceChainState m) (Fin d) ℂ)
    (hW : Wᴴ * W = 1) (hP : W * Wᴴ = referenceChainProjector m)
    (hCard : Fintype.card (ReferenceChainState m) = Fintype.card (Fin d ⊕ Fin k))
    (V₁ V₂ : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ)
    (hV₁ : V₁.IsHermitian) (hV₂ : V₂.IsHermitian)
    (hFirst : referenceChainProjector m * V₁ * referenceChainProjector m = 0)
    {ε L : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) (hL : 0 ≤ L)
    (hV₁Norm : ‖V₁‖ ≤ L) (hV₂Norm : ‖V₂‖ ≤ L)
    (hSmall : 2 * ε * L ≤ referenceChainGap / 4) :
    let V := (ε : ℂ) • V₁ + ((ε^2 : ℝ) : ℂ) • V₂
    let T := ((ε^2 : ℝ) : ℂ) • matrixPullback W
      (V₂ - V₁ * referenceChainReducedResolvent m * V₁)
    |Emin (referenceChainH0 m + V) - Emin T| ≤
      (8 * L^3 / referenceChainGap^2 + 6 * L^2 / referenceChainGap) * ε^3 := by
  intro V T
  haveI : Nonempty (Fin d ⊕ Fin k) := ⟨Sum.inl 0⟩
  let H₀ := referenceChainH0 m
  let P := referenceChainProjector m
  let R := referenceChainReducedResolvent m
  obtain ⟨U, hU, hUU, hUW⟩ := isometry_complete_columns (γ := Fin k) W hW hCard
  let Z := U.submatrix id Sum.inr
  have hUZ : Matrix.fromCols W Z = U := by
    ext i (j | j) : 1
    · exact (congrArg (fun A : Matrix (ReferenceChainState m) (Fin d) ℂ => A i j) hUW).symm
    · rfl
  have hIsoBlocks : Matrix.fromBlocks (Wᴴ * W) (Wᴴ * Z) (Zᴴ * W) (Zᴴ * Z) = 1 := by
    rw [← Matrix.fromRows_mul_fromCols, ← Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, hUZ, hU]
  have hWZ : Wᴴ * Z = 0 := by
    ext i j : 1
    have h := congrArg (fun M : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℂ => M (.inl i) (.inr j)) hIsoBlocks
    simpa [Matrix.fromBlocks, Matrix.one_apply, Matrix.zero_apply] using h
  have hZ : Zᴴ * Z = 1 := by
    ext i j : 1
    have h := congrArg (fun M : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℂ => M (.inr i) (.inr j)) hIsoBlocks
    simpa [Matrix.fromBlocks, Matrix.one_apply] using h
  have hComplete : W * Wᴴ + Z * Zᴴ = 1 := by
    rw [← Matrix.fromCols_mul_fromRows, ← Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, hUZ, hUU]
  change W * Wᴴ = P at hP
  have hPW : P * W = W := by rw [← hP, Matrix.mul_assoc, hW, Matrix.mul_one]
  have hPZ : P * Z = 0 := by rw [← hP, Matrix.mul_assoc, hWZ, Matrix.mul_zero]
  have hWP : Wᴴ * P = Wᴴ := by rw [← hP, ← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hH₀ : H₀.IsHermitian := (referenceChainH0_posSemidef m).isHermitian
  have hHW : H₀ * W = 0 := by
    calc
      _ = H₀ * (P * W) := by rw [hPW]
      _ = _ := by rw [← Matrix.mul_assoc, referenceChainH0_mul_projector, Matrix.zero_mul]
  have hWH : Wᴴ * H₀ = 0 := by simpa only [Matrix.conjTranspose_mul, hH₀.eq,
    Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose hHW
  let A₂ := matrixPullback W V₂
  let B₁ := Wᴴ * V₁ * Z
  let B₂ := Wᴴ * V₂ * Z
  let C₀ := matrixPullback Z H₀
  let C₁ := matrixPullback Z V₁
  let C₂ := matrixPullback Z V₂
  have hFirst₀ : matrixPullback W V₁ = 0 := by
    calc
      _ = (Wᴴ * P) * V₁ * (P * W) := by rw [hWP, hPW]; rfl
      _ = Wᴴ * (P * V₁ * P) * W := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [show P * V₁ * P = 0 from hFirst, Matrix.mul_zero, Matrix.zero_mul]
  have hBlock (A : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ) (hA : A.IsHermitian) :
      matrixPullback U A = blockHerm (matrixPullback W A) (Wᴴ * A * Z) (matrixPullback Z A) := by
    rw [← hUZ, matrixPullback_fromCols, blockHerm]
    simp only [Matrix.conjTranspose_mul, hA.eq, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hBlock₀ : matrixPullback U H₀ = blockHerm (0 : Matrix (Fin d) (Fin d) ℂ) 0 C₀ := by
    rw [hBlock _ hH₀, matrixPullback_eq_mul, hWH, Matrix.zero_mul, Matrix.zero_mul]
  have hBlock₁ : matrixPullback U V₁ = blockHerm 0 B₁ C₁ := by rw [hBlock _ hV₁, hFirst₀]
  have hBlock₂ : matrixPullback U V₂ = blockHerm A₂ B₂ C₂ := hBlock _ hV₂
  have hGapC : (C₀ - (referenceChainGap : ℂ) • 1).PosSemidef := by
    have h := (referenceChainH0_gap m).conjTranspose_mul_mul_same Z
    change (matrixPullback Z (H₀ - (referenceChainGap : ℂ) • (1 - P))).PosSemidef at h
    have hOne : matrixPullback Z 1 = 1 := by rw [matrixPullback_eq_mul, Matrix.mul_one, hZ]
    have hZero : matrixPullback Z P = 0 := by rw [matrixPullback_eq_mul, Matrix.mul_assoc, hPZ, Matrix.mul_zero]
    simpa only [map_sub, map_smul, hOne, hZero, sub_zero] using h
  have hg : 0 < referenceChainGap := by norm_num [referenceChainGap]
  have hCUnit : IsUnit C₀ := (response_inverse_bound_of_gap C₀ hg hGapC).1
  have hHZ : H₀ * Z = Z * C₀ := by
    calc
      _ = (W * Wᴴ + Z * Zᴴ) * (H₀ * Z) := by rw [hComplete, Matrix.one_mul]
      _ = W * (Wᴴ * H₀ * Z) + Z * C₀ := by
        simp only [Matrix.add_mul, C₀, matrixPullback_eq_mul, Matrix.mul_assoc]
      _ = _ := by rw [hWH, Matrix.zero_mul, Matrix.mul_zero, zero_add]
  have hRZ : R * Z = Z * C₀⁻¹ := referenceChainReducedResolvent_mul_embed Z C₀ hHZ hPZ hCUnit
  have hBZ : B₁ᴴ = Zᴴ * V₁ * W := by
    simp only [B₁, Matrix.conjTranspose_mul, hV₁.eq, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hAct : V₁ * W = Z * B₁ᴴ := by
    calc
      _ = (W * Wᴴ + Z * Zᴴ) * (V₁ * W) := by rw [hComplete, Matrix.one_mul]
      _ = W * matrixPullback W V₁ + Z * B₁ᴴ := by
        simp only [Matrix.add_mul, hBZ, matrixPullback_eq_mul, Matrix.mul_assoc]
      _ = _ := by rw [hFirst₀, Matrix.mul_zero, zero_add]
  have hSecond : matrixPullback W (V₁ * R * V₁) = B₁ * C₀⁻¹ * B₁ᴴ := by
    calc
      _ = Wᴴ * V₁ * (R * (V₁ * W)) := by simp only [matrixPullback_eq_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [hAct, ← Matrix.mul_assoc R, hRZ]
        simp only [B₁, Matrix.mul_assoc]
  have hT : T = ((ε^2 : ℝ) : ℂ) • (A₂ - B₁ * C₀⁻¹ * B₁ᴴ) := by
    change ((ε^2 : ℝ) : ℂ) • matrixPullback W (V₂ - V₁ * R * V₁) = _
    rw [map_sub, hSecond]
  have hV₁' : ‖blockHerm 0 B₁ C₁‖ ≤ L := by
    rw [← hBlock₁]
    exact (matrixPullback_norm_le_of_unitary U V₁ hU hUU).trans hV₁Norm
  have hV₂' : ‖blockHerm A₂ B₂ C₂‖ ≤ L := by
    rw [← hBlock₂]
    exact (matrixPullback_norm_le_of_unitary U V₂ hU hUU).trans hV₂Norm
  have hEnergy : Emin (H₀ + V) =
      Emin (blockHerm 0 0 C₀ + ((ε : ℂ) • blockHerm 0 B₁ C₁ +
        ((ε^2 : ℝ) : ℂ) • blockHerm A₂ B₂ C₂)) := by
    rw [← emin_isometric_coordinates U (H₀ + V) hU hUU]
    simp only [map_add, map_smul, hBlock₀, V, hBlock₁, hBlock₂]
  rw [hEnergy, hT]
  exact secondOrder_ground_energy_cubic A₂ B₁ B₂ C₀ C₁ C₂
    (matrixPullback_isHermitian _ hV₂) (matrixPullback_isHermitian _ hV₁)
    (matrixPullback_isHermitian _ hV₂) hε hε₁ hg hL hGapC hV₁' hV₂' hSmall

end

end QMA1D
