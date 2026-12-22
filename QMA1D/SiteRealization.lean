import QMA1D.SiteTerminalBounds
import QMA1D.SiteProductSupport
import QMA1D.MediatorPhysical

/-! Physical realization of the bare data–auxiliary site square. -/

namespace QMA1D

open Matrix
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

private theorem siteSquareOne_expand {κ : Type*} [Fintype κ] [DecidableEq κ]
    (m : ℕ) (f : ℕ → ℂ) (t : ℝ) (A : Matrix κ κ ℂ) :
    let F := centralOccupationLadder m f
    siteSquareOne f (t : ℂ) A =
      ((Fᴴ * F) ⊗ₖ 1) + (t : ℂ) • (Fᴴ ⊗ₖ A + F ⊗ₖ Aᴴ) +
        ((t ^ 2 : ℝ) : ℂ) • (1 ⊗ₖ (Aᴴ * A)) := by
  dsimp only
  simp only [siteSquareOne, siteBoundary, conjTranspose_add, conjTranspose_smul, conjTranspose_kronecker,
    conjTranspose_one, Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
    smul_smul, ← pow_two, one_pow, Complex.ofReal_pow, smul_add]
  abel

private theorem reindex_prodComm_kronecker {ι κ : Type*} (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    Matrix.reindex (Equiv.prodComm ι κ) (Equiv.prodComm ι κ) (A ⊗ₖ B) = B ⊗ₖ A := by
  ext ⟨i, k⟩ ⟨j, l⟩
  exact mul_comm (A k l) (B i j)

private theorem sitePullback_eq_compress {D d : ℕ} (W : Isometry D d) (H : Matrix (Fin D) (Fin D) ℂ) :
    matrixPullback W.mat H = compress W H := rfl

set_option maxRecDepth 4096 in
private theorem dataAuxBoundary_pullback {q : ℕ} (w : Fin q → ℝ) (hw : ∀ i, 0 < w i)
    (p : Fin 7) (a : Fin q) (t : ℝ) :
    matrixPullback (W_data.mat ⊗ₖ (W_aux w hw).mat) (dataAuxBoundary p a t) =
      (t : ℂ) • (contactA ⊗ₖ (auxLadderF w hw a)ᴴ + contactAᴴ ⊗ₖ auxLadderF w hw a) :=
  dataAuxBoundary_compression w hw p a t

private abbrev AuxSpin := Fin (2 ^ 63)
private abbrev AuxLevel := Fin 64
private abbrev DataSpin := Fin 128
private abbrev DataLevel := Fin 8

attribute [local irreducible] W_aux W_data auxLadderF centralOccupationLadder auxSiteLadder contactA

private abbrev auxParentCode : Isometry (2 ^ 63) 64 := W_aux auxWeights auxWeights_pos

private theorem auxSite_fields_exists :
    ∃ c : ℝ × (Fin 63 → ℝ),
      compress auxParentCode (auxLongitudinalFields c.1 c.2) =
        (centralOccupationLadder 63 auxSiteLadder)ᴴ * centralOccupationLadder 63 auxSiteLadder := by
  rw [auxSiteLadder_eq_physical]
  obtain ⟨c₀, c, hc⟩ := W_aux_ladder_square_lift (by decide : 2 ≤ 63)
    auxWeights auxWeights_pos auxWeights_inj 0
  exact ⟨⟨c₀, c⟩, hc⟩

/-- Fixed longitudinal coefficients for the auxiliary contribution `F†F`. -/
def auxSiteSquareFields : ℝ × (Fin 63 → ℝ) := Classical.choose auxSite_fields_exists

theorem auxSiteSquareFields_compression :
    compress auxParentCode (auxLongitudinalFields auxSiteSquareFields.1 auxSiteSquareFields.2) =
      (centralOccupationLadder 63 auxSiteLadder)ᴴ * centralOccupationLadder 63 auxSiteLadder :=
  Classical.choose_spec auxSite_fields_exists

private abbrev auxDataParent : Matrix (AuxSpin × DataSpin) (AuxLevel × DataLevel) ℂ :=
  auxParentCode.mat ⊗ₖ W_data.mat

private def dataAuxBareSquare (p : Fin 7) (t : ℝ) :
    Matrix (DataSpin × AuxSpin) (DataSpin × AuxSpin) ℂ :=
  1 ⊗ₖ auxLongitudinalFields auxSiteSquareFields.1 auxSiteSquareFields.2 + dataAuxBoundary p 0 t +
    ((t ^ 2 : ℝ) : ℂ) • (dataContactSquareChain.toMatrix ⊗ₖ 1)

/-- The auxiliary fields, boundary bond, and data square in occupation-first order. -/
def auxSitePhysicalSquareOne (p : Fin 7) (t : ℝ) :
    Matrix (AuxSpin × DataSpin) (AuxSpin × DataSpin) ℂ :=
  Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (dataAuxBareSquare p t)

set_option maxRecDepth 4096 in
theorem auxSitePhysicalSquareOne_compression (p : Fin 7) (t : ℝ) :
    matrixPullback auxDataParent (auxSitePhysicalSquareOne p t) =
      siteSquareOne (m := 63) auxSiteLadder (t : ℂ) contactA := by
  let F := centralOccupationLadder 63 auxSiteLadder
  let E := Equiv.prodComm DataLevel AuxLevel
  let P := W_data.mat ⊗ₖ auxParentCode.mat
  have hP : Matrix.reindex (Equiv.prodComm DataSpin AuxSpin) E P = auxDataParent := by
    ext ⟨i, r⟩ ⟨j, s⟩
    exact mul_comm _ _
  have haux : matrixPullback auxParentCode.mat
      (auxLongitudinalFields auxSiteSquareFields.1 auxSiteSquareFields.2) = Fᴴ * F := by
    rw [sitePullback_eq_compress auxParentCode]
    exact auxSiteSquareFields_compression
  have hdata : matrixPullback W_data.mat dataContactSquareChain.toMatrix = contactAᴴ * contactA := by
    rw [sitePullback_eq_compress W_data]
    exact dataContactSquare_compression
  have hcross : matrixPullback P (dataAuxBoundary p 0 t) =
      (t : ℂ) • (contactA ⊗ₖ Fᴴ + contactAᴴ ⊗ₖ F) := by
    rw [show F = auxLadderF auxWeights auxWeights_pos 0 from auxSiteLadder_eq_physical]
    exact dataAuxBoundary_pullback auxWeights auxWeights_pos p 0 t
  rw [← hP, auxSitePhysicalSquareOne, matrixPullback_reindex]
  have hbare : matrixPullback P (dataAuxBareSquare p t) =
      1 ⊗ₖ (Fᴴ * F) + (t : ℂ) • (contactA ⊗ₖ Fᴴ + contactAᴴ ⊗ₖ F) +
        ((t ^ 2 : ℝ) : ℂ) • ((contactAᴴ * contactA) ⊗ₖ 1) := by
    rw [dataAuxBareSquare, map_add, map_add, map_smul, hcross]
    unfold P
    rw [matrixPullback_kronecker, matrixPullback_kronecker, matrixPullback_isometry_one,
      matrixPullback_isometry_one, haux, hdata]
  rw [hbare, siteSquareOne_expand]
  let L := Matrix.reindexLinearEquiv ℂ ℂ E E
  change L (1 ⊗ₖ (Fᴴ * F) + (t : ℂ) • (contactA ⊗ₖ Fᴴ + contactAᴴ ⊗ₖ F) +
      ((t ^ 2 : ℝ) : ℂ) • ((contactAᴴ * contactA) ⊗ₖ 1)) = _
  simp only [map_add, map_smul, L, Matrix.coe_reindexLinearEquiv, E, reindex_prodComm_kronecker, F]

private def exchangePortFactors {ι κ : Type*} : Equiv.Perm (ι × (ι × κ)) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private theorem reindex_exchangePortFactors {ι κ ρ μ : Type*}
    (V : Matrix ι κ ℂ) (U : Matrix ρ μ ℂ) :
    Matrix.reindex exchangePortFactors exchangePortFactors (V ⊗ₖ (V ⊗ₖ U)) = V ⊗ₖ (V ⊗ₖ U) := by
  ext ⟨r, s, i⟩ ⟨a, b, j⟩
  change V s b * (V r a * U i j) = V r a * (V s b * U i j)
  exact mul_left_comm _ _ _

private abbrev auxDataTwoParent : Matrix (AuxSpin × (AuxSpin × DataSpin)) (AuxLevel × (AuxLevel × DataLevel)) ℂ :=
  auxParentCode.mat ⊗ₖ auxDataParent

/-- The two physical bare squares on a data block with two attached auxiliaries. -/
def auxSitePhysicalSquareTwo (p q : Fin 7) (t : ℝ) :
    Matrix (AuxSpin × (AuxSpin × DataSpin)) (AuxSpin × (AuxSpin × DataSpin)) ℂ :=
  Matrix.reindex exchangePortFactors exchangePortFactors
    ((1 : Matrix AuxSpin AuxSpin ℂ) ⊗ₖ auxSitePhysicalSquareOne p t) +
      (1 : Matrix AuxSpin AuxSpin ℂ) ⊗ₖ auxSitePhysicalSquareOne q t

theorem auxSitePhysicalSquareTwo_compression (p q : Fin 7) (t : ℝ) :
    matrixPullback auxDataTwoParent (auxSitePhysicalSquareTwo p q t) =
      siteSquareTwo (m := 63) auxSiteLadder (t : ℂ) contactA := by
  let e : Equiv.Perm (AuxSpin × (AuxSpin × DataSpin)) := exchangePortFactors
  let d : Equiv.Perm (AuxLevel × (AuxLevel × DataLevel)) := exchangePortFactors
  let H := siteSquareOne (m := 63) auxSiteLadder (t : ℂ) contactA
  have hlift (j : Fin 7) : matrixPullback auxDataTwoParent
      ((1 : Matrix AuxSpin AuxSpin ℂ) ⊗ₖ auxSitePhysicalSquareOne j t) = 1 ⊗ₖ H := by
    change matrixPullback (auxParentCode.mat ⊗ₖ auxDataParent) _ = _
    rw [matrixPullback_kronecker, matrixPullback_isometry_one, auxSitePhysicalSquareOne_compression]
  have hswap : Matrix.reindex e d auxDataTwoParent = auxDataTwoParent :=
    reindex_exchangePortFactors auxParentCode.mat W_data.mat
  have hleft := matrixPullback_reindex e d auxDataTwoParent
    ((1 : Matrix AuxSpin AuxSpin ℂ) ⊗ₖ auxSitePhysicalSquareOne p t)
  rw [hswap, hlift] at hleft
  unfold auxSitePhysicalSquareTwo
  rw [map_add, hleft, hlift]
  rfl



private theorem bareSite_kronecker_isHermitian {ι κ : Type*}
    {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A ⊗ₖ B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA.eq, hB.eq]

private theorem bareSiteContact_isHermitian (p : Fin 7) (axis : PauliAxis) (a b : ℝ) :
    (((a : ℂ) • 1) + (b : ℂ) • dataQubitPauli p axis).IsHermitian := by
  have hD : (dataQubitPauli p axis).IsHermitian :=
    (localMatrix_isHermitian _ _ (pauliMat_isHermitian axis)).reindex _
  exact (Matrix.isHermitian_one.smul (Complex.conj_ofReal a)).add
    (hD.smul (Complex.conj_ofReal b))

theorem auxSitePhysicalSquareOne_isHermitian (p : Fin 7) (t : ℝ) :
    (auxSitePhysicalSquareOne p t).IsHermitian := by
  have hX : (((2 : ℂ) • 1) + (5 / 4 : ℂ) • dataQubitPauli p .X).IsHermitian := by
    simpa only [Complex.ofReal_ofNat, Complex.ofReal_div] using bareSiteContact_isHermitian p .X 2 (5 / 4)
  have hY : ((1 : Matrix DataSpin DataSpin ℂ) + (3 / 4 : ℂ) • dataQubitPauli p .Y).IsHermitian := by
    simpa only [Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_div, one_smul] using
      bareSiteContact_isHermitian p .Y 1 (3 / 4)
  have hBoundary : (dataAuxBoundary p (0 : Fin 63) t).IsHermitian := by
    exact ((bareSite_kronecker_isHermitian hX (physicalQubitOperator_isHermitian _ pauliX_hermitian)).add
      (bareSite_kronecker_isHermitian hY (physicalQubitOperator_isHermitian _ pauliY_hermitian))).smul
      (Complex.conj_ofReal t)
  unfold auxSitePhysicalSquareOne dataAuxBareSquare
  apply Matrix.IsHermitian.reindex
  exact ((bareSite_kronecker_isHermitian Matrix.isHermitian_one
    (auxLongitudinalFields_isHermitian auxSiteSquareFields.1 auxSiteSquareFields.2)).add hBoundary).add
    ((bareSite_kronecker_isHermitian dataContactSquareChain.toMatrix_isHermitian Matrix.isHermitian_one).smul
      (Complex.conj_ofReal (t ^ 2)))

theorem auxSitePhysicalSquareTwo_isHermitian (p q : Fin 7) (t : ℝ) :
    (auxSitePhysicalSquareTwo p q t).IsHermitian := by
  unfold auxSitePhysicalSquareTwo
  exact ((bareSite_kronecker_isHermitian Matrix.isHermitian_one
    (auxSitePhysicalSquareOne_isHermitian p t)).reindex _).add
    (bareSite_kronecker_isHermitian Matrix.isHermitian_one (auxSitePhysicalSquareOne_isHermitian q t))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- Uniform physical norms for the one-port and two-port bare site squares. -/
theorem auxSitePhysicalSquare_uniform_norm_bound :
    ∃ B > (0 : ℝ), ∀ (p q : Fin 7) (t : ℝ), 0 ≤ t → t ≤ 1 →
      opNorm (auxSitePhysicalSquareOne p t) ≤ B ∧ opNorm (auxSitePhysicalSquareTwo p q t) ≤ B := by
  have hBound (p : Fin 7) : ∃ C > (0 : ℝ), ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      opNorm (auxSitePhysicalSquareOne p t) ≤ C := by
    have hc : Continuous fun t : ℝ => dataAuxBareSquare p t := by
      simp only [dataAuxBareSquare, dataAuxBoundary]
      fun_prop
    have hn : Continuous fun t : ℝ => opNorm (dataAuxBareSquare p t) := by
      simp_rw [operatorNorm_eq_l2]
      exact hc.norm
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hn).bddAbove
    refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), fun t ht ht₁ => ?_⟩
    rw [auxSitePhysicalSquareOne, operatorNorm_reindex]
    exact (hC ⟨t, ⟨ht, ht₁⟩, rfl⟩).trans (le_max_right _ _)
  choose C hC hBd using hBound
  let B := ∑ p : Fin 7, C p
  have hCB (p : Fin 7) : C p ≤ B :=
    Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ p)
  have hB : 0 < B := (hC 0).trans_le (hCB 0)
  refine ⟨2 * B, by positivity, fun p q t ht ht₁ => ⟨?_, ?_⟩⟩
  · exact ((hBd p t ht ht₁).trans (hCB p)).trans (by linarith only [hB])
  · unfold auxSitePhysicalSquareTwo
    refine (operatorNorm_add_le _ _).trans ?_
    rw [operatorNorm_reindex]
    calc
      _ ≤ C p + C q := add_le_add
        ((operatorNorm_one_kronecker_le (auxSitePhysicalSquareOne p t)).trans (hBd p t ht ht₁))
        ((operatorNorm_one_kronecker_le (auxSitePhysicalSquareOne q t)).trans (hBd q t ht ht₁))
      _ ≤ 2 * B := by rw [two_mul]; exact add_le_add (hCB p) (hCB q)

/-- The physical squares obey the (t^{128}) bound after parent and recurrence compression. -/
theorem auxSite_physical_terminal_bound :
    ∃ C > (0 : ℝ), ∀ (p q : Fin 7) (t : ℝ), 0 ≤ t → t ≤ 1 →
      let W₁ := siteNormalizedTransfer (siteTransferOne (m := 63) auxSiteLadder (t : ℂ) contactA)
      let W₂ := siteNormalizedTransfer (siteTransferTwo (m := 63) auxSiteLadder (t : ℂ) contactA)
      let H₁ := W₁ᴴ * matrixPullback auxDataParent (auxSitePhysicalSquareOne p t) * W₁
      let H₂ := W₂ᴴ * matrixPullback auxDataTwoParent (auxSitePhysicalSquareTwo p q t) * W₂
      (matLe 0 H₁ ∧ matLe H₁ (((C * t ^ 128 : ℝ) : ℂ) • 1)) ∧
      (matLe 0 H₂ ∧ matLe H₂ (((C * t ^ 128 : ℝ) : ℂ) • 1)) := by
  obtain ⟨C, hC, h⟩ := auxSite_compressed_terminal_bound
  refine ⟨C, hC, fun p q t h₀ h₁ => ?_⟩
  simpa only [auxSitePhysicalSquareOne_compression, auxSitePhysicalSquareTwo_compression] using h t h₀ h₁

end
end QMA1D
