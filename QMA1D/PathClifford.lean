import QMA1D.PathLocalOperators

/-! The block-uniform Clifford conjugation of the ordered AI-12 path. -/

namespace QMA1D

open Matrix Complex
open scoped Kronecker

noncomputable section

private def cliffordRaw : SubblockKind → Matrix (Fin 2) (Fin 2) ℂ
  | .oddSite => !![1, -1; 1, 1]
  | .evenSite => !![1, I; I, 1]
  | .oddMed => 1
  | .evenMed => !![1, 0; 0, I]

private def cliffordWeight : SubblockKind → ℝ
  | .oddSite | .evenSite => 2
  | .oddMed | .evenMed => 1

private def cliffordScale : SubblockKind → ℝ
  | .oddSite | .evenSite => Real.sqrt 2 / 2
  | .oddMed | .evenMed => 1

/-- Single-qubit unitaries implementing the signed rotations of Part I. -/
def pathCliffordUnitary (b : SubblockKind) : Matrix (Fin 2) (Fin 2) ℂ :=
  (cliffordScale b : ℂ) • cliffordRaw b

private theorem clifford_scale_identity (b : SubblockKind) :
    ((cliffordScale b : ℂ) * (cliffordScale b : ℂ)) * (cliffordWeight b : ℂ) = 1 := by
  have hs : (Real.sqrt (2 : ℝ) / 2) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h : (cliffordScale b) ^ 2 * cliffordWeight b = 1 := by
    cases b <;> norm_num [cliffordScale, cliffordWeight, hs]
  rw [← pow_two]
  exact_mod_cast h

private theorem clifford_raw_adjoint_mul (b : SubblockKind) :
    (cliffordRaw b)ᴴ * cliffordRaw b = (cliffordWeight b : ℂ) • 1 := by
  cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [cliffordRaw, cliffordWeight, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Complex.star_def, Complex.I_sq]

private theorem clifford_raw_conjugates (b : SubblockKind) (a : PauliAxis) :
    cliffordRaw b * pauliMat a * (cliffordRaw b)ᴴ =
      (cliffordWeight b : ℂ) • (((cliffordPerm b a).sign : ℂ) • pauliMat (cliffordPerm b a).axis) := by
  cases b <;> cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [cliffordRaw, cliffordWeight, cliffordPerm, pauliMat, pauliX, pauliY, pauliZ,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Complex.star_def, Complex.I_sq] <;> ring

theorem pathCliffordUnitary_adjoint_mul (b : SubblockKind) :
    (pathCliffordUnitary b)ᴴ * pathCliffordUnitary b = 1 := by
  simp only [pathCliffordUnitary, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, clifford_raw_adjoint_mul]
  rw [smul_smul, smul_smul, clifford_scale_identity, one_smul]

theorem pathCliffordUnitary_mul_adjoint (b : SubblockKind) :
    pathCliffordUnitary b * (pathCliffordUnitary b)ᴴ = 1 :=
  mul_eq_one_comm.mp (pathCliffordUnitary_adjoint_mul b)

theorem pathCliffordUnitary_conjugates (b : SubblockKind) (a : PauliAxis) :
    pathCliffordUnitary b * pauliMat a * (pathCliffordUnitary b)ᴴ =
      ((cliffordPerm b a).sign : ℂ) • pauliMat (cliffordPerm b a).axis := by
  simp only [pathCliffordUnitary, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    Matrix.smul_mul, Matrix.mul_smul, clifford_raw_conjugates]
  rw [smul_smul, smul_smul, clifford_scale_identity, one_smul]

/-- Classify a block by the parity of its data site or its mediator edge. -/
def pathBlockKind {n : ℕ} : PathParentBlock n → SubblockKind
  | .inl i => if pathSiteIsOdd i then .oddSite else .evenSite
  | .inr (.inl e) => if pathSiteIsOdd (bondLeft e) then .oddMed else .evenMed
  | .inr (.inr (e, rightSide)) =>
      if pathSiteIsOdd (if rightSide then bondRight e else bondLeft e) then .oddSite else .evenSite

/-- Read the block's rotation at a position of the ordered qubit path. -/
def pathQubitKind {n : ℕ} (hn : 1 ≤ n) (j : Fin (nPath n)) : SubblockKind :=
  pathBlockKind ((pathParentQubitEquiv hn).symm j).1

theorem pathQubitKind_apply {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n)
    (j : Fin (pathParentBlockLength b)) :
    pathQubitKind hn (pathParentQubitEquiv hn ⟨b, j⟩) = pathBlockKind b := by
  unfold pathQubitKind
  rw [Equiv.symm_apply_apply]

private def cliffordFactor {N : ℕ} (kind : Fin N → SubblockKind) (j : Fin N) :
    Matrix (Fin 2) (Fin 2) ℂ := (pathCliffordUnitary (kind j))ᴴ

private theorem cliffordFactor_isometry {N : ℕ} (kind : Fin N → SubblockKind) (j : Fin N) :
    (cliffordFactor kind j)ᴴ * cliffordFactor kind j = 1 := by
  rw [cliffordFactor, Matrix.conjTranspose_conjTranspose, pathCliffordUnitary_mul_adjoint]

/-- Conjugate the ordered path by the product of the specified single-qubit unitaries. -/
def pathCliffordConjugation {N : ℕ} (kind : Fin N → SubblockKind) :
    Matrix (SpinConfig 2 N) (SpinConfig 2 N) ℂ →ₗ[ℂ] Matrix (SpinConfig 2 N) (SpinConfig 2 N) ℂ :=
  matrixPullback (siteTensor (cliffordFactor kind))

private theorem emin_unitary_pullback {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W A : Matrix ι ι ℂ) (hW : Wᴴ * W = 1) (hWW : W * Wᴴ = 1) :
    Emin (matrixPullback W A) = Emin A := by
  have hNorm (v : ι → ℂ) : vecNormSq (W.mulVec v) = vecNormSq v := by
    unfold vecNormSq
    rw [innerVec_mulVec_conjTranspose, Matrix.mulVec_mulVec, hW, Matrix.one_mulVec]
  have hRayleigh (v : ι → ℂ) : rayleigh (matrixPullback W A) v = rayleigh A (W.mulVec v) := by
    unfold rayleigh
    change (innerVec v ((Wᴴ * A * W).mulVec v)).re = _
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, innerVec_conjTranspose_mulVec,
      Matrix.conjTranspose_conjTranspose]
  unfold Emin
  congr 1
  ext z
  constructor
  · rintro ⟨v, hv, hz⟩
    exact ⟨W.mulVec v, (hNorm v).trans hv, hz.trans (hRayleigh v)⟩
  · rintro ⟨v, hv, hz⟩
    let x := Wᴴ.mulVec v
    have hx : W.mulVec x = v := by
      change W.mulVec (Wᴴ.mulVec v) = _
      rw [Matrix.mulVec_mulVec, hWW, Matrix.one_mulVec]
    exact ⟨x, (hNorm x).symm.trans (hx ▸ hv), hz.trans (hx ▸ (hRayleigh x).symm)⟩

theorem pathCliffordConjugation_energy {N : ℕ} (kind : Fin N → SubblockKind)
    (A : Matrix (SpinConfig 2 N) (SpinConfig 2 N) ℂ) :
    Emin (pathCliffordConjugation kind A) = Emin A := by
  let W := siteTensor (cliffordFactor kind)
  have hW : Wᴴ * W = 1 := siteTensor_isometry _ (cliffordFactor_isometry kind)
  exact emin_unitary_pullback W A hW (mul_eq_one_comm.mp hW)

theorem liftSite_eq_embedSite {d N : ℕ} (j : Fin N) (A : Matrix (Fin d) (Fin d) ℂ) :
    liftSite (ι := fun _ => Fin d) j A = embedSite j A := by
  classical
  ext x y
  rw [liftSite_apply_spectators]
  simp only [embedSite, localMatrix, Matrix.of_apply, Subtype.forall, Finset.mem_singleton]

/-- The product conjugation sends each field to its signed rotated Pauli axis. -/
theorem pathCliffordConjugation_field {N : ℕ} (kind : Fin N → SubblockKind) (j : Fin N) (a : PauliAxis) :
    pathCliffordConjugation kind (embedSite j (pauliMat a)) =
      ((cliffordPerm (kind j) a).sign : ℂ) • embedSite j (pauliMat (cliffordPerm (kind j) a).axis) := by
  rw [← liftSite_eq_embedSite, pathCliffordConjugation,
    matrixPullback_liftSite _ (cliffordFactor_isometry kind)]
  change liftSite (ι := fun _ => Fin 2) j
    ((pathCliffordUnitary (kind j))ᴴᴴ * pauliMat a * (pathCliffordUnitary (kind j))ᴴ) = _
  rw [Matrix.conjTranspose_conjTranspose, pathCliffordUnitary_conjugates, liftSite_smul, liftSite_eq_embedSite]

private theorem liftSitePair_smul_matrix {σ : Type*} [Fintype σ] [DecidableEq σ]
    {ι : σ → Type*} [∀ j, DecidableEq (ι j)] (p q : σ) (hpq : p ≠ q) (a : ℂ)
    (A : Matrix (ι p × ι q) (ι p × ι q) ℂ) :
    liftSitePair p q hpq (a • A) = a • liftSitePair p q hpq A := by
  unfold liftSitePair liftSiteSupport
  let e := (sitePairEquiv p q hpq ι).symm
  have h : Matrix.reindex e e (a • A) = a • Matrix.reindex e e A := rfl
  change Matrix.reindex _ _ (Matrix.reindex e e (a • A) ⊗ₖ _) = _
  rw [h, Matrix.smul_kronecker]
  rfl

/-- Each Pauli factor in a two-qubit term rotates at its own endpoint. -/
theorem pathCliffordConjugation_pair {N : ℕ} (kind : Fin N → SubblockKind)
    (p q : Fin N) (hpq : p ≠ q) (a b : PauliAxis) :
    pathCliffordConjugation kind (liftSitePair (ι := fun _ => Fin 2) p q hpq (pauliMat a ⊗ₖ pauliMat b)) =
      (((cliffordPerm (kind p) a).sign : ℂ) * ((cliffordPerm (kind q) b).sign : ℂ)) •
        liftSitePair (ι := fun _ => Fin 2) p q hpq
          (pauliMat (cliffordPerm (kind p) a).axis ⊗ₖ pauliMat (cliffordPerm (kind q) b).axis) := by
  rw [pathCliffordConjugation, liftSitePair_compression _ _ _ _ _ (cliffordFactor_isometry kind),
    matrixPullback_kronecker]
  have h (j : Fin N) (axis : PauliAxis) :
      matrixPullback (cliffordFactor kind j) (pauliMat axis) =
        ((cliffordPerm (kind j) axis).sign : ℂ) • pauliMat (cliffordPerm (kind j) axis).axis := by
    change (pathCliffordUnitary (kind j))ᴴᴴ * pauliMat axis * (pathCliffordUnitary (kind j))ᴴ = _
    rw [Matrix.conjTranspose_conjTranspose, pathCliffordUnitary_conjugates]
  rw [h p, h q, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, liftSitePair_smul_matrix]

/-- The rotation of a nearest-neighbor bond as used in the chain representation. -/
theorem pathCliffordConjugation_bond {N : ℕ} (kind : Fin N → SubblockKind) (e : Fin (N - 1))
    (a b : PauliAxis) :
    pathCliffordConjugation kind (embedBond e (pauliMat a ⊗ₖ pauliMat b)) =
      (((cliffordPerm (kind (bondLeft e)) a).sign : ℂ) * ((cliffordPerm (kind (bondRight e)) b).sign : ℂ)) •
        embedBond e (pauliMat (cliffordPerm (kind (bondLeft e)) a).axis ⊗ₖ
          pauliMat (cliffordPerm (kind (bondRight e)) b).axis) := by
  have he : bondLeft e ≠ bondRight e := by
    intro h
    have hv := congrArg Fin.val h
    change e.val = e.val + 1 at hv
    omega
  rw [← liftSitePair_embedBond e he, pathCliffordConjugation_pair, liftSitePair_embedBond]

/-- The left auxiliary and the first mediator spin occupy this bond. -/
def pathMediatorLeftBond {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) : Fin (nPath n - 1) :=
  ⟨(pathParentQubitEquiv hn ⟨.inr (.inr (e, false)), Fin.last 62⟩).val, by
    have h := (pathParentQubitEquiv_contacts hn e).2.1
    have h' := (pathParentQubitEquiv hn ⟨.inr (.inl e), 0⟩).isLt
    omega⟩

/-- The last mediator spin and the right auxiliary occupy this bond. -/
def pathMediatorRightBond {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) : Fin (nPath n - 1) :=
  ⟨(pathParentQubitEquiv hn ⟨.inr (.inl e), Fin.last 4095⟩).val, by
    have h := (pathParentQubitEquiv_contacts hn e).2.2.1
    have h' := (pathParentQubitEquiv hn ⟨.inr (.inr (e, true)), Fin.last 62⟩).isLt
    omega⟩

theorem pathMediatorLeftBond_endpoints {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) :
    bondLeft (pathMediatorLeftBond hn e) = pathParentQubitEquiv hn ⟨.inr (.inr (e, false)), Fin.last 62⟩ ∧
    bondRight (pathMediatorLeftBond hn e) = pathParentQubitEquiv hn ⟨.inr (.inl e), 0⟩ :=
  ⟨Fin.ext rfl, Fin.ext (pathParentQubitEquiv_contacts hn e).2.1⟩

theorem pathMediatorRightBond_endpoints {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) :
    bondLeft (pathMediatorRightBond hn e) = pathParentQubitEquiv hn ⟨.inr (.inl e), Fin.last 4095⟩ ∧
    bondRight (pathMediatorRightBond hn e) =
      pathParentQubitEquiv hn ⟨.inr (.inr (e, true)), Fin.last 62⟩ :=
  ⟨Fin.ext rfl, Fin.ext (pathParentQubitEquiv_contacts hn e).2.2.1⟩

/-- The left mixed-axis contact becomes XX on odd edges and YY on even edges. -/
theorem pathCliffordConjugation_mediatorLeft {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) :
    pathCliffordConjugation (pathQubitKind hn) (embedBond (pathMediatorLeftBond hn e) (pauliZ ⊗ₖ pauliX)) =
      if pathSiteIsOdd (bondLeft e)
      then embedBond (pathMediatorLeftBond hn e) (pauliX ⊗ₖ pauliX)
      else embedBond (pathMediatorLeftBond hn e) (pauliY ⊗ₖ pauliY) := by
  change pathCliffordConjugation (pathQubitKind hn)
    (embedBond (pathMediatorLeftBond hn e) (pauliMat .Z ⊗ₖ pauliMat .X)) = _
  rw [pathCliffordConjugation_bond, (pathMediatorLeftBond_endpoints hn e).1,
    (pathMediatorLeftBond_endpoints hn e).2, pathQubitKind_apply, pathQubitKind_apply]
  cases h : pathSiteIsOdd (bondLeft e) <;> simp [pathBlockKind, h, cliffordPerm, pauliMat]

/-- The right mixed-axis contact becomes YY on odd edges and minus XX on even edges. -/
theorem pathCliffordConjugation_mediatorRight {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) :
    pathCliffordConjugation (pathQubitKind hn) (embedBond (pathMediatorRightBond hn e) (pauliY ⊗ₖ pauliZ)) =
      if pathSiteIsOdd (bondLeft e)
      then embedBond (pathMediatorRightBond hn e) (pauliY ⊗ₖ pauliY)
      else -embedBond (pathMediatorRightBond hn e) (pauliX ⊗ₖ pauliX) := by
  change pathCliffordConjugation (pathQubitKind hn)
    (embedBond (pathMediatorRightBond hn e) (pauliMat .Y ⊗ₖ pauliMat .Z)) = _
  rw [pathCliffordConjugation_bond, (pathMediatorRightBond_endpoints hn e).1,
    (pathMediatorRightBond_endpoints hn e).2, pathQubitKind_apply, pathQubitKind_apply]
  cases h : pathSiteIsOdd (bondLeft e) <;> simp [pathBlockKind, pathSiteIsOdd_right, h, cliffordPerm, pauliMat]

/-- The instance-dependent Z fields on mediator spins stay fixed under the rotation. -/
theorem pathCliffordConjugation_mediatorField {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) (q : Fin medD) :
    pathCliffordConjugation (pathQubitKind hn)
      (embedSite (pathParentQubitEquiv hn ⟨.inr (.inl e), q⟩) pauliZ) =
      embedSite (pathParentQubitEquiv hn ⟨.inr (.inl e), q⟩) pauliZ := by
  change pathCliffordConjugation (pathQubitKind hn)
    (embedSite (pathParentQubitEquiv hn ⟨.inr (.inl e), q⟩) (pauliMat .Z)) = _
  rw [pathCliffordConjugation_field, pathQubitKind_apply]
  cases h : pathSiteIsOdd (bondLeft e) <;> simp [pathBlockKind, h, cliffordPerm, pauliMat]

/-- Matching-axis bonds remain matching when their two endpoints have the same rotation. -/
theorem pathCliffordConjugation_matchingBond {N : ℕ} (kind : Fin N → SubblockKind) (e : Fin (N - 1))
    (hKind : kind (bondLeft e) = kind (bondRight e)) (a : PauliAxis) :
    let b := (cliffordPerm (kind (bondLeft e)) a).axis
    pathCliffordConjugation kind (embedBond e (pauliMat a ⊗ₖ pauliMat a)) =
      embedBond e (pauliMat b ⊗ₖ pauliMat b) := by
  dsimp only
  rw [pathCliffordConjugation_bond, ← hKind]
  have h : ((cliffordPerm (kind (bondLeft e)) a).sign : ℂ) * ((cliffordPerm (kind (bondLeft e)) a).sign : ℂ) = 1 := by
    exact_mod_cast cliffordPerm_internal_matching (kind (bondLeft e)) a
  rw [h, one_smul]

theorem pathQubitKind_blockBond {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n)
    (e : Fin (pathParentBlockLength b - 1)) :
    pathQubitKind hn (bondLeft (pathBlockBond hn b e)) = pathBlockKind b ∧
      pathQubitKind hn (bondRight (pathBlockBond hn b e)) = pathBlockKind b := by
  rcases pathAdjacentBond_endpoints (pathBlockQubit hn b (bondLeft e)) (pathBlockQubit hn b (bondRight e))
    (pathParentQubitEquiv_neighbors hn b (bondLeft e) (bondRight e) rfl) with ⟨hl, hr⟩ | ⟨hl, hr⟩
  all_goals
    change bondLeft (pathBlockBond hn b e) = _ at hl
    change bondRight (pathBlockBond hn b e) = _ at hr
    rw [hl, hr]
    exact ⟨pathQubitKind_apply hn b _, pathQubitKind_apply hn b _⟩

theorem pathCliffordConjugation_one {N : ℕ} (kind : Fin N → SubblockKind) :
    pathCliffordConjugation kind 1 = 1 := by
  change (siteTensor (cliffordFactor kind))ᴴ * 1 * siteTensor (cliffordFactor kind) = 1
  rw [Matrix.mul_one, siteTensor_isometry _ (cliffordFactor_isometry kind)]

/-- Rotate a block-local XYZ chain after inserting it in the ordered path. -/
theorem pathCliffordConjugation_ordered_blockXYZ {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n)
    (H : XYZChain (pathParentBlockLength b)) :
    pathCliffordConjugation (pathQubitKind hn)
      (Matrix.reindex (pathPhysicalSpinEquiv hn) (pathPhysicalSpinEquiv hn)
        (liftSite (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)) b H.toMatrix)) =
      let rot := cliffordPerm (pathBlockKind b)
      (H.scalar : ℂ) • 1 +
        (∑ e : Fin (pathParentBlockLength b - 1), ∑ a : PauliAxis,
          (H.exchange e a : ℂ) •
            embedBond (pathBlockBond hn b e) (pauliMat (rot a).axis ⊗ₖ pauliMat (rot a).axis)) +
        (∑ q : Fin (pathParentBlockLength b), ∑ a : PauliAxis,
          ((H.field q a : ℂ) * ((rot a).sign : ℂ)) •
            embedSite (pathBlockQubit hn b q) (pauliMat (rot a).axis)) := by
  rw [pathOrdered_liftSite_XYZ]
  have hBond (e : Fin (pathParentBlockLength b - 1)) (a : PauliAxis) :
      pathCliffordConjugation (pathQubitKind hn)
        (embedBond (pathBlockBond hn b e) (pauliMat a ⊗ₖ pauliMat a)) =
        embedBond (pathBlockBond hn b e)
          (pauliMat (cliffordPerm (pathBlockKind b) a).axis ⊗ₖ
            pauliMat (cliffordPerm (pathBlockKind b) a).axis) := by
    obtain ⟨hl, hr⟩ := pathQubitKind_blockBond hn b e
    simpa only [hl] using pathCliffordConjugation_matchingBond (pathQubitKind hn) (pathBlockBond hn b e)
      (hl.trans hr.symm) a
  have hSite (q : Fin (pathParentBlockLength b)) : pathQubitKind hn (pathBlockQubit hn b q) = pathBlockKind b :=
    pathQubitKind_apply hn b q
  simp only [map_add, map_sum, map_smul, pathCliffordConjugation_one, hBond, pathCliffordConjugation_field,
    hSite, smul_smul]

/-- The ordered, rotated parent penalty is an explicit sum of XYZ exchange and single-qubit fields. -/
theorem pathCliffordConjugation_ordered_parent {n : ℕ} (hn : 1 ≤ n) :
    pathCliffordConjugation (pathQubitKind hn)
      (Matrix.reindex (pathPhysicalSpinEquiv hn) (pathPhysicalSpinEquiv hn) (pathParentHamiltonian n)) =
      ∑ b : PathParentBlock n,
        let H := pathParentBlockChain b
        let rot := cliffordPerm (pathBlockKind b)
        (H.scalar : ℂ) • 1 +
          (∑ e : Fin (pathParentBlockLength b - 1), ∑ a : PauliAxis,
            (H.exchange e a : ℂ) •
              embedBond (pathBlockBond hn b e) (pauliMat (rot a).axis ⊗ₖ pauliMat (rot a).axis)) +
          (∑ q : Fin (pathParentBlockLength b), ∑ a : PauliAxis,
            ((H.field q a : ℂ) * ((rot a).sign : ℂ)) •
              embedSite (pathBlockQubit hn b q) (pauliMat (rot a).axis)) := by
  let e := pathPhysicalSpinEquiv hn
  change pathCliffordConjugation (pathQubitKind hn) (Matrix.reindexLinearEquiv ℂ ℂ e e
    (∑ b, liftSite (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)) b
      (pathParentBlockChain b).toMatrix)) = _
  simp only [map_sum, Matrix.coe_reindexLinearEquiv, e, pathCliffordConjugation_ordered_blockXYZ]

end
end QMA1D
