import QMA1D.ResponsePhysicalOperator
import QMA1D.ResponseChartData
import QMA1D.MediatorPathSupport

/-! The six single-excitation source channels and their exact Pauli controls. -/

namespace QMA1D

open Matrix Complex
open scoped Kronecker Matrix.Norms.L2Operator

noncomputable section

/-- The non-vacuum configurations of a ten-spin mediator. -/
abbrev ResponseMediatorExcited := {v : SpinConfig 2 10 // v ≠ 0}

abbrev ResponseExcitedTriplet := SpinConfig 2 3 × (ResponseMediatorExcited × SpinConfig 2 3)

/-- Split the excited response space into the full left core, the excited mediator, and the
full right core, in that order. -/
def responseExcitedTripletEquiv : ResponseExcitedState ≃ ResponseExcitedTriplet where
  toFun x := (x.val (Sum.inl (0 : Fin 2)),
    (⟨x.val (Sum.inr (0 : Fin 1)), x.property⟩, x.val (Sum.inl (1 : Fin 2))))
  invFun v := ⟨fun b =>
    match b with
    | .inl c => if c = 0 then v.1 else v.2.2
    | .inr _ => v.2.1.val, v.2.1.property⟩
  left_inv x := by
    apply Subtype.ext
    funext b
    cases b with
    | inl c => fin_cases c <;> rfl
    | inr e =>
        have h : e = 0 := Subsingleton.elim _ _
        subst e
        rfl
  right_inv v := rfl

theorem responseMediatorExcited_card : Fintype.card ResponseMediatorExcited = 1023 := by
  rw [Fintype.card_subtype_compl (fun v : SpinConfig 2 10 => v = 0)]
  simp [SpinConfig, Fintype.card_pi]

theorem responseExcitedState_card : Fintype.card ResponseExcitedState = 65472 := by
  rw [Fintype.card_congr responseExcitedTripletEquiv]
  simp [ResponseExcitedTriplet, SpinConfig, Fintype.card_pi]

/-- The physical mediator sites selected in the six-channel response certificate. -/
def responseActiveSite : Fin 6 ↪ Fin 10 :=
  ⟨![0, 1, 3, 5, 7, 9], by decide⟩

/-- Real transverse controls in physical axes. -/
def responseRealAxis : Fin 6 → PauliAxis := ![.X, .X, .Z, .Z, .X, .Z]

/-- Imaginary transverse controls in physical axes. -/
def responseImagAxis : Fin 6 → PauliAxis := ![.Y, .Y, .Y, .X, .Y, .Y]

def responseImagSign : Fin 6 → ℂ := ![1, 1, -1, 1, 1, -1]

theorem responseRealControl_rotates (j : Fin 6) :
    matrixPullback (mediatorAxisFrame (referenceSiteAxis (responseActiveSite j)))
      (pauliMat (responseRealAxis j)) = pauliX := by
  rw [mediatorAxisFrame_pauli]
  fin_cases j <;> rfl

theorem responseImagControl_rotates (j : Fin 6) :
    matrixPullback (mediatorAxisFrame (referenceSiteAxis (responseActiveSite j)))
      (responseImagSign j • pauliMat (responseImagAxis j)) = pauliY := by
  rw [map_smul, mediatorAxisFrame_pauli]
  fin_cases j <;> simp [responseImagSign, responseImagAxis, responseActiveSite,
    referenceSiteAxis, referencePairAxis, mediatorFramePauli, pauliMat]

theorem responseRealControl_column (j : Fin 6) :
    (matrixPullback (mediatorAxisFrame (referenceSiteAxis (responseActiveSite j)))
      (pauliMat (responseRealAxis j))).mulVec (Pi.single 0 1) = Pi.single 1 1 := by
  rw [responseRealControl_rotates]
  ext i
  fin_cases i <;> simp [pauliX]

theorem responseImagControl_column (j : Fin 6) :
    (matrixPullback (mediatorAxisFrame (referenceSiteAxis (responseActiveSite j)))
      (responseImagSign j • pauliMat (responseImagAxis j))).mulVec (Pi.single 0 1) = Pi.single 1 I := by
  rw [responseImagControl_rotates]
  ext i
  fin_cases i <;> simp [pauliY]

/-- A single excited mediator spin in the rotated computational basis. -/
def responseSingleFlip (j : Fin 6) : ResponseMediatorExcited :=
  ⟨Function.update (0 : SpinConfig 2 10) (responseActiveSite j) 1, by
    intro h
    have hh := congrFun h (responseActiveSite j)
    simp only [Function.update_self, Pi.zero_apply] at hh
    exact (by decide : (1 : Fin 2) ≠ 0) hh⟩

private theorem response_lifted_flip {A : Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ}
    (hA : ∀ i, A i 0 = if i = 1 then c else 0) (j : Fin 6)
    (x : SpinConfig 2 10) :
    liftSite (responseActiveSite j) A x 0 = if x = (responseSingleFlip j).val then c else 0 := by
  let q := responseActiveSite j
  rw [liftSite_apply_spectators]
  change (if (∀ k : {k : Fin 10 // k ≠ q}, x k = 0) then A (x q) 0 else 0) =
    if x = Function.update (0 : SpinConfig 2 10) q 1 then c else 0
  rw [hA]
  have hFlip : ((∀ k : {k : Fin 10 // k ≠ q}, x k = 0) ∧ x q = 1) ↔
      x = Function.update (0 : SpinConfig 2 10) q 1 := by
    constructor
    · rintro ⟨hOther, hAt⟩
      funext k
      by_cases hk : k = q
      · subst k
        simpa only [Function.update_self] using hAt
      · rw [Function.update_of_ne hk]
        exact hOther ⟨k, hk⟩
    · rintro rfl
      exact ⟨fun k => Function.update_of_ne k.property _ _, Function.update_self _ _ _⟩
  simp only [ite_and, ← hFlip]

/-- The basis column created by the real physical field on the rotated mediator vacuum. -/
theorem responseRealControl_mediatorSource (j : Fin 6) (x : SpinConfig 2 10) :
    matrixPullback responseMediatorFrame
      (liftSite (responseActiveSite j) (pauliMat (responseRealAxis j))) x 0 =
      if x = (responseSingleFlip j).val then 1 else 0 := by
  rw [responseMediatorFrame, matrixPullback_liftSite _
    (fun q => mediatorAxisFrame_adjoint_mul (referenceSiteAxis q)), responseRealControl_rotates]
  exact response_lifted_flip (by intro i; fin_cases i <;> simp [pauliX]) j x

/-- The imaginary physical field creates the same basis column with phase I. -/
theorem responseImagControl_mediatorSource (j : Fin 6) (x : SpinConfig 2 10) :
    matrixPullback responseMediatorFrame
      (liftSite (responseActiveSite j) (responseImagSign j • pauliMat (responseImagAxis j))) x 0 =
      if x = (responseSingleFlip j).val then I else 0 := by
  rw [responseMediatorFrame, matrixPullback_liftSite _
    (fun q => mediatorAxisFrame_adjoint_mul (referenceSiteAxis q)), responseImagControl_rotates]
  exact response_lifted_flip (by intro i; fin_cases i <;> simp [pauliY]) j x

theorem responseSingleFlip_injective : Function.Injective responseSingleFlip := by
  intro j k h
  by_contra hn
  have hjk : responseActiveSite j ≠ responseActiveSite k := fun he => hn (responseActiveSite.injective he)
  have he := congrFun (congrArg Subtype.val h) (responseActiveSite j)
  change (Function.update (0 : SpinConfig 2 10) (responseActiveSite j) 1) (responseActiveSite j) =
    (Function.update (0 : SpinConfig 2 10) (responseActiveSite k) 1) (responseActiveSite j) at he
  rw [Function.update_self, Function.update_of_ne hjk] at he
  exact (by decide : (1 : Fin 2) ≠ 0) he

/-- The six computational basis columns corresponding to the selected mediator flips. -/
def responseFlipMatrix : Matrix ResponseMediatorExcited (Fin 6) ℂ :=
  fun x j => if x = responseSingleFlip j then 1 else 0

theorem responseFlipMatrix_isometry : responseFlipMatrixᴴ * responseFlipMatrix = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, responseFlipMatrix, apply_ite, star_one, star_zero]
  rw [Finset.sum_eq_single (responseSingleFlip i)]
  · simp [Matrix.one_apply, responseSingleFlip_injective.eq_iff]
  · intro x _ hx
    simp [hx]
  · simp

private def responseSourceTripletOrder : (Fin 6 × (Fin 2 × Fin 2)) ≃ (Fin 2 × (Fin 6 × Fin 2)) where
  toFun w := (w.2.1, w.1, w.2.2)
  invFun w := (w.2.1, w.1, w.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Read the certificate's column order of channel followed by the two logical bits. -/
def responseSourceColumnEquiv : Fin 24 ≃ (Fin 2 × (Fin 6 × Fin 2)) :=
  (finProdFinEquiv : Fin 6 × Fin 4 ≃ Fin 24).symm.trans
    ((Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4).symm).trans
      responseSourceTripletOrder)

theorem responseSourceColumnEquiv_apply (j : Fin 6) (a b : Fin 2) :
    responseSourceColumnEquiv (responseGramIndex j (finProdFinEquiv (a, b))) = (a, j, b) := by
  have h : responseGramIndex j (finProdFinEquiv (a, b)) = finProdFinEquiv (j, finProdFinEquiv (a, b)) := by
    apply Fin.ext
    change 4 * j.val + (finProdFinEquiv (a, b)).val = (finProdFinEquiv (a, b)).val + 4 * j.val
    omega
  rw [h]
  simp [responseSourceColumnEquiv, responseSourceTripletOrder]

/-- Stack the six columns of mediator flips with a copy of the ground doublet on each core. -/
def responseSource (W : Matrix (SpinConfig 2 3) (Fin 2) ℂ) : Matrix ResponseExcitedState (Fin 24) ℂ :=
  (W ⊗ₖ (responseFlipMatrix ⊗ₖ W)).submatrix responseExcitedTripletEquiv responseSourceColumnEquiv

theorem responseSource_apply (W : Matrix (SpinConfig 2 3) (Fin 2) ℂ)
    (x : ResponseExcitedState) (j : Fin 6) (a b : Fin 2) :
    responseSource W x (responseGramIndex j (finProdFinEquiv (a, b))) =
      W (x.val (Sum.inl (0 : Fin 2))) a *
        (responseFlipMatrix ⟨x.val (Sum.inr (0 : Fin 1)), x.property⟩ j *
          W (x.val (Sum.inl (1 : Fin 2))) b) := by
  rw [responseSource, Matrix.submatrix_apply, responseSourceColumnEquiv_apply]
  rfl

theorem responseSource_isometry (W : Matrix (SpinConfig 2 3) (Fin 2) ℂ)
    (hW : Wᴴ * W = 1) : (responseSource W)ᴴ * responseSource W = 1 := by
  have hi : (W ⊗ₖ (responseFlipMatrix ⊗ₖ W))ᴴ * (W ⊗ₖ (responseFlipMatrix ⊗ₖ W)) = 1 := by
    simp only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hW,
      responseFlipMatrix_isometry, Matrix.one_kronecker_one]
  rw [responseSource, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hi,
    Matrix.submatrix_one_equiv]

/-- One exact core ground encoding in spin-configuration coordinates. The source construction
also applies to the calibrated choice of logical basis. -/
def responseCoreEncoding : Matrix (SpinConfig 2 3) (Fin 2) ℂ :=
  coreGroundCode.mat.submatrix (spinBasis 2 3) (Equiv.refl (Fin 2))

theorem responseCoreEncoding_isometry : responseCoreEncodingᴴ * responseCoreEncoding = 1 := by
  rw [responseCoreEncoding, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    coreGroundCode.is_iso, Matrix.submatrix_one_equiv]

theorem responseCoreEncoding_ground : referenceShiftedCore * responseCoreEncoding = 0 := by
  rw [referenceShiftedCore, responseCoreEncoding, Matrix.submatrix_mul_equiv, coreGroundCode_annihilated]
  rfl

end
end QMA1D
