import QMA1D.Step1_DataBlock
import QMA1D.WeightedCode

/-! The boundary term coupling the physical data and auxiliary factors of a site. -/

namespace QMA1D

open Matrix Complex
open scoped Kronecker

/-- Compression by a rectangular matrix, as a linear map on observables. -/
noncomputable def matrixPullback {ι κ : Type*} [Fintype ι]
    (W : Matrix ι κ ℂ) : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ where
  toFun O := Wᴴ * O * W
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c A := by simp [Matrix.mul_smul, Matrix.smul_mul]

theorem matrixPullback_kronecker {ι κ ρ μ : Type*} [Fintype ι] [Fintype ρ]
    (W : Matrix ι κ ℂ) (V : Matrix ρ μ ℂ) (A : Matrix ι ι ℂ) (B : Matrix ρ ρ ℂ) :
    matrixPullback (W ⊗ₖ V) (A ⊗ₖ B) = matrixPullback W A ⊗ₖ matrixPullback V B := by
  change (W ⊗ₖ V)ᴴ * (A ⊗ₖ B) * (W ⊗ₖ V) = (Wᴴ * A * W) ⊗ₖ (Vᴴ * B * V)
  rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]

theorem matrixPullback_reindex {ι κ ρ μ : Type*} [Fintype ι] [Fintype ρ]
    (e : ι ≃ ρ) (d : κ ≃ μ) (W : Matrix ι κ ℂ) (H : Matrix ι ι ℂ) :
    matrixPullback (Matrix.reindex e d W) (Matrix.reindex e e H) =
      Matrix.reindex d d (matrixPullback W H) := by
  change (Matrix.reindex e d W)ᴴ * Matrix.reindex e e H * Matrix.reindex e d W =
    Matrix.reindex d d (Wᴴ * H * W)
  rw [Matrix.conjTranspose_reindex]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

theorem matrixPullback_isometry_one {D d : ℕ} (W : Isometry D d) :
    matrixPullback W.mat 1 = 1 := by
  change W.matᴴ * (1 : Matrix (Fin D) (Fin D) ℂ) * W.mat = 1
  rw [Matrix.mul_one, W.is_iso]

private theorem matrixPullback_adjoint {ι κ : Type*} [Fintype ι]
    (W : Matrix ι κ ℂ) (A : Matrix ι ι ℂ) :
    matrixPullback W Aᴴ = (matrixPullback W A)ᴴ := by
  change Wᴴ * Aᴴ * W = (Wᴴ * A * W)ᴴ
  simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem pauliX_ladder : pauliX = σMinus + σMinusᴴ := by
  rw [← σPlus_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliX, σMinus, σPlus]

private theorem pauliY_ladder : pauliY = (-I : ℂ) • σMinus + I • σMinusᴴ := by
  rw [← σPlus_eq_conjTranspose]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [pauliY, σMinus, σPlus]

theorem auxPauliX_compression {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j) (p : Fin q) :
    compress (W_aux w hw) (physicalQubitOperator p pauliX) =
      auxLadderF w hw p + (auxLadderF w hw p)ᴴ := by
  change matrixPullback (W_aux w hw).mat (physicalQubitOperator p pauliX) = _
  rw [pauliX_ladder, map_add, map_add, physicalQubitOperator_adjoint, matrixPullback_adjoint]
  rfl

theorem auxPauliY_compression {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j) (p : Fin q) :
    compress (W_aux w hw) (physicalQubitOperator p pauliY) =
      (-I : ℂ) • auxLadderF w hw p + I • (auxLadderF w hw p)ᴴ := by
  change matrixPullback (W_aux w hw).mat (physicalQubitOperator p pauliY) = _
  rw [pauliY_ladder, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
    physicalQubitOperator_adjoint, matrixPullback_adjoint]
  rfl

/-- The AI-12 boundary bond and its auxiliary endpoint field in data-then-auxiliary order. -/
noncomputable def dataAuxBoundary {q : ℕ} (p : Fin 7) (a : Fin q) (t : ℝ) :
    Matrix (Fin 128 × Fin (2 ^ q)) (Fin 128 × Fin (2 ^ q)) ℂ :=
  (t : ℂ) •
    (((2 : ℂ) • 1 + (5 / 4 : ℂ) • dataQubitPauli p .X) ⊗ₖ physicalQubitOperator a pauliX +
      (1 + (3 / 4 : ℂ) • dataQubitPauli p .Y) ⊗ₖ physicalQubitOperator a pauliY)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Compression of the physical boundary term gives the cross term of the
site square, using the lowering matrix of the actual weighted code. -/
theorem dataAuxBoundary_compression {q : ℕ} (w : Fin q → ℝ) (hw : ∀ j, 0 < w j)
    (p : Fin 7) (a : Fin q) (t : ℝ) :
    let T := W_data.mat ⊗ₖ (W_aux w hw).mat
    let F := auxLadderF w hw a
    Tᴴ * dataAuxBoundary p a t * T = (t : ℂ) • (contactA ⊗ₖ Fᴴ + contactAᴴ ⊗ₖ F) := by
  dsimp only
  let V : Matrix (Fin (2 ^ q)) (Fin (q + 1)) ℂ := (W_aux w hw).mat
  let F : Matrix (Fin (q + 1)) (Fin (q + 1)) ℂ := auxLadderF w hw a
  change matrixPullback (W_data.mat ⊗ₖ V) (dataAuxBoundary p a t) =
    (t : ℂ) • (contactA ⊗ₖ Fᴴ + contactAᴴ ⊗ₖ F)
  have hI : matrixPullback W_data.mat 1 = 1 := matrixPullback_isometry_one W_data
  have hP (axis : PauliAxis) :
      matrixPullback W_data.mat (dataQubitPauli p axis) = compressedPauli axis :=
    dataQubitPauli_compression p axis
  have hX : matrixPullback V (physicalQubitOperator a pauliX) = F + Fᴴ :=
    auxPauliX_compression w hw a
  have hY : matrixPullback V (physicalQubitOperator a pauliY) = (-I : ℂ) • F + I • Fᴴ :=
    auxPauliY_compression w hw a
  have hHerm (axis : PauliAxis) : (compressedPauli axis)ᴴ = compressedPauli axis := by
    rw [← dataQubitPauli_compression p axis]
    apply (compress_hermitian W_data ?_).eq
    exact (localMatrix_isHermitian _ _ (pauliMat_isHermitian axis)).reindex _
  simp only [dataAuxBoundary, map_add, map_smul, matrixPullback_kronecker, hI, hP, hX, hY]
  apply congrArg ((t : ℂ) • ·)
  simp only [contactA, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    hHerm]
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul,
    Complex.star_def, map_add, map_div₀, map_mul, map_ofNat, Complex.conj_I, mul_neg]
  ring

end QMA1D
