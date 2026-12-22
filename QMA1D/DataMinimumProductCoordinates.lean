import QMA1D.DataMinimumCoordinateKernel
import QMA1D.DataMinimumBasisTransport

/-! The common kernel across a factored cut has product-basis coordinates. -/

namespace QMA1D

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

private theorem kronecker_one_mulVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (A : Matrix α α ℂ) (v : α × β → ℂ) (x : α × β) :
    ((A ⊗ₖ (1 : Matrix β β ℂ)).mulVec v) x = (A.mulVec fun y => v (y, x.2)) x.1 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem one_kronecker_mulVec {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (B : Matrix β β ℂ) (v : α × β → ℂ) (x : α × β) :
    (((1 : Matrix α α ℂ) ⊗ₖ B).mulVec v) x = (B.mulVec fun y => v (x.1, y)) x.2 := by
  classical
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private theorem isometry_range_fixed {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (W : Matrix ι κ ℂ) (hW : Wᴴ * W = 1) {v : ι → ℂ} (h : ∃ w, W.mulVec w = v) :
    (W * Wᴴ).mulVec v = v := by
  obtain ⟨w, rfl⟩ := h
  rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hW, Matrix.mul_one]

private theorem matrix_mul_isometry_of_kernel {ι κ : Type*} [Fintype ι] [Fintype κ]
    {A : Matrix ι ι ℂ} (W : Matrix ι κ ℂ) (hW : ∀ v, A.mulVec v = 0 ↔ ∃ w, W.mulVec w = v) :
    A * W = 0 := by
  apply Matrix.mulVec_injective
  funext w
  rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec]
  exact (hW _).mpr ⟨w, rfl⟩

private theorem productKernel_isometry_range
    {α β κ μ : Type*} [Fintype α] [Fintype β] [Fintype κ] [Fintype μ]
    [DecidableEq α] [DecidableEq β] [DecidableEq κ] [DecidableEq μ]
    {AL : Matrix α α ℂ} {AR : Matrix β β ℂ} (L : Matrix α κ ℂ) (R : Matrix β μ ℂ)
    (hL : Lᴴ * L = 1) (hR : Rᴴ * R = 1)
    (hL' : ∀ v, AL.mulVec v = 0 ↔ ∃ w, L.mulVec w = v)
    (hR' : ∀ v, AR.mulVec v = 0 ↔ ∃ w, R.mulVec w = v)
    (v : α × β → ℂ) :
    (AL ⊗ₖ (1 : Matrix β β ℂ)).mulVec v = 0 ∧ ((1 : Matrix α α ℂ) ⊗ₖ AR).mulVec v = 0 ↔
      ∃ w, (L ⊗ₖ R).mulVec w = v := by
  constructor
  · intro h
    let PL := L * Lᴴ
    let PR := R * Rᴴ
    have hPL (j : β) : PL.mulVec (fun i => v (i, j)) = fun i => v (i, j) := by
      apply isometry_range_fixed L hL
      apply (hL' _).mp
      funext i
      have hEntry := congrFun h.1 (i, j)
      rwa [kronecker_one_mulVec] at hEntry
    have hPR (i : α) : PR.mulVec (fun j => v (i, j)) = fun j => v (i, j) := by
      apply isometry_range_fixed R hR
      apply (hR' _).mp
      funext j
      have hEntry := congrFun h.2 (i, j)
      rwa [one_kronecker_mulVec] at hEntry
    have hLeft : (PL ⊗ₖ (1 : Matrix β β ℂ)).mulVec v = v := by
      funext x
      rw [kronecker_one_mulVec, hPL]
    have hRight : ((1 : Matrix α α ℂ) ⊗ₖ PR).mulVec v = v := by
      funext x
      rw [one_kronecker_mulVec, hPR]
    refine ⟨(L ⊗ₖ R)ᴴ.mulVec v, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    change (PL ⊗ₖ PR).mulVec v = v
    have hF : PL ⊗ₖ PR = (PL ⊗ₖ (1 : Matrix β β ℂ)) * ((1 : Matrix α α ℂ) ⊗ₖ PR) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    rw [hF, ← Matrix.mulVec_mulVec, hRight, hLeft]
  · rintro ⟨w, rfl⟩
    constructor
    · rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, matrix_mul_isometry_of_kernel L hL',
        Matrix.one_mul, Matrix.zero_kronecker, Matrix.zero_mulVec]
    · rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, matrix_mul_isometry_of_kernel R hR',
        Matrix.one_mul, Matrix.kronecker_zero, Matrix.zero_mulVec]

private theorem kronecker_isometry {α β κ μ : Type*} [Fintype α] [Fintype β]
    [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (L : Matrix α κ ℂ) (R : Matrix β μ ℂ) (hL : Lᴴ * L = 1) (hR : Rᴴ * R = 1) :
    (L ⊗ₖ R)ᴴ * (L ⊗ₖ R) = 1 := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hL, hR, Matrix.one_kronecker_one]

private theorem matrixPullback_one_of_isometry {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (W : Matrix α β ℂ) (hW : Wᴴ * W = 1) : matrixPullback W 1 = 1 := by
  change Wᴴ * (1 : Matrix α α ℂ) * W = 1
  rw [Matrix.mul_one, hW]

set_option maxHeartbeats 1500000 in
/-- If the entire code is the joint kernel of two segment penalties and one factored cut
penalty, full endpoint moment spans force the code to have dimension at most one. -/
theorem factoredCut_fullEndpointMoments_card_le_one {α β γ : Type*}
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (AL : Matrix α α ℂ) (AR : Matrix β β ℂ) (hAL : AL.IsHermitian) (hAR : AR.IsHermitian)
    (P : Matrix α α ℂ) (Q : Matrix β β ℂ) (hP : P.IsHermitian) (hQ : Q.IsHermitian)
    (hPQ : (P ⊗ₖ Q).PosSemidef)
    (OL : Matrix α α ℂ) (OR : Matrix β β ℂ)
    (C : Matrix (α × β) γ ℂ) (hC : Cᴴ * C = 1)
    (hRange : ∀ v, (∃ w, C.mulVec w = v) ↔
      (AL ⊗ₖ (1 : Matrix β β ℂ)).mulVec v = 0 ∧ ((1 : Matrix α α ℂ) ⊗ₖ AR).mulVec v = 0 ∧
        (P ⊗ₖ Q).mulVec v = 0)
    (hLeft : FullEndpointMoments (matrixPullback C (OL ⊗ₖ (1 : Matrix β β ℂ))))
    (hRight : FullEndpointMoments (matrixPullback C ((1 : Matrix α α ℂ) ⊗ₖ OR))) :
    Fintype.card γ ≤ 1 := by
  classical
  obtain ⟨L, hL, hLker⟩ := hermitianKernel_isometry AL hAL
  obtain ⟨R, hR, hRker⟩ := hermitianKernel_isometry AR hAR
  let κ := {i // hAL.eigenvalues i = 0}
  let μ := {i // hAR.eigenvalues i = 0}
  let I := L ⊗ₖ R
  have hI : Iᴴ * I = 1 := kronecker_isometry L R hL hR
  let A := matrixPullback L P
  let B := matrixPullback R Q
  have hA := matrixPullback_isHermitian L hP
  have hB := matrixPullback_isHermitian R hQ
  obtain ⟨U, hU, hUU, hDiag, UL, UR, hUL, hUR, hUProd⟩ := productCut_kernel_coordinates hA hB
  let p (x : κ × μ) := hA.eigenvalues x.1 = 0 ∨ hB.eigenvalues x.2 = 0
  let E := coordinateEmbedding p
  let W := (I * U) * E
  have hIU : (I * U)ᴴ * (I * U) = 1 := by
    rw [Matrix.conjTranspose_mul]
    calc
      _ = Uᴴ * (Iᴴ * I) * U := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hI, Matrix.mul_one, hU]
  have hW : Wᴴ * W = 1 := by
    change ((I * U) * E)ᴴ * ((I * U) * E) = 1
    rw [Matrix.conjTranspose_mul]
    calc
      _ = Eᴴ * ((I * U)ᴴ * (I * U)) * E := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hIU, Matrix.mul_one]; exact coordinateEmbedding_isometry p
  have hCut (w : κ × μ → ℂ) : (P ⊗ₖ Q).mulVec (I.mulVec (U.mulVec w)) = 0 ↔
      ∃ y, E.mulVec y = w := by
    rw [← matrixPullback_posSemidef_mulVec_zero_iff I hPQ, coordinateEmbedding_range p]
    change (matrixPullback (L ⊗ₖ R) (P ⊗ₖ Q)).mulVec (U.mulVec w) = 0 ↔ _
    rw [matrixPullback_kronecker, hDiag]
    simp only [p, not_or]
    exact ⟨fun h x hx => h x hx.1 hx.2, fun h x hx hy => h x ⟨hx, hy⟩⟩
  have hWrange (v : α × β → ℂ) : (∃ y, W.mulVec y = v) ↔ ∃ w, C.mulVec w = v := by
    rw [hRange v]
    constructor
    · rintro ⟨y, rfl⟩
      have hWy : W.mulVec y = I.mulVec (U.mulVec (E.mulVec y)) := by
        change ((I * U) * E).mulVec y = _
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      rw [hWy]
      have hPre := (productKernel_isometry_range L R hL hR hLker hRker
        (I.mulVec (U.mulVec (E.mulVec y)))).mpr ⟨U.mulVec (E.mulVec y), rfl⟩
      exact ⟨hPre.1, hPre.2, (hCut _).mpr ⟨y, rfl⟩⟩
    · rintro ⟨hAl, hAr, hPq⟩
      obtain ⟨z, hz⟩ := (productKernel_isometry_range L R hL hR hLker hRker v).mp ⟨hAl, hAr⟩
      let w := Uᴴ.mulVec z
      have hw : U.mulVec w = z := by change U.mulVec (Uᴴ.mulVec z) = z; rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
      obtain ⟨y, hy⟩ := (hCut w).mp (by rwa [hw, hz])
      refine ⟨y, ?_⟩
      change ((I * U) * E).mulVec y = v
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hy, hw, hz]
  have hWC (w : γ → ℂ) : ∃ y, W.mulVec y = C.mulVec w := (hWrange _).mpr ⟨w, rfl⟩
  have hCW (y : Subtype p → ℂ) : ∃ w, C.mulVec w = W.mulVec y := (hWrange _).mp ⟨y, rfl⟩
  have hLeft' := fullEndpointMoments_change_coordinates C W hC hW hCW hWC hLeft
  have hRight' := fullEndpointMoments_change_coordinates C W hC hW hCW hWC hRight
  let LL := L * UL
  let RR := R * UR
  have hLL : LLᴴ * LL = 1 := by
    change (L * UL)ᴴ * (L * UL) = 1
    rw [Matrix.conjTranspose_mul]
    calc
      _ = ULᴴ * (Lᴴ * L) * UL := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hL, Matrix.mul_one, hUL]
  have hRR : RRᴴ * RR = 1 := by
    change (R * UR)ᴴ * (R * UR) = 1
    rw [Matrix.conjTranspose_mul]
    calc
      _ = URᴴ * (Rᴴ * R) * UR := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hR, Matrix.mul_one, hUR]
  have hWU : W = (LL ⊗ₖ RR) * E := by
    change ((L ⊗ₖ R) * U) * E = _
    rw [hUProd, ← Matrix.mul_kronecker_mul]
  rw [hWU, ← matrixPullback_comp, matrixPullback_kronecker, matrixPullback_one_of_isometry RR hRR,
    coordinateEmbedding_pullback] at hLeft'
  rw [hWU, ← matrixPullback_comp, matrixPullback_kronecker, matrixPullback_one_of_isometry LL hLL,
    coordinateEmbedding_pullback] at hRight'
  have hOne := Fintype.card_le_one_iff_subsingleton.mpr
    (productDiagonalCode_endpointMoments_subsingleton p (matrixPullback LL OL) (matrixPullback RR OR) hLeft' hRight')
  let f := Wᴴ.mulVecLin.comp C.mulVecLin
  have hf : Function.Injective f := by
    intro x y he
    have h := congrArg (Matrix.mulVec W) he
    change W.mulVec (Wᴴ.mulVec (C.mulVec x)) = W.mulVec (Wᴴ.mulVec (C.mulVec y)) at h
    rw [Matrix.mulVec_mulVec (v := C.mulVec x), Matrix.mulVec_mulVec (v := C.mulVec y),
      isometry_range_fixed W hW (hWC x), isometry_range_fixed W hW (hWC y)] at h
    have h' := congrArg (Matrix.mulVec Cᴴ) h
    simpa only [Matrix.mulVec_mulVec, hC, Matrix.one_mulVec] using h'
  have hCard := LinearMap.finrank_le_finrank_of_injective hf
  rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card] at hCard
  exact hCard.trans hOne

end

end QMA1D
