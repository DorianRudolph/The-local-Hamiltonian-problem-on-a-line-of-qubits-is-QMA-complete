import QMA1D.DataMinimumFilters
import QMA1D.FintypeSiteEnergy

/-! Endpoint moment spans are invariant under the choice of isometric code coordinates. -/

namespace QMA1D

open Matrix

noncomputable section

def FullEndpointMoments {κ : Type*} [Fintype κ] [DecidableEq κ] (B : Matrix κ κ ℂ) : Prop :=
  ∀ A : Matrix κ κ ℂ, A.IsHermitian → A ∈ Submodule.span ℝ (Set.range fun s : ℕ => Bᴴ ^ s * B ^ s)

private theorem isometry_project_range {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] (W : Matrix ι κ ℂ) (V : Matrix ι μ ℂ) (hW : Wᴴ * W = 1)
    (hRange : ∀ v, ∃ w, W.mulVec w = V.mulVec v) : W * Wᴴ * V = V := by
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨w, hw⟩ := hRange v
  rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, Matrix.mul_assoc, hW, Matrix.mul_one]

private theorem pullback_mul_unitary {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ]
    (U : Matrix κ μ ℂ) (hU : U * Uᴴ = 1) (A B : Matrix κ κ ℂ) :
    matrixPullback U (A * B) = matrixPullback U A * matrixPullback U B := by
  change Uᴴ * (A * B) * U = (Uᴴ * A * U) * (Uᴴ * B * U)
  symm
  calc
    _ = Uᴴ * A * (U * Uᴴ) * B * U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc Uᴴ A B]

private theorem pullback_pow_unitary {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (U : Matrix κ μ ℂ) (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) (A : Matrix κ κ ℂ) (s : ℕ) :
    matrixPullback U (A ^ s) = (matrixPullback U A)^s := by
  induction s with
  | zero => simp [matrixPullback, hU']
  | succ s ih => rw [pow_succ, pow_succ, pullback_mul_unitary U hU, ih]

private theorem pullback_adjoint {κ μ : Type*} [Fintype κ] (U : Matrix κ μ ℂ) (A : Matrix κ κ ℂ) :
    matrixPullback U Aᴴ = (matrixPullback U A)ᴴ := by
  change Uᴴ * Aᴴ * U = (Uᴴ * A * U)ᴴ
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem fullEndpointMoments_pullback {κ μ : Type*} [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ]
    (U : Matrix κ μ ℂ) (hU : U * Uᴴ = 1) (hU' : Uᴴ * U = 1) {B : Matrix κ κ ℂ}
    (hFull : FullEndpointMoments B) : FullEndpointMoments (matrixPullback U B) := by
  intro A hA
  have hA' : (matrixPullback Uᴴ A).IsHermitian := by
    rw [Matrix.IsHermitian, ← pullback_adjoint, hA.eq]
  let span := Submodule.span ℝ (Set.range fun s : ℕ => (matrixPullback U B)ᴴ ^ s * (matrixPullback U B)^s)
  have hPull (D : Matrix κ κ ℂ) (hD : D ∈ Submodule.span ℝ (Set.range fun s : ℕ => Bᴴ^s * B^s)) :
      matrixPullback U D ∈ span := by
    induction hD using Submodule.span_induction with
    | mem D hD =>
      obtain ⟨s, rfl⟩ := hD
      rw [pullback_mul_unitary U hU, pullback_pow_unitary U hU hU', pullback_pow_unitary U hU hU', pullback_adjoint]
      exact Submodule.subset_span ⟨s, rfl⟩
    | zero => rw [map_zero]; exact span.zero_mem
    | add D E _ _ hD hE =>
      rw [map_add]
      exact span.add_mem hD hE
    | smul c D _ hD =>
      have hEq : matrixPullback U (c • D) = c • matrixPullback U D := by
        change Uᴴ * (c • D) * U = c • (Uᴴ * D * U)
        rw [Matrix.mul_smul, Matrix.smul_mul]
      rw [hEq]
      exact span.smul_mem c hD
  have h := hPull _ (hFull _ hA')
  rw [matrixPullback_comp, hU'] at h
  have hOne : matrixPullback (1 : Matrix μ μ ℂ) A = A := by
    change (1 : Matrix μ μ ℂ)ᴴ * A * 1 = A
    rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rwa [hOne] at h

/-- Full endpoint moments in one orthonormal code basis imply the same property in every such basis. -/
theorem fullEndpointMoments_change_coordinates {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] (W : Matrix ι κ ℂ) (V : Matrix ι μ ℂ)
    (hW : Wᴴ * W = 1) (hV : Vᴴ * V = 1)
    (hWV : ∀ v, ∃ w, W.mulVec w = V.mulVec v) (hVW : ∀ w, ∃ v, V.mulVec v = W.mulVec w)
    {O : Matrix ι ι ℂ} (hFull : FullEndpointMoments (matrixPullback W O)) :
    FullEndpointMoments (matrixPullback V O) := by
  let U := Wᴴ * V
  have hWV' := isometry_project_range W V hW hWV
  have hVW' := isometry_project_range V W hV hVW
  have hWU : W * U = V := by simpa only [U, Matrix.mul_assoc] using hWV'
  have hU : U * Uᴴ = 1 := by
    change (Wᴴ * V) * (Wᴴ * V)ᴴ = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = Wᴴ * (V * Vᴴ * W) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVW', hW]
  have hU' : Uᴴ * U = 1 := by
    change (Wᴴ * V)ᴴ * (Wᴴ * V) = _
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = Vᴴ * (W * Wᴴ * V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hWV', hV]
  have h := fullEndpointMoments_pullback U hU hU' hFull
  rwa [matrixPullback_comp, hWU] at h

end

end QMA1D
