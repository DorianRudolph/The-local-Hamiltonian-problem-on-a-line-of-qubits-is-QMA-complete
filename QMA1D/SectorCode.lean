import QMA1D.ParentGeometry

/-! Direct sums and normalized columns on disjoint occupation sectors. -/

namespace QMA1D

open Matrix

noncomputable section

private def sectorEmbedding {ι κ : Type*} [DecidableEq ι] (φ : ι → κ → ℂ) :
    Matrix (ι × κ) ι ℂ :=
  Matrix.of fun x j => if x.1 = j then φ j x.2 else 0

/-- A matrix which acts independently on each sector, ordered by the sector label first. -/
def sectorMatrix {ι κ : Type*} [DecidableEq ι] (A : ι → Matrix κ κ ℂ) :
    Matrix (ι × κ) (ι × κ) ℂ :=
  Matrix.of fun x y => if x.1 = y.1 then A x.1 x.2 y.2 else 0

private theorem sectorEmbedding_mulVec {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι → κ → ℂ) (v : ι → ℂ) (j : ι) (r : κ) :
    (sectorEmbedding φ).mulVec v (j, r) = φ j r * v j := by
  simp [sectorEmbedding, Matrix.mulVec, dotProduct, ite_mul]

private theorem sectorEmbedding_adjoint_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (φ : ι → κ → ℂ) (ψ : ι × κ → ℂ) (j : ι) :
    (sectorEmbedding φ)ᴴ.mulVec ψ j = innerVec (φ j) (fun r => ψ (j, r)) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp [sectorEmbedding, innerVec]
  · intro j' _ hne
    simp [sectorEmbedding, hne]
  · simp

private theorem sectorEmbedding_adjoint_mul {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] (φ χ : ι → κ → ℂ) :
    (sectorEmbedding φ)ᴴ * sectorEmbedding χ = Matrix.diagonal (fun j => innerVec (φ j) (χ j)) := by
  ext i j
  change ((sectorEmbedding φ)ᴴ).mulVec (fun x => sectorEmbedding χ x j) i = _
  rw [sectorEmbedding_adjoint_mulVec]
  by_cases hij : i = j <;> simp [sectorEmbedding, innerVec, hij]

theorem sectorMatrix_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ι → Matrix κ κ ℂ) (ψ : ι × κ → ℂ) (j : ι) (r : κ) :
    (sectorMatrix A).mulVec ψ (j, r) = (A j).mulVec (fun c => ψ (j, c)) r := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
  · simp [sectorMatrix]
  · intro k _ hne
    simp [sectorMatrix, hne.symm]
  · simp

private theorem sectorMatrix_mul_embedding {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ι → Matrix κ κ ℂ) (φ : ι → κ → ℂ) :
    sectorMatrix A * sectorEmbedding φ = sectorEmbedding (fun j => (A j).mulVec (φ j)) := by
  ext ⟨i, r⟩ j
  change (sectorMatrix A).mulVec (fun x => sectorEmbedding φ x j) (i, r) = _
  rw [sectorMatrix_mulVec]
  by_cases hij : i = j
  · subst j
    simp [sectorEmbedding]
  · have hz : (fun c => sectorEmbedding φ (i, c) j) = 0 := by
      funext c
      simp [sectorEmbedding, hij]
    rw [hz, Matrix.mulVec_zero]
    simp [sectorEmbedding, hij]

theorem sectorMatrix_rayleigh {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : ι → Matrix κ κ ℂ) (ψ : ι × κ → ℂ) :
    rayleigh (sectorMatrix A) ψ = ∑ j, rayleigh (A j) (fun r => ψ (j, r)) := by
  simp only [rayleigh, innerVec, Fintype.sum_prod_type, sectorMatrix_mulVec, Complex.re_sum]

theorem sectorMatrix_isHermitian {ι κ : Type*} [DecidableEq ι] {A : ι → Matrix κ κ ℂ}
    (hA : ∀ j, (A j).IsHermitian) : (sectorMatrix A).IsHermitian := by
  apply Matrix.IsHermitian.ext
  rintro ⟨i, r⟩ ⟨j, c⟩
  by_cases hij : i = j
  · subst j
    simpa [sectorMatrix] using (hA i).apply r c
  · simp [sectorMatrix, hij, Ne.symm hij]

/-- The matrix of one column per sector in the ordinary finite index basis. -/
def sectorColumns {s d : ℕ} (φ : Fin s → Fin d → ℂ) : Matrix (Fin (s * d)) (Fin s) ℂ :=
  (sectorEmbedding φ).submatrix finProdFinEquiv.symm id

private theorem innerVec_self_real {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    innerVec v v = (vecNormSq v : ℂ) := by
  unfold innerVec
  rw [vecNormSq_sum_normSq]
  simp only [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_sum]

/-- Unit columns supported on disjoint sectors form an isometry. -/
def sectorIsometry {s d : ℕ} (φ : Fin s → Fin d → ℂ) (hφ : ∀ j, vecNormSq (φ j) = 1) :
    Isometry (s * d) s where
  mat := sectorColumns φ
  is_iso := by
    unfold sectorColumns
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm,
      Matrix.submatrix_id_id, sectorEmbedding_adjoint_mul]
    simp only [innerVec_self_real, hφ, Complex.ofReal_one, Matrix.diagonal_one]

/-- The sector direct sum expressed on `Fin (s * d)`. -/
def sectorDirectSum {s d : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (s * d)) (Fin (s * d)) ℂ :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (sectorMatrix A)

theorem sectorDirectSum_rayleigh {s d : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (ψ : Fin (s * d) → ℂ) :
    rayleigh (sectorDirectSum A) ψ =
      ∑ j, rayleigh (A j) (fun r => ψ (finProdFinEquiv (j, r))) := by
  rw [sectorDirectSum, rayleigh_reindex, sectorMatrix_rayleigh]
  rfl

theorem sectorDirectSum_isHermitian {s d : ℕ} {A : Fin s → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ j, (A j).IsHermitian) : (sectorDirectSum A).IsHermitian :=
  (sectorMatrix_isHermitian hA).reindex _

theorem sectorDirectSum_le {s d : ℕ} {A B : Fin s → Matrix (Fin d) (Fin d) ℂ}
    (h : ∀ j, matLe (A j) (B j)) :
    matLe (sectorDirectSum A) (sectorDirectSum B) := by
  intro ψ
  rw [sectorDirectSum_rayleigh, sectorDirectSum_rayleigh]
  exact Finset.sum_le_sum fun j _ => h j _

theorem sectorDirectSum_mul_columns {s d : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (φ : Fin s → Fin d → ℂ) :
    sectorDirectSum A * sectorColumns φ = sectorColumns (fun j => (A j).mulVec (φ j)) := by
  unfold sectorDirectSum sectorColumns
  rw [Matrix.reindex_apply, Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm,
    sectorMatrix_mul_embedding]

theorem sectorColumns_adjoint_mulVec {s d : ℕ} (φ : Fin s → Fin d → ℂ)
    (ψ : Fin (s * d) → ℂ) (j : Fin s) :
    (sectorColumns φ)ᴴ.mulVec ψ j = innerVec (φ j) (fun r => ψ (finProdFinEquiv (j, r))) := by
  unfold sectorColumns
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mulVec_equiv, Function.comp_apply,
    sectorEmbedding_adjoint_mulVec]
  rfl

theorem sectorDirectSum_compress {s d : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (φ : Fin s → Fin d → ℂ) (hφ : ∀ j, vecNormSq (φ j) = 1) :
    compress (sectorIsometry φ hφ) (sectorDirectSum A) =
      Matrix.diagonal (fun j => innerVec (φ j) ((A j).mulVec (φ j))) := by
  change (sectorColumns φ)ᴴ * sectorDirectSum A * sectorColumns φ = _
  rw [Matrix.mul_assoc, sectorDirectSum_mul_columns]
  unfold sectorColumns
  rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ finProdFinEquiv.symm,
    Matrix.submatrix_id_id, sectorEmbedding_adjoint_mul]

/-- A gap valid on each sector perpendicular to its code column gives a
gap above the full direct-sum recurrence code. -/
theorem sectorDirectSum_gap {s d : ℕ} (A : Fin s → Matrix (Fin d) (Fin d) ℂ)
    (φ : Fin s → Fin d → ℂ) (hφ : ∀ j, vecNormSq (φ j) = 1)
    (hA : ∀ j, (A j).IsHermitian) (hker : ∀ j, (A j).mulVec (φ j) = 0) (g : ℝ)
    (hgap : ∀ j ψ, innerVec (φ j) ψ = 0 → g * vecNormSq ψ ≤ rayleigh (A j) ψ) :
    matLe ((g : ℂ) • (sectorIsometry φ hφ).perpProj) (sectorDirectSum A) := by
  have hzero : (sectorDirectSum A) * (sectorIsometry φ hφ).mat = 0 := by
    change (sectorDirectSum A) * sectorColumns φ = _
    rw [sectorDirectSum_mul_columns]
    ext i j
    simp [sectorColumns, sectorEmbedding, hker]
  apply matLe_perpProj_of_orthogonal _ _ (sectorDirectSum_isHermitian hA) hzero g
  intro ψ horth
  change (sectorColumns φ)ᴴ.mulVec ψ = 0 at horth
  have hsplit : vecNormSq ψ = ∑ j : Fin s, vecNormSq (fun r : Fin d => ψ (finProdFinEquiv (j, r))) := by
    simp only [vecNormSq_sum_normSq]
    rw [← Equiv.sum_comp finProdFinEquiv (fun i => Complex.normSq (ψ i)), Fintype.sum_prod_type]
  rw [hsplit, Finset.mul_sum, sectorDirectSum_rayleigh]
  refine Finset.sum_le_sum fun j _ => hgap j _ ?_
  rw [← sectorColumns_adjoint_mulVec, horth]
  rfl

theorem sectorColumns_sub {s d : ℕ} (φ χ : Fin s → Fin d → ℂ) :
    sectorColumns φ - sectorColumns χ = sectorColumns (fun j => φ j - χ j) := by
  ext i j
  simp only [sectorColumns, sectorEmbedding, Matrix.sub_apply, Matrix.submatrix_apply,
    Function.id_def, Matrix.of_apply, Pi.sub_apply]
  split <;> simp_all

private theorem sectorColumns_mulVec_normSq {s d : ℕ} (φ : Fin s → Fin d → ℂ) (v : Fin s → ℂ) :
    vecNormSq ((sectorColumns φ).mulVec v) = ∑ j, Complex.normSq (v j) * vecNormSq (φ j) := by
  rw [vecNormSq_sum_normSq, ← Equiv.sum_comp finProdFinEquiv
    (fun i => Complex.normSq ((sectorColumns φ).mulVec v i)), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he (r : Fin d) : (sectorColumns φ).mulVec v (finProdFinEquiv (j, r)) = φ j r * v j := by
    change (sectorEmbedding φ).mulVec v (finProdFinEquiv.symm (finProdFinEquiv (j, r))) = _
    rw [Equiv.symm_apply_apply]
    exact sectorEmbedding_mulVec φ v j r
  simp only [he, Complex.normSq_mul, vecNormSq_sum_normSq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- An upper bound on the squared column norms bounds the operator norm
because different sectors have disjoint support. -/
theorem sectorColumns_opNorm_le {s d : ℕ} (hs : 0 < s) (φ : Fin s → Fin d → ℂ)
    (B : ℝ) (hB : ∀ j, vecNormSq (φ j) ≤ B) :
    opNorm (sectorColumns φ) ≤ Real.sqrt B := by
  let j₀ : Fin s := ⟨0, hs⟩
  let v : Fin s → ℂ := Pi.single j₀ 1
  have hv : vecNormSq v = 1 := by
    rw [vecNormSq_sum_normSq, Finset.sum_eq_single j₀]
    · simp [v]
    · intro j _ hj
      simp [v, hj]
    · simp
  unfold opNorm
  refine csSup_le ⟨_, ⟨v, hv, rfl⟩⟩ ?_
  rintro r ⟨ψ, hψ, rfl⟩
  apply Real.sqrt_le_sqrt
  rw [sectorColumns_mulVec_normSq]
  calc
    _ ≤ ∑ j, Complex.normSq (ψ j) * B := Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (hB j) (Complex.normSq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← vecNormSq_sum_normSq, hψ, one_mul]

end
end QMA1D
