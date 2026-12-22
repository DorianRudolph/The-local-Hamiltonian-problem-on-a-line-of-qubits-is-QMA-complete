import QMA1D.SiteRecurrence
import QMA1D.MediatorCorrection
import QMA1D.ParentGeometry
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-! Bare site squares and their comparison kernels from AI-12, Section 4. -/

namespace QMA1D

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

variable {m : ℕ} {κ : Type*} [DecidableEq κ]

/-- The boundary operator on one port and the data, with occupation first. -/
def siteBoundary (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    Matrix (Fin (m + 1) × κ) (Fin (m + 1) × κ) ℂ :=
  centralOccupationLadder m f ⊗ₖ 1 + t • ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ⊗ₖ A)

/-- The rows of the boundary operator below the terminal occupation. -/
def siteRowsOne (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    Matrix (Fin m × κ) (Fin (m + 1) × κ) ℂ :=
  (siteBoundary (m := m) f t A).submatrix (fun p => (p.1.castSucc, p.2)) id

private theorem siteRowsOne_apply (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (r : Fin m) (i j : κ) (s : Fin (m + 1)) :
    siteRowsOne f t A (r, i) (s, j) =
      (if s = r.succ then f r else 0) * (1 : Matrix κ κ ℂ) i j +
      (if s = r.castSucc then t else 0) * A i j := by
  have hs : s.val = r.val + 1 ↔ s = r.succ :=
    ⟨fun h => Fin.ext h, fun h => congrArg Fin.val h⟩
  change (if s.val = r.val + 1 then f r else 0) * (1 : Matrix κ κ ℂ) i j +
    t * ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) r.castSucc s * A i j) = _
  simp only [hs]
  by_cases h : s = r.castSucc
  · simp [h, Matrix.one_apply]
  · simp [Matrix.one_apply, h, Ne.symm h]

theorem siteRowsOne_mulVec [Fintype κ] (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (ψ : Fin (m + 1) × κ → ℂ) (r : Fin m) (i : κ) :
    (siteRowsOne f t A).mulVec ψ (r, i) =
      f r * ψ (r.succ, i) + t * A.mulVec (fun j => ψ (r.castSucc, j)) i := by
  unfold Matrix.mulVec dotProduct
  simp only [Fintype.sum_prod_type, siteRowsOne_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single r.succ]
    · simp [Matrix.one_apply, mul_ite, ite_mul]
    · intro s _ hs
      simp [hs]
    · simp
  · rw [Finset.sum_eq_single r.castSucc]
    · simp only [ite_true, mul_assoc, Finset.mul_sum]
    · intro s _ hs
      simp [hs]
    · simp

variable [Fintype κ]

/-- The comparison operator is the Gram matrix of the retained one-port rows. -/
def siteComparisonOne (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    Matrix (Fin (m + 1) × κ) (Fin (m + 1) × κ) ℂ :=
  (siteRowsOne f t A)ᴴ * siteRowsOne f t A

/-- The second port acts on the last occupation coordinate. -/
def siteRowsTwoRight (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    Matrix (Fin (m + 1) × (Fin m × κ)) (Fin (m + 1) × (Fin (m + 1) × κ)) ℂ :=
  (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ) ⊗ₖ siteRowsOne f t A

/-- Exchange the two occupation coordinates while keeping the data coordinate fixed. -/
def siteSwap : Equiv.Perm (Fin (m + 1) × (Fin (m + 1) × κ)) where
  toFun p := (p.2.1, p.1, p.2.2)
  invFun p := (p.2.1, p.1, p.2.2)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- The first port's rows use the other occupation coordinate as spectator. -/
def siteRowsTwoLeft (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    Matrix (Fin (m + 1) × (Fin m × κ)) (Fin (m + 1) × (Fin (m + 1) × κ)) ℂ :=
  (siteRowsTwoRight f t A).submatrix id siteSwap

theorem siteRowsTwoRight_mulVec (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (ψ : Fin (m + 1) × (Fin (m + 1) × κ) → ℂ) (r : Fin (m + 1)) (s : Fin m) (i : κ) :
    (siteRowsTwoRight f t A).mulVec ψ (r, s, i) =
      f s * ψ (r, s.succ, i) + t * A.mulVec (fun j => ψ (r, s.castSucc, j)) i := by
  calc
    _ = (siteRowsOne f t A).mulVec (fun p => ψ (r, p)) (s, i) := by
      simp [siteRowsTwoRight, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Matrix.one_apply, ite_mul]
    _ = _ := siteRowsOne_mulVec f t A _ s i

theorem siteRowsTwoLeft_mulVec (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (ψ : Fin (m + 1) × (Fin (m + 1) × κ) → ℂ) (r : Fin m) (s : Fin (m + 1)) (i : κ) :
    (siteRowsTwoLeft f t A).mulVec ψ (s, r, i) =
      f r * ψ (r.succ, s, i) + t * A.mulVec (fun j => ψ (r.castSucc, s, j)) i := by
  unfold siteRowsTwoLeft
  rw [Matrix.submatrix_mulVec_equiv]
  exact siteRowsTwoRight_mulVec f t A (ψ ∘ siteSwap.symm) s r i

/-- Both truncated row operators, stacked so their Gram matrix is the sum of the squares. -/
def siteRowsTwo (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    Matrix ((Fin (m + 1) × (Fin m × κ)) ⊕ (Fin (m + 1) × (Fin m × κ)))
      (Fin (m + 1) × (Fin (m + 1) × κ)) ℂ :=
  Matrix.fromRows (siteRowsTwoLeft f t A) (siteRowsTwoRight f t A)

def siteComparisonTwo (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    Matrix (Fin (m + 1) × (Fin (m + 1) × κ)) (Fin (m + 1) × (Fin (m + 1) × κ)) ℂ :=
  (siteRowsTwo f t A)ᴴ * siteRowsTwo f t A

theorem siteComparisonTwo_eq_sum (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    siteComparisonTwo (m := m) f t A =
      (siteRowsTwoLeft f t A)ᴴ * siteRowsTwoLeft f t A +
      (siteRowsTwoRight f t A)ᴴ * siteRowsTwoRight f t A := by
  rw [siteComparisonTwo, siteRowsTwo, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows]

theorem siteComparisonOne_kernel (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (hf : ∀ r < m, f r ≠ 0) (ψ : Fin (m + 1) × κ → ℂ) :
    (siteComparisonOne f t A).mulVec ψ = 0 ↔
      ∀ r i, ψ (r, i) = siteBlock f t A.mulVecLin (fun j => ψ (0, j)) r i := by
  rw [siteComparisonOne, Matrix.conjTranspose_mul_self_mulVec_eq_zero]
  have hrows : (siteRowsOne f t A).mulVec ψ = 0 ↔
      ∀ r : Fin m, f r • (fun j => ψ (r.succ, j)) +
        t • A.mulVecLin (fun j => ψ (r.castSucc, j)) = 0 := by
    simp only [funext_iff, Prod.forall, siteRowsOne_mulVec, Pi.add_apply, Pi.smul_apply,
      Matrix.mulVecLin_apply, smul_eq_mul, Pi.zero_apply]
  rw [hrows, siteRecurrence_one_port f t A.mulVecLin hf (fun r j => ψ (r, j))]
  simp only [funext_iff]

theorem siteComparisonTwo_kernel (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (hf : ∀ r < m, f r ≠ 0) (ψ : Fin (m + 1) × (Fin (m + 1) × κ) → ℂ) :
    (siteComparisonTwo f t A).mulVec ψ = 0 ↔
      ∀ r s i, ψ (r, s, i) = siteBlock f t A.mulVecLin
        (siteBlock f t A.mulVecLin (fun j => ψ (0, 0, j)) s) r i := by
  rw [siteComparisonTwo, Matrix.conjTranspose_mul_self_mulVec_eq_zero]
  have hrows : (siteRowsTwo f t A).mulVec ψ = 0 ↔
      ((∀ (r : Fin m) (s : Fin (m + 1)), f r • (fun j => ψ (r.succ, s, j)) +
          t • A.mulVecLin (fun j => ψ (r.castSucc, s, j)) = 0) ∧
       (∀ (r : Fin (m + 1)) (s : Fin m), f s • (fun j => ψ (r, s.succ, j)) +
          t • A.mulVecLin (fun j => ψ (r, s.castSucc, j)) = 0)) := by
    simp only [siteRowsTwo, Matrix.fromRows_mulVec, funext_iff, Sum.forall, Sum.elim_inl,
      Sum.elim_inr, Prod.forall, siteRowsTwoLeft_mulVec, siteRowsTwoRight_mulVec,
      Pi.add_apply, Pi.smul_apply, Matrix.mulVecLin_apply, smul_eq_mul, Pi.zero_apply]
    rw [forall_comm (α := Fin (m + 1)) (β := Fin m)]
  rw [hrows, siteRecurrence_two_ports f t A.mulVecLin hf (fun r s j => ψ (r, s, j))]
  simp only [funext_iff]

private theorem siteBlock_matrix (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) (v : κ → ℂ) (r : ℕ) :
    siteBlock f t A.mulVecLin v r = (centralAmplitude f t r • A ^ r).mulVec v := by
  have hpow : (A ^ r).mulVecLin = A.mulVecLin ^ r := by
    induction r with
    | zero => rw [pow_zero, pow_zero, Matrix.mulVecLin_one]; rfl
    | succ r ih => rw [pow_succ, Matrix.mulVecLin_mul, ih, pow_succ]; rfl
  rw [siteBlock, Matrix.smul_mulVec, ← Matrix.mulVecLin_apply, hpow]

/-- Matrix of the one-port recurrence with a free vacuum vector. -/
def siteTransferOne (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    Matrix (Fin (m + 1) × κ) κ ℂ :=
  Matrix.of fun (r, i) j => (centralAmplitude f t r.val • A ^ r.val) i j

/-- The two-port transfer matrix has the power of the contact at total occupation. -/
def siteTransferTwo (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    Matrix (Fin (m + 1) × (Fin (m + 1) × κ)) κ ℂ :=
  Matrix.of fun (r, s, i) j =>
    ((centralAmplitude f t r.val * centralAmplitude f t s.val) • A ^ (r.val + s.val)) i j

@[simp] theorem siteTransferOne_mulVec (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (v : κ → ℂ) (r : Fin (m + 1)) (i : κ) :
    (siteTransferOne f t A).mulVec v (r, i) = siteBlock f t A.mulVecLin v r i := by
  rw [siteBlock_matrix]
  rfl

@[simp] theorem siteTransferTwo_mulVec (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (v : κ → ℂ) (r s : Fin (m + 1)) (i : κ) :
    (siteTransferTwo f t A).mulVec v (r, s, i) =
      siteBlock f t A.mulVecLin (siteBlock f t A.mulVecLin v s) r i := by
  rw [siteBlock_matrix, siteBlock_matrix, Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← pow_add]
  rfl

theorem siteComparisonOne_kernel_eq_range (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (hf : ∀ r < m, f r ≠ 0) :
    LinearMap.ker (siteComparisonOne (m := m) f t A).mulVecLin =
      LinearMap.range (siteTransferOne (m := m) f t A).mulVecLin := by
  ext ψ
  rw [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply, siteComparisonOne_kernel f t A hf]
  constructor
  · intro h
    refine ⟨fun i => ψ (0, i), ?_⟩
    funext ⟨r, i⟩
    simpa using (h r i).symm
  · rintro ⟨v, rfl⟩ r i
    simp

theorem siteComparisonTwo_kernel_eq_range (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ)
    (hf : ∀ r < m, f r ≠ 0) :
    LinearMap.ker (siteComparisonTwo (m := m) f t A).mulVecLin =
      LinearMap.range (siteTransferTwo (m := m) f t A).mulVecLin := by
  ext ψ
  rw [LinearMap.mem_ker, LinearMap.mem_range, Matrix.mulVecLin_apply, siteComparisonTwo_kernel f t A hf]
  constructor
  · intro h
    refine ⟨fun i => ψ (0, 0, i), ?_⟩
    funext ⟨r, s, i⟩
    simpa using (h r s i).symm
  · rintro ⟨v, rfl⟩ r s i
    simp

theorem siteTransferOne_injective (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    Function.Injective (siteTransferOne (m := m) f t A).mulVec := by
  intro v w h
  funext i
  simpa using congrFun h (0, i)

theorem siteTransferTwo_injective (f : ℕ → ℂ) (t : ℂ) (A : Matrix κ κ ℂ) :
    Function.Injective (siteTransferTwo (m := m) f t A).mulVec := by
  intro v w h
  funext i
  simpa using congrFun h (0, 0, i)

end
end QMA1D
