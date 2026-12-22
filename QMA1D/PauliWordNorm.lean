import QMA1D.SiteProductSupport
import QMA1D.BondTensorBasis
import QMA1D.PathClifford

/-! Each coefficient of a Pauli expansion is bounded by the Hamiltonian operator norm. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

def localPauliFactor : Option PauliAxis → Matrix (Fin 2) (Fin 2) ℂ
  | none => 1
  | some a => pauliMat a

/-- A word of single-site Pauli matrices, with absent axes acting as identity. -/
def pauliWord {n : ℕ} (a : Fin n → Option PauliAxis) : Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ :=
  siteTensor (fun i => localPauliFactor (a i))

theorem pauliWord_identity (n : ℕ) :
    pauliWord (fun _ : Fin n => none) = 1 :=
  siteTensor_one (ι := fun _ : Fin n => Fin 2)

theorem pauliWord_site {n : ℕ} (i : Fin n) (a : PauliAxis) :
    pauliWord (fun j => if j = i then some a else none) = embedSite i (pauliMat a) := by
  rw [← liftSite_eq_embedSite]
  unfold pauliWord liftSite
  apply congrArg (siteTensor (ι := fun _ : Fin n => Fin 2) (κ := fun _ : Fin n => Fin 2))
  funext j
  by_cases h : j = i
  · subst j
    simp [localPauliFactor]
  · simp [localPauliFactor, h, Function.update_of_ne]

theorem pauliWord_bond {n : ℕ} (e : Fin (n - 1)) (a : PauliAxis) :
    pauliWord (fun j => if j = bondLeft e ∨ j = bondRight e then some a else none) =
      embedBond e (pauliMat a ⊗ₖ pauliMat a) := by
  let l := bondLeft e
  let r := bondRight e
  have hlr : l ≠ r := by
    intro h
    have he := congrArg Fin.val h
    change e.val = e.val + 1 at he
    omega
  let f (j : Fin n) := localPauliFactor (if j = l ∨ j = r then some a else none)
  have hL : f l = pauliMat a := by simp [f, localPauliFactor]
  have hR : f r = pauliMat a := by simp [f, localPauliFactor]
  have hS (j : {j : Fin n // ¬(j = l ∨ j = r)}) : f j = 1 := by
    simp only [f, if_neg j.property, localPauliFactor]
  change siteTensor f = _
  rw [← liftSitePair_embedBond e hlr]
  change siteTensor f = liftSitePair (ι := fun _ : Fin n => Fin 2) l r hlr _
  rw [siteTensor_split (fun j => j = l ∨ j = r), liftSitePair]
  rw [siteTensor_pair l r hlr f, hL, hR]
  simp only [hS, siteTensor_one]
  rfl

private theorem localPauliFactor_isometry (a : Option PauliAxis) :
    (localPauliFactor a)ᴴ * localPauliFactor a = 1 := by
  rcases a with _ | a
  · simp [localPauliFactor]
  · cases a <;> ext x y : 1 <;> fin_cases x <;> fin_cases y <;>
      norm_num [localPauliFactor, pauliMat, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply,
        Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Complex.star_def, Complex.I_sq]

theorem pauliWord_isometry {n : ℕ} (a : Fin n → Option PauliAxis) :
    (pauliWord a)ᴴ * pauliWord a = 1 :=
  siteTensor_isometry _ (fun j => localPauliFactor_isometry (a j))

theorem pauliWord_isHermitian {n : ℕ} (a : Fin n → Option PauliAxis) : (pauliWord a).IsHermitian := by
  rw [Matrix.IsHermitian,pauliWord,siteTensor_conjTranspose]
  congr 1
  funext j
  cases h : a j with
  | none => simp [localPauliFactor]
  | some axis => exact (pauliMat_isHermitian axis).eq

private theorem localPauliFactor_trace_mul (a b : Option PauliAxis) :
    (localPauliFactor a * localPauliFactor b).trace = if a = b then 2 else 0 := by
  rcases a with _ | a <;> rcases b with _ | b
  · norm_num [localPauliFactor, Matrix.trace, Fin.sum_univ_two]
  · cases b <;> norm_num [localPauliFactor, pauliMat, pauliX, pauliY, pauliZ, Matrix.trace, Fin.sum_univ_two]
  · cases a <;> norm_num [localPauliFactor, pauliMat, pauliX, pauliY, pauliZ, Matrix.trace, Fin.sum_univ_two]
  · cases a <;> cases b <;>
      norm_num [localPauliFactor, pauliMat, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.mul_apply,
        Fin.sum_univ_two, Complex.I_sq]

private theorem trace_spinTensor {n : ℕ} (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    (siteTensor A).trace = ∏ j, (A j).trace := by
  simp only [Matrix.trace, Matrix.diag, siteTensor_apply]
  exact (Fintype.prod_sum (fun j y => A j y y)).symm

theorem pauliWord_trace_mul {n : ℕ} (a b : Fin n → Option PauliAxis) :
    (pauliWord a * pauliWord b).trace = if a = b then (2 : ℂ)^n else 0 := by
  unfold pauliWord
  rw [siteTensor_mul, trace_spinTensor]
  simp only [localPauliFactor_trace_mul]
  by_cases h : a = b
  · subst b
    simp
  · have hi : ∃ i, a i ≠ b i := not_forall.mp (fun h' => h (funext h'))
    obtain ⟨i, hi⟩ := hi
    rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [if_neg hi]

private theorem spinTrace_norm_le {n : ℕ} (A : Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ) :
    ‖A.trace‖ ≤ (2 : ℝ)^n * opNorm A := by
  have hCard : Fintype.card (SpinConfig 2 n) = 2^n := by simp [SpinConfig]
  calc
    _ ≤ ∑ j : SpinConfig 2 n, ‖A j j‖ := norm_sum_le _ _
    _ ≤ ∑ _ : SpinConfig 2 n, opNorm A := Finset.sum_le_sum fun j _ =>
      matrix_entry_norm_le_operatorNorm A j j
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]

/-- Orthogonality of Pauli words bounds every coefficient in a sum of distinct words. -/
theorem pauliWord_coefficient_le_opNorm {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → Fin n → Option PauliAxis) (ha : Function.Injective a) (c : ι → ℝ) (i : ι) :
    |c i| ≤ opNorm (∑ j, (c j : ℂ) • pauliWord (a j)) := by
  let H := ∑ j, (c j : ℂ) • pauliWord (a j)
  let U := pauliWord (a i)
  have hIso : Uᴴ * U = 1 := pauliWord_isometry (a i)
  have hNormU : opNorm U ≤ 1 := operatorNorm_isometry_le_one U hIso
  have hNorm : opNorm (U * H) ≤ opNorm H :=
    (operatorNorm_mul_le U H).trans (mul_le_of_le_one_left (operatorNorm_nonneg H) hNormU)
  have hTrace : (U * H).trace = (c i : ℂ) * (2 : ℂ)^n := by
    simp only [U, H, Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul,
      pauliWord_trace_mul, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · rw [if_pos rfl]
    · intro j _ hj
      rw [if_neg (fun h => hj (ha h).symm), mul_zero]
    · simp
  have h := (spinTrace_norm_le (U * H)).trans (mul_le_mul_of_nonneg_left hNorm (by positivity))
  rw [hTrace, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow] at h
  norm_num at h
  exact le_of_mul_le_mul_left ((mul_comm |c i| ((2 : ℝ)^n)).symm.le.trans h) (by positivity)

end

end QMA1D
