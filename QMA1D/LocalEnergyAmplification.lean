import QMA1D.PauliMeasurement
import QMA1D.QuantumTestAmplification

/-! Amplify the local energy verifier to the QMA completeness and soundness constants. -/

namespace QMA1D

open Matrix

noncomputable section

private theorem unitCoordinate_normSq {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    vecNormSq (Pi.single i (1 : ℂ)) = 1 := by
  rw [vecNormSq_sum_normSq, Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

private theorem localEnergyTestEffect_hermitian {ι : Type*} [DecidableEq ι]
    {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (L : ℝ) : (localEnergyTestEffect H L).IsHermitian := by
  exact (Matrix.isHermitian_one.smul (Complex.conj_ofReal _)).sub (hH.smul (Complex.conj_ofReal _))

/-- The probability guarantees hold at every repetition count meeting the gap bound. -/
theorem localEnergyTest_amplified_at {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {L a b : ℝ} (hL : 0 < L) (hNorm : opNorm H ≤ L) (hab : a < b)
    (m : ℕ) (hm : 0<m) (hM : 3≤(m : ℝ)*((b-a)/(2*L))^2) :
    let s := 1/2 - b/(2*L)
    let c := 1/2 - a/(2*L)
    let A := repeatedTestAcceptance (localEnergyTestEffect H L) m (repeatedTestThreshold m s c)
    (Emin H ≤ a → ∃ ψ : (Fin m → ι) → ℂ, vecNormSq ψ = 1 ∧ (2/3 : ℝ) ≤ rayleigh A ψ) ∧
    (b ≤ Emin H → ∀ ψ : (Fin m → ι) → ℂ, vecNormSq ψ = 1 → rayleigh A ψ ≤ (1/3 : ℝ)) := by
  classical
  let E := localEnergyTestEffect H L
  have hE : E.IsHermitian := localEnergyTestEffect_hermitian hH L
  let s := 1/2 - b/(2*L)
  let c := 1/2 - a/(2*L)
  obtain ⟨hYes, hNo, hGap⟩ := localEnergyTestEffect_thresholds H hL (a := a) (b := b)
  change c-s = (b-a)/(2*L) at hGap
  have hGap₀ : 0 < c-s := by rw [hGap]; exact div_pos (sub_pos.mpr hab) (by positivity)
  have hN : 3≤(m : ℝ)*(c-s)^2 := by rw [hGap]; exact hM
  let U : Matrix ι ι ℂ := hE.eigenvectorUnitary
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self hE.eigenvectorUnitary
  have hUU : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hD : matrixPullback U E = Matrix.diagonal (fun j => (hE.eigenvalues j : ℂ)) :=
    repeatedTest_diagonalLocal E hE true
  have hBasis (i : ι) : rayleigh E (U.mulVec (Pi.single i 1)) = hE.eigenvalues i := by
    rw [← rayleigh_in_basis, hD, rayleigh_diagonal_real, Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp
  have hUnit (i : ι) : vecNormSq (U.mulVec (Pi.single i 1)) = 1 :=
    (vecNormSq_in_basis U hU _).trans (unitCoordinate_normSq i)
  have hProb (i : ι) : hE.eigenvalues i ∈ Set.Icc (0 : ℝ) 1 := by
    rw [← hBasis]
    exact localEnergyTestEffect_probability hL hNorm (hUnit i)
  obtain ⟨hComplete, hSound⟩ := repeatedTestAcceptance_amplifies E hE hProb (sub_pos.mp hGap₀) hm hN
  constructor
  · intro hY
    obtain ⟨ψ, hψ, hRY⟩ := hYes hY
    apply hComplete
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset ι) hE.eigenvalues Finset.univ_nonempty
    refine ⟨j, hRY.trans ?_⟩
    let v := Uᴴ.mulVec ψ
    have hv : U.mulVec v = ψ := by change U.mulVec (Uᴴ.mulVec ψ) = ψ; rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
    have hV : (∑ i, Complex.normSq (v i)) = 1 :=
      (vecNormSq_sum_normSq v).symm.trans ((vecNormSq_in_basis U hU v).symm.trans (hv ▸ hψ))
    change rayleigh E ψ ≤ hE.eigenvalues j
    rw [← hv, ← rayleigh_in_basis U E v, hD, rayleigh_diagonal_real]
    calc
      _ ≤ ∑ i, hE.eigenvalues j * Complex.normSq (v i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hj i (Finset.mem_univ _)) (Complex.normSq_nonneg _)
      _ = _ := by rw [← Finset.mul_sum, hV, mul_one]
  · intro hF
    apply hSound
    intro i
    rw [← hBasis]
    exact hNo hF _ (hUnit i)


/-- Repeated local Pauli tests give the QMA cutoffs with an inverse-square sample bound. -/
theorem localEnergyTest_amplified_thresholds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) {L a b : ℝ} (hL : 0 < L) (hNorm : opNorm H ≤ L) (hab : a < b) :
    ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ 3 / ((b-a)/(2*L))^2 + 2 ∧
      let s := 1/2 - b/(2*L)
      let c := 1/2 - a/(2*L)
      let A := repeatedTestAcceptance (localEnergyTestEffect H L) m (repeatedTestThreshold m s c)
      (Emin H ≤ a → ∃ ψ : (Fin m → ι) → ℂ, vecNormSq ψ = 1 ∧ (2/3 : ℝ) ≤ rayleigh A ψ) ∧
      (b ≤ Emin H → ∀ ψ : (Fin m → ι) → ℂ, vecNormSq ψ = 1 → rayleigh A ψ ≤ (1/3 : ℝ)) := by
  let d := (b-a)/(2*L)
  have hd : 0<d := div_pos (sub_pos.mpr hab) (by positivity)
  let n₀ := 3/d^2
  let m := ⌈n₀⌉₊+1
  have hn : 0≤n₀ := by dsimp only [n₀]; positivity
  have hm : 0<m := Nat.succ_pos _
  have hUpper : (m : ℝ)≤n₀+2 := by
    have h := (Nat.ceil_lt_add_one hn).le
    dsimp only [m]
    push_cast
    linarith
  have hLower : n₀≤(m : ℝ) := (Nat.le_ceil n₀).trans (by dsimp only [m]; push_cast; linarith)
  have hProof : 3≤(m : ℝ)*d^2 := (div_le_iff₀ (sq_pos_of_pos hd)).mp hLower
  exact ⟨m,hm,hUpper,localEnergyTest_amplified_at H hH hL hNorm hab m hm hProof⟩

end

end QMA1D
