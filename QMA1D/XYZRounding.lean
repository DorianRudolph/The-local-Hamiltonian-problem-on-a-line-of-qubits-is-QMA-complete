import QMA1D.XYZAssembly

/-! Dyadic coefficient rounding and its ground-energy budget. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

/-- Round down on the dyadic grid with spacing 2⁻ᵇ. -/
def roundDyadic (bits : ℕ) (x : ℝ) : ℚ :=
  (⌊(2 : ℝ) ^ bits * x⌋ : ℚ) / 2 ^ bits

theorem roundDyadic_error (bits : ℕ) (x : ℝ) :
    |(roundDyadic bits x : ℝ) - x| ≤ 1 / (2 : ℝ) ^ bits := by
  simp only [roundDyadic, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat]
  let d : ℝ := 2 ^ bits
  have hd : 0 < d := by dsimp [d]; positivity
  change |(⌊d * x⌋ : ℝ) / d - x| ≤ 1 / d
  have hUpper : (⌊d * x⌋ : ℝ) / d ≤ x :=
    (div_le_iff₀ hd).mpr (by simpa only [mul_comm] using Int.floor_le (d * x))
  have hLower : x - 1 / d ≤ (⌊d * x⌋ : ℝ) / d := by
    apply (le_div_iff₀ hd).mpr
    rw [sub_mul, div_mul_cancel₀ _ hd.ne']
    linarith [Int.lt_floor_add_one (d * x), mul_comm d x]
  exact abs_le.mpr ⟨by linarith, by linarith [show 0 ≤ 1 / d from div_nonneg zero_le_one hd.le]⟩

/-- Round each real coefficient by the same dyadic rule. -/
def xyzChainRound {N : ℕ} (bits : ℕ) (H : XYZChain N) : XYZChain N where
  scalar := roundDyadic bits H.scalar
  exchange e a := roundDyadic bits (H.exchange e a)
  field q a := roundDyadic bits (H.field q a)

private theorem pauliMat_isometry (a : PauliAxis) : (pauliMat a)ᴴ * pauliMat a = 1 := by
  rw [(pauliMat_isHermitian a).eq]
  ext i j
  cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauliMat, pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

private theorem xyzExchange_opNorm {N : ℕ} (e : Fin (N - 1)) (a : PauliAxis) :
    opNorm (embedBond e (pauliMat a ⊗ₖ pauliMat a)) ≤ 1 := by
  have he : bondLeft e ≠ bondRight e := by
    intro h
    have hv := congrArg Fin.val h
    change e.val = e.val + 1 at hv
    omega
  rw [← liftSitePair_embedBond e he]
  refine (liftSitePair_norm_le _ _ _ _).trans (operatorNorm_isometry_le_one _ ?_)
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, pauliMat_isometry, Matrix.one_kronecker_one]

private theorem xyzField_opNorm {N : ℕ} (q : Fin N) (a : PauliAxis) :
    opNorm (embedSite q (pauliMat a)) ≤ 1 := by
  rw [← liftSite_eq_embedSite]
  exact (liftSite_norm_le (ι := fun _ : Fin N => Fin 2) q _).trans
    (operatorNorm_isometry_le_one _ (pauliMat_isometry a))

private theorem xyzScalar_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (c : ℝ) (A : Matrix ι ι ℂ) (hA : opNorm A ≤ 1) : opNorm ((c : ℂ) • A) ≤ |c| := by
  refine (operatorNorm_smul_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) hA

/-- Every single-site and matching-axis bond has operator norm one, so
the total operator norm is bounded by the sum of absolute coefficients. -/
theorem xyzChain_opNorm_le_coefficients {N : ℕ} (H : XYZChain N) :
    opNorm H.toMatrix ≤
      |H.scalar| + (∑ e : Fin (N - 1), ∑ a : PauliAxis, |H.exchange e a|) +
        (∑ q : Fin N, ∑ a : PauliAxis, |H.field q a|) := by
  rw [XYZChain.toMatrix, operatorNorm_reindex]
  let I₀ : Matrix (SpinConfig 2 N) (SpinConfig 2 N) ℂ := 1
  let J (e : Fin (N - 1)) (a : PauliAxis) :=
    (H.exchange e a : ℂ) • embedBond e (pauliMat a ⊗ₖ pauliMat a)
  let F (q : Fin N) (a : PauliAxis) := (H.field q a : ℂ) • embedSite q (pauliMat a)
  have hScalar := xyzScalar_opNorm H.scalar I₀ (operatorNorm_isometry_le_one _ (by simp [I₀]))
  have hBond : opNorm (∑ e, ∑ a, J e a) ≤ ∑ e, ∑ a, |H.exchange e a| :=
    (operatorNorm_sum_le _ _).trans (Finset.sum_le_sum fun e _ =>
      (operatorNorm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
        xyzScalar_opNorm _ _ (xyzExchange_opNorm e a)))
  have hField : opNorm (∑ q, ∑ a, F q a) ≤ ∑ q, ∑ a, |H.field q a| :=
    (operatorNorm_sum_le _ _).trans (Finset.sum_le_sum fun q _ =>
      (operatorNorm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
        xyzScalar_opNorm _ _ (xyzField_opNorm q a)))
  change opNorm ((H.scalar : ℂ) • I₀ + (∑ e, ∑ a, J e a) + (∑ q, ∑ a, F q a)) ≤ _
  exact (operatorNorm_add_le _ _).trans
    (add_le_add ((operatorNorm_add_le _ _).trans (add_le_add hScalar hBond)) hField)

/-- Number of rounded coefficients, including the scalar and all Pauli axes. -/
def xyzCoefficientCount (N : ℕ) : ℕ := 1 + 3 * (N - 1) + 3 * N

private theorem exists_xyzRoundingBits (N : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ bits : ℕ, (xyzCoefficientCount N : ℝ) / (2 : ℝ) ^ bits ≤ η := by
  obtain ⟨bits, hb⟩ := pow_unbounded_of_one_lt ((xyzCoefficientCount N : ℝ) / η)
    (by norm_num : (1 : ℝ) < 2)
  have hd : (0 : ℝ) < 2 ^ bits := by positivity
  refine ⟨bits, (div_le_iff₀ hd).mpr ?_⟩
  simpa only [mul_comm] using ((div_lt_iff₀ hη).mp hb).le

/-- Choose the common dyadic grid from the length and desired energy tolerance. -/
def xyzRoundingBits (N : ℕ) {η : ℝ} (hη : 0 < η) : ℕ :=
  Nat.find (exists_xyzRoundingBits N hη)

theorem xyzRoundingBits_spec (N : ℕ) {η : ℝ} (hη : 0 < η) :
    (xyzCoefficientCount N : ℝ) / (2 : ℝ) ^ xyzRoundingBits N hη ≤ η :=
  Nat.find_spec (exists_xyzRoundingBits N hη)

theorem xyzChainRound_energy {N : ℕ} (bits : ℕ) (H : XYZChain N) :
    |Emin (xyzChainRound bits H).toMatrix - Emin H.toMatrix| ≤
      (xyzCoefficientCount N : ℝ) / (2 : ℝ) ^ bits := by
  let D := xyzChainAdd (xyzChainRound bits H) (xyzChainScale (-1) H)
  have hD : D.toMatrix = (xyzChainRound bits H).toMatrix - H.toMatrix := by
    simp only [D, xyzChainAdd_toMatrix, xyzChainScale_toMatrix, Complex.ofReal_neg, Complex.ofReal_one,
      neg_smul, one_smul, sub_eq_add_neg]
  have : NeZero (2 ^ N) := ⟨by positivity⟩
  refine (emin_sub_abs_le_opNorm _ _).trans ?_
  rw [← hD]
  refine (xyzChain_opNorm_le_coefficients D).trans ?_
  let ρ := 1 / (2 : ℝ) ^ bits
  have hScalar : |D.scalar| ≤ ρ := by
    simpa only [D, xyzChainAdd, xyzChainScale, xyzChainRound, neg_one_mul, ← sub_eq_add_neg] using
      roundDyadic_error bits H.scalar
  have hBond (e : Fin (N - 1)) (a : PauliAxis) : |D.exchange e a| ≤ ρ := by
    simpa only [D, xyzChainAdd, xyzChainScale, xyzChainRound, neg_one_mul, ← sub_eq_add_neg] using
      roundDyadic_error bits (H.exchange e a)
  have hField (q : Fin N) (a : PauliAxis) : |D.field q a| ≤ ρ := by
    simpa only [D, xyzChainAdd, xyzChainScale, xyzChainRound, neg_one_mul, ← sub_eq_add_neg] using
      roundDyadic_error bits (H.field q a)
  have hAxes : Fintype.card PauliAxis = 3 := by decide
  calc
    _ ≤ ρ + (∑ _ : Fin (N - 1), ∑ _ : PauliAxis, ρ) + (∑ _ : Fin N, ∑ _ : PauliAxis, ρ) :=
      add_le_add (add_le_add hScalar (Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun a _ => hBond e a))
        (Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun a _ => hField q a)
    _ = _ := by
      simp only [xyzCoefficientCount, ρ, Finset.sum_const, Finset.card_univ, hAxes, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      ring

end
end QMA1D
