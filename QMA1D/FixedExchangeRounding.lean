import QMA1D.XYZRounding

/-! Dyadic rounding of single-qubit fields in the fixed-exchange chain. -/

namespace QMA1D

noncomputable section

/-- Round the fields on the dyadic grid while keeping the exchange word exact. -/
def xyzRoundFields {N : ℕ} (bits : ℕ) (H : XYZChain N) : XYZChain N :=
  { H with field := fun q a => roundDyadic bits (H.field q a) }

@[simp] theorem xyzRoundFields_exchange {N : ℕ} (bits : ℕ) (H : XYZChain N) :
    (xyzRoundFields bits H).exchange = H.exchange := rfl

@[simp] theorem xyzRoundFields_scalar {N : ℕ} (bits : ℕ) (H : XYZChain N) :
    (xyzRoundFields bits H).scalar = H.scalar := rfl

/-- The operator norm is Lipschitz in the field coefficients at fixed exchange. -/
theorem xyzFields_opNorm_error {N : ℕ} (H R : XYZChain N) {η : ℝ}
    (hScalar : R.scalar=H.scalar) (hExchange : R.exchange=H.exchange)
    (hField : ∀ q a, |R.field q a-H.field q a|≤η) :
    opNorm (R.toMatrix-H.toMatrix)≤3*(N : ℝ)*η := by
  let D := xyzChainAdd R (xyzChainScale (-1) H)
  have hD : D.toMatrix = R.toMatrix - H.toMatrix := by
    simp only [D, xyzChainAdd_toMatrix, xyzChainScale_toMatrix, Complex.ofReal_neg, Complex.ofReal_one,
      neg_smul, one_smul, sub_eq_add_neg]
  have hScalar' : D.scalar = 0 := by simp [D,xyzChainAdd,xyzChainScale,hScalar]
  have hBond (e : Fin (N-1)) (a : PauliAxis) : D.exchange e a = 0 := by
    simp [D,xyzChainAdd,xyzChainScale,hExchange]
  have hField' (q : Fin N) (a : PauliAxis) : |D.field q a|≤η := by
    simpa only [D,xyzChainAdd,xyzChainScale,neg_one_mul,← sub_eq_add_neg] using hField q a
  rw [← hD]
  refine (xyzChain_opNorm_le_coefficients D).trans ?_
  simp only [hScalar',hBond,abs_zero,Finset.sum_const_zero,zero_add]
  calc
    _ ≤ ∑ _ : Fin N, ∑ _ : PauliAxis, η :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun a _ => hField' q a
    _ = _ := by
      have hCard : Fintype.card PauliAxis = 3 := by decide
      simp only [Finset.sum_const,Finset.card_univ,hCard,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
      ring

/-- The operator error is bounded by the number of rounded field components times the grid spacing. -/
theorem xyzRoundFields_opNorm_error {N : ℕ} (bits : ℕ) (H : XYZChain N) :
    opNorm ((xyzRoundFields bits H).toMatrix - H.toMatrix) ≤ 3 * (N : ℝ) / (2 : ℝ)^bits :=
  (xyzFields_opNorm_error H (xyzRoundFields bits H) rfl rfl
    (fun q a => roundDyadic_error bits (H.field q a))).trans_eq (by ring)

theorem xyzRoundFields_energy_error {N : ℕ} (bits : ℕ) (H : XYZChain N) :
    |Emin (xyzRoundFields bits H).toMatrix - Emin H.toMatrix| ≤ 3 * (N : ℝ) / (2 : ℝ)^bits := by
  letI : NeZero (2^N) := ⟨by positivity⟩
  exact (emin_sub_abs_le_opNorm _ _).trans (xyzRoundFields_opNorm_error bits H)

/-- The Euclidean error in one local field uses the same componentwise dyadic bound. -/
theorem xyzRoundFields_local_error_sq {N : ℕ} (bits : ℕ) (H : XYZChain N) (q : Fin N) :
    (∑ a : PauliAxis, ((xyzRoundFields bits H).field q a - H.field q a)^2) ≤
      3 * (1 / (2 : ℝ)^bits)^2 := by
  calc
    _ ≤ ∑ _ : PauliAxis, (1 / (2 : ℝ)^bits)^2 := by
      refine Finset.sum_le_sum fun a _ => ?_
      change ((roundDyadic bits (H.field q a) : ℝ) - H.field q a)^2 ≤ (1 / (2 : ℝ)^bits)^2
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ 1 / (2 : ℝ)^bits)]
      exact roundDyadic_error bits (H.field q a)
    _ = _ := by
      have hCard : Fintype.card PauliAxis = 3 := by decide
      simp only [Finset.sum_const, Finset.card_univ, hCard, nsmul_eq_mul, Nat.cast_ofNat]

end

end QMA1D
