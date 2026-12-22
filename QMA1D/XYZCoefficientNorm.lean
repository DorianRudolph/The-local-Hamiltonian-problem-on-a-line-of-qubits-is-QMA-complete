import QMA1D.PauliWordNorm

/-! The operator norm controls the individual scalar, exchange, and field coefficients. -/

namespace QMA1D

open Matrix

abbrev XYZPauliTerm (n : ℕ) := Unit ⊕ ((Fin (n - 1) × PauliAxis) ⊕ (Fin n × PauliAxis))

def xyzTermWord {n : ℕ} : XYZPauliTerm n → Fin n → Option PauliAxis
  | .inl _, _ => none
  | .inr (.inl (e, a)), j => if j = bondLeft e ∨ j = bondRight e then some a else none
  | .inr (.inr (i, a)), j => if j = i then some a else none

noncomputable section

def xyzTermCoefficient {n : ℕ} (H : XYZChain n) : XYZPauliTerm n → ℝ
  | .inl _ => H.scalar
  | .inr (.inl (e, a)) => H.exchange e a
  | .inr (.inr (i, a)) => H.field i a

private def xyzTermSupport {n : ℕ} (r : XYZPauliTerm n) : Finset (Fin n) :=
  Finset.univ.filter fun j => xyzTermWord r j ≠ none

private theorem xyzTermSupport_scalar {n : ℕ} :
    xyzTermSupport (n := n) (.inl ()) = ∅ := by ext j; simp [xyzTermSupport, xyzTermWord]

private theorem xyzTermSupport_site {n : ℕ} (i : Fin n) (a : PauliAxis) :
    xyzTermSupport (n := n) (.inr (.inr (i, a))) = {i} := by
  ext j
  by_cases hj : j = i <;> simp [xyzTermSupport, xyzTermWord, hj]

private theorem xyzTermSupport_bond {n : ℕ} (e : Fin (n - 1)) (a : PauliAxis) :
    xyzTermSupport (.inr (.inl (e, a))) = {bondLeft e, bondRight e} := by
  ext j
  by_cases hj : j = bondLeft e ∨ j = bondRight e <;> simp [xyzTermSupport, xyzTermWord, hj] <;> tauto

private theorem xyzBond_ne {n : ℕ} (e : Fin (n - 1)) : bondLeft e ≠ bondRight e := by
  intro h
  have hh := congrArg Fin.val h
  change e.val = e.val + 1 at hh
  omega

private theorem xyzTermWord_injective (n : ℕ) : Function.Injective (xyzTermWord (n := n)) := by
  intro r s h
  have hs : xyzTermSupport r = xyzTermSupport s := by unfold xyzTermSupport; rw [h]
  have hc := congrArg Finset.card hs
  have hCardBond (e : Fin (n - 1)) (a : PauliAxis) :
      (xyzTermSupport (.inr (.inl (e, a)))).card = 2 := by
    rw [xyzTermSupport_bond]
    exact Finset.card_pair_eq_two_iff.mpr (xyzBond_ne e)
  rcases r with u | (⟨e, a⟩ | ⟨i, a⟩) <;> rcases s with v | (⟨f, b⟩ | ⟨j, b⟩)
  all_goals try cases u
  all_goals try cases v
  all_goals try (simp [xyzTermSupport_scalar, xyzTermSupport_site, hCardBond] at hc <;> omega)
  · rfl
  · rw [xyzTermSupport_bond, xyzTermSupport_bond] at hs
    have hef : bondLeft e = bondLeft f ∨ bondLeft e = bondRight f := by
      have hm : bondLeft e ∈ ({bondLeft f, bondRight f} : Finset (Fin n)) := hs ▸ Finset.mem_insert_self _ _
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have hfe : bondLeft f = bondLeft e ∨ bondLeft f = bondRight e := by
      have hm : bondLeft f ∈ ({bondLeft e, bondRight e} : Finset (Fin n)) := hs.symm ▸ Finset.mem_insert_self _ _
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
    have he : e = f := by
      apply Fin.ext
      have hEF : e.val = f.val ∨ e.val = f.val + 1 :=
        hef.imp (congrArg (fun j : Fin n => j.val)) (congrArg (fun j : Fin n => j.val))
      have hFE : f.val = e.val ∨ f.val = e.val + 1 :=
        hfe.imp (congrArg (fun j : Fin n => j.val)) (congrArg (fun j : Fin n => j.val))
      omega
    subst f
    have hab := congrFun h (bondLeft e)
    simp only [xyzTermWord, true_or, ite_true, Option.some.injEq] at hab
    rw [hab]
  · rw [xyzTermSupport_site, xyzTermSupport_site, Finset.singleton_inj] at hs
    subst j
    have hab := congrFun h i
    simp only [xyzTermWord, ite_true, Option.some.injEq] at hab
    rw [hab]

theorem xyzTermWord_expansion {n : ℕ} (H : XYZChain n) :
    (∑ r : XYZPauliTerm n, (xyzTermCoefficient H r : ℂ) • pauliWord (xyzTermWord r)) =
      Matrix.reindex (spinBasis 2 n).symm (spinBasis 2 n).symm H.toMatrix := by
  change _ = (Matrix.reindex (spinBasis 2 n) (spinBasis 2 n)).symm H.toMatrix
  rw [XYZChain.toMatrix, Equiv.symm_apply_apply]
  have hS (u : Unit) : xyzTermWord (n := n) (.inl u) = fun _ => none := rfl
  have hE (e : Fin (n - 1)) (a : PauliAxis) :
      xyzTermWord (.inr (.inl (e, a))) = (fun j => if j = bondLeft e ∨ j = bondRight e then some a else none) := rfl
  have hF (i : Fin n) (a : PauliAxis) :
      xyzTermWord (n := n) (.inr (.inr (i, a))) = (fun j => if j = i then some a else none) := rfl
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, xyzTermCoefficient, hS, hE, hF,
    pauliWord_identity, pauliWord_site, pauliWord_bond, add_assoc]

/-- Every XYZ coefficient has absolute value at most the spectral norm of its matrix. -/
theorem xyzChain_coefficients_le_opNorm {n : ℕ} (H : XYZChain n) :
    |H.scalar| ≤ opNorm H.toMatrix ∧
      (∀ e a, |H.exchange e a| ≤ opNorm H.toMatrix) ∧ (∀ i a, |H.field i a| ≤ opNorm H.toMatrix) := by
  have h (r : XYZPauliTerm n) := pauliWord_coefficient_le_opNorm xyzTermWord
    (xyzTermWord_injective n) (xyzTermCoefficient H) r
  simp only [xyzTermWord_expansion, operatorNorm_reindex] at h
  exact ⟨h (.inl ()), fun e a => h (.inr (.inl (e, a))), fun i a => h (.inr (.inr (i, a)))⟩

end

end QMA1D
