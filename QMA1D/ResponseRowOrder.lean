import QMA1D.ResponseDyadicSource

/-! The big-endian bit order and flattened row numbers used by the response witness. -/

namespace QMA1D

open Matrix

/-- Big-endian numbering of a computational spin configuration. -/
def responseSpinNumbering (n : ℕ) : SpinConfig 2 n ≃ Fin (2 ^ n) :=
  (show SpinConfig 2 n ≃ SpinConfig 2 n from
    { toFun := fun x j => x j.rev
      invFun := fun x j => x j.rev
      left_inv := fun x => funext fun j => by simp
      right_inv := fun x => funext fun j => by simp }).trans finFunctionFinEquiv

theorem responseSpinNumbering_zero (n : ℕ) : responseSpinNumbering n 0 = 0 := by
  apply Fin.ext
  change (finFunctionFinEquiv (fun j : Fin n => (0 : SpinConfig 2 n) j.rev) : ℕ) = 0
  simp only [finFunctionFinEquiv_apply, Pi.zero_apply, Fin.val_zero, zero_mul, Finset.sum_const_zero]

theorem responseSpinNumbering_core (i : Fin 8) :
    responseSpinNumbering 3 (responseCoreBasis i) = i := by
  rw [responseCoreBasis_apply]
  exact (by decide +kernel : ∀ k : Fin 8, responseSpinNumbering 3 (responseCoreBits k) = k) i

private theorem responseMediatorNumbering_nonzero (v : ResponseMediatorExcited) :
    responseSpinNumbering 10 v.val ≠ 0 := by
  intro hv
  rw [← responseSpinNumbering_zero] at hv
  exact v.property ((responseSpinNumbering 10).injective hv)

/-- The non-vacuum mediator configurations use the labels obtained by subtracting one
from their positive big-endian bit masks. -/
def responseMediatorNumbering : ResponseMediatorExcited ≃ Fin 1023 where
  toFun v := ⟨(responseSpinNumbering 10 v.val).val - 1, by
    have hh := (responseSpinNumbering 10 v.val).isLt
    omega⟩
  invFun k := ⟨(responseSpinNumbering 10).symm k.succ, by
    intro h
    have hh := congrArg (responseSpinNumbering 10) h
    rw [Equiv.apply_symm_apply, responseSpinNumbering_zero] at hh
    exact Fin.succ_ne_zero k hh⟩
  left_inv v := by
    apply Subtype.ext
    apply (responseSpinNumbering 10).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    have h := responseMediatorNumbering_nonzero v
    have hh : (responseSpinNumbering 10 v.val).val ≠ 0 := fun h' => h (Fin.ext h')
    change ((responseSpinNumbering 10 v.val).val - 1) + 1 = (responseSpinNumbering 10 v.val).val
    omega
  right_inv k := by
    apply Fin.ext
    change (responseSpinNumbering 10 ((responseSpinNumbering 10).symm k.succ)).val - 1 = k.val
    rw [Equiv.apply_symm_apply]
    simp

/-- Read the flattened physical row in the certificate's left core, mediator, right core order. -/
def responseCertificateRowEquiv : ResponseExcitedState ≃ Fin 65472 :=
  responseExcitedTripletEquiv.trans
    ((Equiv.prodCongr (responseSpinNumbering 3)
      ((Equiv.prodCongr responseMediatorNumbering (responseSpinNumbering 3)).trans
        (finProdFinEquiv : Fin 1023 × Fin 8 ≃ Fin 8184))).trans
      (finProdFinEquiv : Fin 8 × Fin 8184 ≃ Fin 65472))

theorem responseCertificateRowEquiv_value (x : ResponseExcitedState) :
    (responseCertificateRowEquiv x).val =
      ((responseSpinNumbering 3 (responseExcitedTripletEquiv x).1).val * 1023 +
        (responseMediatorNumbering (responseExcitedTripletEquiv x).2.1).val) * 8 +
      (responseSpinNumbering 3 (responseExcitedTripletEquiv x).2.2).val := by
  let v := responseExcitedTripletEquiv x
  change (responseSpinNumbering 3 v.2.2).val + 8 * (responseMediatorNumbering v.2.1).val +
    8184 * (responseSpinNumbering 3 v.1).val =
      ((responseSpinNumbering 3 v.1).val * 1023 + (responseMediatorNumbering v.2.1).val) * 8 +
        (responseSpinNumbering 3 v.2.2).val
  ring

theorem responseMediatorNumbering_flip (j : Fin 6) :
    (responseMediatorNumbering (responseSingleFlip j)).val = 2 ^ (9 - (responseActiveSite j).val) - 1 :=
  (by decide +kernel : ∀ k : Fin 6,
    (responseMediatorNumbering (responseSingleFlip k)).val = 2 ^ (9 - (responseActiveSite k).val) - 1) j

/-- The state supporting a source column in a given pair of physical core coordinates. -/
noncomputable def responseCertificateSourceState (l r : Fin 8) (j : Fin 6) : ResponseExcitedState :=
  responseExcitedTripletEquiv.symm (responseCoreBasis l, (responseSingleFlip j, responseCoreBasis r))

theorem responseCertificateSourceState_row (l r : Fin 8) (j : Fin 6) :
    (responseCertificateRowEquiv (responseCertificateSourceState l r j)).val =
      (l.val * 1023 + (2 ^ (9 - (responseActiveSite j).val) - 1)) * 8 + r.val := by
  rw [responseCertificateRowEquiv_value, responseCertificateSourceState, Equiv.apply_symm_apply]
  rw [responseSpinNumbering_core, responseSpinNumbering_core, responseMediatorNumbering_flip]

theorem responseCertificateSourceState_entry (l r : Fin 8) (j : Fin 6) (a b : Fin 2) :
    responseDyadicSource (responseCertificateSourceState l r j)
      (responseGramIndex j (finProdFinEquiv (a, b))) =
      (responseRoundSourceNumerator (responseCalibrationBasisNum l a *
        responseCalibrationBasisNum r b) : ℂ) / 2 ^ 256 := by
  unfold responseDyadicSource responseSourceProductNumerator responseCertificateSourceState
  simp only [Equiv.apply_symm_apply, responseSourceColumnEquiv_apply,
    Equiv.symm_apply_apply, ↓reduceIte]


end QMA1D
