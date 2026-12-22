import QMA1D.ResponseMatrixWordBound

/-! A single comparison of masked integers certifies all dense matrix-product digits. -/

namespace QMA1D

def responsePackedCenterCheck (w stride count center power : ℕ) (z expected : ℤ) : Prop :=
  (responsePackedBiasedBits w (count * stride) z &&& responseCenterMask (w + 1) stride center power =
    responseCenterScatter (w + 1) stride center power (responsePackedBiasedBits w count expected)) ∧
  0 ≤ expected + (responseFastPackingBias w count : ℤ) ∧
  responsePackedBiasedBits w count expected < (1 <<< ((w + 1) * count))

instance (w stride count center power : ℕ) (z expected : ℤ) :
    Decidable (responsePackedCenterCheck w stride count center power z expected) := by
  unfold responsePackedCenterCheck
  infer_instance

/-- Comparison with an in-range candidate proves equality to the packed center coefficients. -/
theorem responsePackedCenterCheck_correct {stride count : ℕ} (w center power : ℕ)
    (hc : center < stride) (hcount : count ≤ 2^power)
    (x : Fin (count * stride) → ℤ)
    (hx : ∀ i, -((2 : ℕ)^w : ℤ) ≤ x i ∧ x i < ((2 : ℕ)^w : ℤ))
    (expected : ℤ)
    (h : responsePackedCenterCheck w stride count center power (responseSignedPack (2^w) x) expected) :
    responseSignedPack (2^w) (fun k : Fin count => x (finProdFinEquiv (k, ⟨center, hc⟩))) =
      expected := by
  let f (k : Fin count) := x (finProdFinEquiv (k, ⟨center, hc⟩))
  have hf (k : Fin count) := hx (finProdFinEquiv (k, ⟨center, hc⟩))
  have hLanes (k : Fin count) :
      responseWordLane (w + 1) (responsePackedBiasedBits w count (responseSignedPack (2^w) f)) k.val =
        responseWordLane (w + 1) (responsePackedBiasedBits w count expected) k.val := by
    let j : Fin (count * stride) := finProdFinEquiv (k, ⟨center, hc⟩)
    have hj : j.val = stride * k.val + center := by
      change center + stride * k.val = _
      exact Nat.add_comm _ _
    calc
      _ = responseWordLane (w + 1) (responsePackedBiasedBits w (count * stride) (responseSignedPack (2^w) x))
          j.val := by
        apply Int.ofNat.inj
        exact (responsePackedBiasedBits_lane w f hf k).trans
          (responsePackedBiasedBits_lane w x hx j).symm
      _ = _ := by
        rw [hj]
        exact responseCenterCheck_lane (w + 1) stride center power _ _ hc h.1 k.val (k.isLt.trans_le hcount)
  have he : responsePackedBiasedBits w count expected < 2^((w + 1) * count) := by
    simpa only [Nat.shiftLeft_eq, Nat.one_mul] using h.2.2
  have hh := responseWord_eq_of_lanes (responsePackedBiasedBits_lt w f hf) he hLanes
  have hℤ := congrArg (fun z : ℕ => (z : ℤ)) hh
  simp only [responsePackedBiasedBits,
    Int.toNat_of_nonneg (responsePackedBiasedBits_nonneg w f (fun k => (hf k).1)),
    Int.toNat_of_nonneg h.2.1] at hℤ
  exact add_right_cancel hℤ

end QMA1D
