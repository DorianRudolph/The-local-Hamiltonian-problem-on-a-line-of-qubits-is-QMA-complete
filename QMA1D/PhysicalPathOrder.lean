import QMA1D.PathParentBlocks

/-! The ordered qubit positions of the physical blocks in the first reduction. -/

namespace QMA1D

noncomputable section

/-- All but the final cell contain one data block followed by its three edge blocks. -/
def pathBlockCell {n : ℕ} : PathParentBlock n → Fin n
  | .inl i => i
  | .inr (.inl e) => bondLeft e
  | .inr (.inr (e, _)) => bondLeft e

/-- Offset of a block in its cell, before orienting the auxiliary coordinates. -/
def pathBlockOffset {n : ℕ} : PathParentBlock n → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 70
  | .inr (.inr (_, false)) => 7
  | .inr (.inr (_, true)) => 4166

private theorem pathBlockOffset_add_length_le {n : ℕ} (b : PathParentBlock n) :
    pathBlockOffset b + pathParentBlockLength b ≤ 4229 := by
  rcases b with _ | _ | ⟨_, _ | _⟩ <;> simp [pathBlockOffset, pathParentBlockLength, medD]

abbrev PathParentQubit (n : ℕ) := Σ b : PathParentBlock n, Fin (pathParentBlockLength b)

private theorem pathParentQubit_card (n : ℕ) : Fintype.card (PathParentQubit n) = nPath n := by
  simp only [PathParentQubit, Fintype.card_sigma, Fintype.card_fin, pathParentBlockLength_sum]

private def unorientedQubitIndex {n : ℕ} (hn : 1 ≤ n) (x : PathParentQubit n) : Fin (nPath n) :=
  ⟨4229 * (pathBlockCell x.1).val + pathBlockOffset x.1 + x.2.val, by
    have hLength : nPath n = 4229 * (n - 1) + 7 := by
      unfold nPath
      omega
    rw [hLength]
    rcases x with ⟨i | e | ⟨e, _ | _⟩, q⟩
    · have hq : q.val < 7 := q.isLt
      have hi := i.isLt
      change 4229 * i.val + 0 + q.val < _
      omega
    · have he := e.isLt
      have hq : q.val < 4096 := q.isLt
      change 4229 * e.val + 70 + q.val < _
      omega
    · have he := e.isLt
      have hq : q.val < 63 := q.isLt
      change 4229 * e.val + 7 + q.val < _
      omega
    · have he := e.isLt
      have hq : q.val < 63 := q.isLt
      change 4229 * e.val + 4166 + q.val < _
      omega⟩

private theorem pathBlock_eq_of_cell_and_offset {n : ℕ} (b c : PathParentBlock n)
    (q : Fin (pathParentBlockLength b)) (r : Fin (pathParentBlockLength c))
    (hCell : (pathBlockCell b).val = (pathBlockCell c).val)
    (hOffset : pathBlockOffset b + q.val = pathBlockOffset c + r.val) : b = c := by
  have hq := q.isLt
  have hr := r.isLt
  rcases b with b | b | ⟨b, _ | _⟩ <;> rcases c with c | c | ⟨c, _ | _⟩ <;>
    simp only [pathBlockCell, pathBlockOffset, pathParentBlockLength, bondLeft, medD] at hCell hOffset hq hr
  all_goals try (exfalso; omega)
  · exact congrArg Sum.inl (Fin.ext hCell)
  · exact congrArg Sum.inr (congrArg Sum.inl (Fin.ext hCell))
  · exact congrArg Sum.inr (congrArg Sum.inr (Prod.ext (Fin.ext hCell) rfl))
  · exact congrArg Sum.inr (congrArg Sum.inr (Prod.ext (Fin.ext hCell) rfl))

private theorem unorientedQubitIndex_injective {n : ℕ} (hn : 1 ≤ n) :
    Function.Injective (unorientedQubitIndex hn) := by
  rintro ⟨b, q⟩ ⟨c, r⟩ h
  have hv := congrArg Fin.val h
  change 4229 * (pathBlockCell b).val + pathBlockOffset b + q.val =
    4229 * (pathBlockCell c).val + pathBlockOffset c + r.val at hv
  have hb : pathBlockOffset b + q.val < 4229 := by
    have := q.isLt
    have := pathBlockOffset_add_length_le b
    omega
  have hc : pathBlockOffset c + r.val < 4229 := by
    have := r.isLt
    have := pathBlockOffset_add_length_le c
    omega
  have hCell : (pathBlockCell b).val = (pathBlockCell c).val := by omega
  have hOffset : pathBlockOffset b + q.val = pathBlockOffset c + r.val := by rw [hCell] at hv; omega
  have he := pathBlock_eq_of_cell_and_offset b c q r hCell hOffset
  subst c
  have hqr : q = r := Fin.ext (Nat.add_left_cancel hOffset)
  subst r
  rfl

private def unorientedQubitEquiv {n : ℕ} (hn : 1 ≤ n) : PathParentQubit n ≃ Fin (nPath n) :=
  Equiv.ofBijective (unorientedQubitIndex hn)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨unorientedQubitIndex_injective hn, by rw [pathParentQubit_card, Fintype.card_fin]⟩)

private def pathBlockLocalOrder {n : ℕ} :
    (b : PathParentBlock n) → Equiv.Perm (Fin (pathParentBlockLength b))
  | .inr (.inr (_, true)) => Fin.revPerm
  | _ => Equiv.refl _

/-- Place the blocks in nearest-neighbor order, reversing the right auxiliary of each edge. -/
def pathParentQubitEquiv {n : ℕ} (hn : 1 ≤ n) : PathParentQubit n ≃ Fin (nPath n) :=
  (Equiv.sigmaCongrRight pathBlockLocalOrder).trans (unorientedQubitEquiv hn)

theorem pathParentQubitEquiv_data {n : ℕ} (hn : 1 ≤ n) (i : Fin n) (q : Fin 7) :
    (pathParentQubitEquiv hn ⟨.inl i, q⟩).val = 4229 * i.val + q.val := rfl

theorem pathParentQubitEquiv_leftAux {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) (q : Fin 63) :
    (pathParentQubitEquiv hn ⟨.inr (.inr (e, false)), q⟩).val = 4229 * e.val + 7 + q.val := rfl

theorem pathParentQubitEquiv_mediator {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) (q : Fin medD) :
    (pathParentQubitEquiv hn ⟨.inr (.inl e), q⟩).val = 4229 * e.val + 70 + q.val := rfl

theorem pathParentQubitEquiv_rightAux {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) (q : Fin 63) :
    (pathParentQubitEquiv hn ⟨.inr (.inr (e, true)), q⟩).val = 4229 * e.val + 4166 + q.rev.val := rfl

/-- Regroup the physical computational basis into the ordered qubit string. -/
def pathPhysicalSpinEquiv {n : ℕ} (hn : 1 ≤ n) : PathPhysicalConfig n ≃ SpinConfig 2 (nPath n) where
  toFun x j :=
    let p := (pathParentQubitEquiv hn).symm j
    (spinBasis 2 (pathParentBlockLength p.1)).symm (x p.1) p.2
  invFun x b :=
    spinBasis 2 (pathParentBlockLength b) (fun q => x (pathParentQubitEquiv hn ⟨b, q⟩))
  left_inv x := by
    funext b
    calc
      _ = spinBasis 2 (pathParentBlockLength b) ((spinBasis 2 (pathParentBlockLength b)).symm (x b)) := by
        apply congrArg (spinBasis 2 (pathParentBlockLength b))
        funext q
        exact congrArg (fun p : PathParentQubit n => (spinBasis 2 (pathParentBlockLength p.1)).symm (x p.1) p.2)
          ((pathParentQubitEquiv hn).symm_apply_apply ⟨b, q⟩)
      _ = x b := (spinBasis 2 (pathParentBlockLength b)).apply_symm_apply (x b)
  right_inv x := by
    funext j
    simp only [Equiv.symm_apply_apply, Sigma.eta, Equiv.apply_symm_apply]

/-- Consecutive local qubits occupy adjacent positions of the path in one of the two orders. -/
theorem pathParentQubitEquiv_neighbors {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n)
    (p q : Fin (pathParentBlockLength b)) (h : p.val + 1 = q.val) :
    (pathParentQubitEquiv hn ⟨b, p⟩).val + 1 = (pathParentQubitEquiv hn ⟨b, q⟩).val ∨
    (pathParentQubitEquiv hn ⟨b, q⟩).val + 1 = (pathParentQubitEquiv hn ⟨b, p⟩).val := by
  rcases b with i | e | ⟨e, _ | _⟩
  · left
    rw [pathParentQubitEquiv_data, pathParentQubitEquiv_data]
    omega
  · left
    rw [pathParentQubitEquiv_mediator, pathParentQubitEquiv_mediator]
    omega
  · left
    rw [pathParentQubitEquiv_leftAux, pathParentQubitEquiv_leftAux]
    omega
  · right
    rw [pathParentQubitEquiv_rightAux, pathParentQubitEquiv_rightAux, Fin.val_rev, Fin.val_rev]
    have hq : q.val < 63 := q.isLt
    omega

/-- All four inter-block contacts of an edge are nearest-neighbor bonds in qubit order. -/
theorem pathParentQubitEquiv_contacts {n : ℕ} (hn : 1 ≤ n) (e : Fin (n - 1)) :
    (pathParentQubitEquiv hn ⟨.inl (bondLeft e), Fin.last 6⟩).val + 1 =
      (pathParentQubitEquiv hn ⟨.inr (.inr (e, false)), 0⟩).val ∧
    (pathParentQubitEquiv hn ⟨.inr (.inr (e, false)), Fin.last 62⟩).val + 1 =
      (pathParentQubitEquiv hn ⟨.inr (.inl e), 0⟩).val ∧
    (pathParentQubitEquiv hn ⟨.inr (.inl e), Fin.last 4095⟩).val + 1 =
      (pathParentQubitEquiv hn ⟨.inr (.inr (e, true)), Fin.last 62⟩).val ∧
    (pathParentQubitEquiv hn ⟨.inr (.inr (e, true)), 0⟩).val + 1 =
      (pathParentQubitEquiv hn ⟨.inl (bondRight e), 0⟩).val := by
  change
    (4229 * e.val + 6 + 1 = 4229 * e.val + 7) ∧
    (4229 * e.val + 7 + 62 + 1 = 4229 * e.val + 70) ∧
    (4229 * e.val + 70 + 4095 + 1 = 4229 * e.val + 4166) ∧
    (4229 * e.val + 4166 + 62 + 1 = 4229 * (e.val + 1))
  omega

theorem pathPhysicalSpinEquiv_apply_qubit {n : ℕ} (hn : 1 ≤ n) (x : PathPhysicalConfig n)
    (b : PathParentBlock n) (q : Fin (pathParentBlockLength b)) :
    pathPhysicalSpinEquiv hn x (pathParentQubitEquiv hn ⟨b, q⟩) =
      (spinBasis 2 (pathParentBlockLength b)).symm (x b) q :=
  congrArg (fun p : PathParentQubit n => (spinBasis 2 (pathParentBlockLength p.1)).symm (x p.1) p.2)
    ((pathParentQubitEquiv hn).symm_apply_apply ⟨b, q⟩)

end
end QMA1D
