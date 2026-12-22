import QMA1D.PhysicalPathOrder
import QMA1D.MediatorPathSupport

/-! Local operators transported from the physical blocks to the ordered qubit path. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

/-- The embedding of the qubits of a physical block into the ordered chain. -/
def pathBlockQubit {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n) : Fin (pathParentBlockLength b) ↪ Fin (nPath n) where
  toFun q := pathParentQubitEquiv hn ⟨b, q⟩
  inj' := fun _ _ h => eq_of_heq (Sigma.mk.inj_iff.mp ((pathParentQubitEquiv hn).injective h)).2

/-- Read the qubits of a block from an ordered spin configuration. -/
def pathReadBlock {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n) (x : SpinConfig 2 (nPath n)) :
    SpinConfig 2 (pathParentBlockLength b) := fun q => x (pathBlockQubit hn b q)

theorem pathPhysicalSpinEquiv_symm_apply {n : ℕ} (hn : 1 ≤ n) (x : SpinConfig 2 (nPath n))
    (b : PathParentBlock n) :
    (pathPhysicalSpinEquiv hn).symm x b = spinBasis 2 (pathParentBlockLength b) (pathReadBlock hn b x) := rfl

private theorem pathBlockQubit_disjoint {n : ℕ} (hn : 1 ≤ n) {b c : PathParentBlock n} (h : b ≠ c)
    (p : Fin (pathParentBlockLength b)) (q : Fin (pathParentBlockLength c)) :
    pathBlockQubit hn b p ≠ pathBlockQubit hn c q := fun he =>
  h (congrArg Sigma.fst ((pathParentQubitEquiv hn).injective he))

private theorem pathBlockSpectators_iff {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n)
    (J : Finset (Fin (pathParentBlockLength b))) (x y : SpinConfig 2 (nPath n)) :
    (∀ j ∉ J.map (pathBlockQubit hn b), x j = y j) ↔
      (∀ c : {c // c ≠ b}, pathReadBlock hn c x = pathReadBlock hn c y) ∧
        ∀ q ∉ J, pathReadBlock hn b x q = pathReadBlock hn b y q := by
  constructor
  · intro h
    constructor
    · intro c
      funext q
      apply h
      intro hq
      obtain ⟨p, _, hp⟩ := Finset.mem_map.mp hq
      exact pathBlockQubit_disjoint hn c.property q p hp.symm
    · intro q hq
      apply h
      intro hq'
      obtain ⟨p, hp, hpq⟩ := Finset.mem_map.mp hq'
      exact hq ((pathBlockQubit hn b).injective hpq ▸ hp)
  · rintro ⟨hOther, hLocal⟩ j hj
    obtain ⟨⟨c, q⟩, rfl⟩ := (pathParentQubitEquiv hn).surjective j
    by_cases hc : c = b
    · subst c
      exact hLocal q (fun hq => hj (Finset.mem_map.mpr ⟨q, hq, rfl⟩))
    · exact congrFun (hOther ⟨c, hc⟩) q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- A local operator on one block keeps the same matrix on its mapped support in qubit order. -/
theorem pathOrdered_liftSite_localMatrix {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n)
    {α : Type*} (J : Finset (Fin (pathParentBlockLength b)))
    (f : SpinConfig 2 (pathParentBlockLength b) → α) (M : Matrix α α ℂ) :
    Matrix.reindex (pathPhysicalSpinEquiv hn) (pathPhysicalSpinEquiv hn)
      (liftSite (ι := fun c : PathParentBlock n => Fin (2 ^ pathParentBlockLength c)) b
        (Matrix.reindex (spinBasis 2 (pathParentBlockLength b)) (spinBasis 2 (pathParentBlockLength b))
          (localMatrix J f M))) =
      localMatrix (J.map (pathBlockQubit hn b)) (fun x => f (pathReadBlock hn b x)) M := by
  classical
  ext x y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, liftSite_apply_spectators]
  simp only [pathPhysicalSpinEquiv_symm_apply, Equiv.apply_eq_iff_eq, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, localMatrix, Matrix.of_apply, ← ite_and]
  exact ite_cond_congr (propext (pathBlockSpectators_iff hn b J x y).symm)

/-- In particular, a physical single-spin operator is inserted on its ordered qubit. -/
theorem pathOrdered_liftSite_qubitOperator {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n)
    (q : Fin (pathParentBlockLength b)) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex (pathPhysicalSpinEquiv hn) (pathPhysicalSpinEquiv hn)
      (liftSite (ι := fun c : PathParentBlock n => Fin (2 ^ pathParentBlockLength c)) b
        (physicalQubitOperator q A)) = embedSite (pathBlockQubit hn b q) A := by
  change Matrix.reindex (pathPhysicalSpinEquiv hn) (pathPhysicalSpinEquiv hn)
    (liftSite (ι := fun c : PathParentBlock n => Fin (2 ^ pathParentBlockLength c)) b
      (Matrix.reindex (spinBasis 2 (pathParentBlockLength b)) (spinBasis 2 (pathParentBlockLength b))
        (localMatrix {q} (fun x => x q) A))) = _
  rw [pathOrdered_liftSite_localMatrix, Finset.map_singleton]
  rfl

private theorem pathBlockQubit_not_mem_other_map {n : ℕ} (hn : 1 ≤ n) {b c : PathParentBlock n}
    (hbc : b ≠ c) (p : Fin (pathParentBlockLength b)) (J : Finset (Fin (pathParentBlockLength c))) :
    pathBlockQubit hn b p ∉ J.map (pathBlockQubit hn c) := by
  intro hp
  obtain ⟨q, _, hq⟩ := Finset.mem_map.mp hp
  exact pathBlockQubit_disjoint hn hbc p q hq.symm

private theorem pathBlockQubit_not_mem_own_map {n : ℕ} (hn : 1 ≤ n) {b : PathParentBlock n}
    (J : Finset (Fin (pathParentBlockLength b))) {p : Fin (pathParentBlockLength b)} (hp : p ∉ J) :
    pathBlockQubit hn b p ∉ J.map (pathBlockQubit hn b) := by
  intro hp'
  obtain ⟨q, hq, he⟩ := Finset.mem_map.mp hp'
  exact hp ((pathBlockQubit hn b).injective he ▸ hq)

private theorem pathPairSpectators_iff {n : ℕ} (hn : 1 ≤ n) {b c : PathParentBlock n} (hbc : b ≠ c)
    (J : Finset (Fin (pathParentBlockLength b))) (K : Finset (Fin (pathParentBlockLength c)))
    (x y : SpinConfig 2 (nPath n)) :
    (∀ j ∉ J.map (pathBlockQubit hn b) ∪ K.map (pathBlockQubit hn c), x j = y j) ↔
      (∀ d, d ≠ b → d ≠ c → pathReadBlock hn d x = pathReadBlock hn d y) ∧
        (∀ q ∉ K, pathReadBlock hn c x q = pathReadBlock hn c y q) ∧
        (∀ p ∉ J, pathReadBlock hn b x p = pathReadBlock hn b y p) := by
  classical
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · intro d hdb hdc
      funext q
      apply h
      simp only [Finset.mem_union, not_or]
      exact ⟨pathBlockQubit_not_mem_other_map hn hdb q J, pathBlockQubit_not_mem_other_map hn hdc q K⟩
    · intro q hq
      apply h
      simp only [Finset.mem_union, not_or]
      exact ⟨pathBlockQubit_not_mem_other_map hn hbc.symm q J, pathBlockQubit_not_mem_own_map hn K hq⟩
    · intro p hp
      apply h
      simp only [Finset.mem_union, not_or]
      exact ⟨pathBlockQubit_not_mem_own_map hn J hp, pathBlockQubit_not_mem_other_map hn hbc p K⟩
  · rintro ⟨hOther, hC, hB⟩ j hj
    obtain ⟨⟨d, q⟩, rfl⟩ := (pathParentQubitEquiv hn).surjective j
    rw [Finset.mem_union, not_or] at hj
    by_cases hdb : d = b
    · subst d
      exact hB q (fun hq => hj.1 (Finset.mem_map.mpr ⟨q, hq, rfl⟩))
    · by_cases hdc : d = c
      · subst d
        exact hC q (fun hq => hj.2 (Finset.mem_map.mpr ⟨q, hq, rfl⟩))
      · exact congrFun (hOther d hdb hdc) q

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- The tensor product of local operators in two blocks is supported on the union of their mapped supports. -/
theorem pathOrdered_liftSitePair_localMatrix {n : ℕ} (hn : 1 ≤ n) (b c : PathParentBlock n) (hbc : b ≠ c)
    {α β : Type*} (J : Finset (Fin (pathParentBlockLength b))) (K : Finset (Fin (pathParentBlockLength c)))
    (f : SpinConfig 2 (pathParentBlockLength b) → α) (g : SpinConfig 2 (pathParentBlockLength c) → β)
    (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix.reindex (pathPhysicalSpinEquiv hn) (pathPhysicalSpinEquiv hn)
      (liftSitePair (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)) b c hbc
        ((Matrix.reindex (spinBasis 2 (pathParentBlockLength b)) (spinBasis 2 (pathParentBlockLength b))
          (localMatrix J f A)) ⊗ₖ
         (Matrix.reindex (spinBasis 2 (pathParentBlockLength c)) (spinBasis 2 (pathParentBlockLength c))
          (localMatrix K g B)))) =
      localMatrix (J.map (pathBlockQubit hn b) ∪ K.map (pathBlockQubit hn c))
        (fun x => (f (pathReadBlock hn b x), g (pathReadBlock hn c x))) (A ⊗ₖ B) := by
  classical
  ext x y
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, liftSitePair_apply]
  simp only [pathPhysicalSpinEquiv_symm_apply, Equiv.apply_eq_iff_eq, Matrix.reindex_apply,
    Matrix.submatrix_apply, Equiv.symm_apply_apply, localMatrix, Matrix.of_apply, Matrix.kronecker_apply,
    ite_mul, mul_ite, mul_zero, zero_mul, ← ite_and]
  exact ite_cond_congr (propext (pathPairSpectators_iff hn hbc J K x y).symm)

/-- Place a two-block qubit coupling on the two corresponding ordered positions. -/
theorem pathOrdered_liftSitePair_qubitOperator {n : ℕ} (hn : 1 ≤ n)
    (b c : PathParentBlock n) (hbc : b ≠ c)
    (p : Fin (pathParentBlockLength b)) (q : Fin (pathParentBlockLength c))
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex (pathPhysicalSpinEquiv hn) (pathPhysicalSpinEquiv hn)
      (liftSitePair (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)) b c hbc
        (physicalQubitOperator p A ⊗ₖ physicalQubitOperator q B)) =
      localMatrix {pathBlockQubit hn b p, pathBlockQubit hn c q}
        (fun x => (x (pathBlockQubit hn b p), x (pathBlockQubit hn c q))) (A ⊗ₖ B) := by
  change Matrix.reindex (pathPhysicalSpinEquiv hn) (pathPhysicalSpinEquiv hn)
    (liftSitePair (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)) b c hbc
      ((Matrix.reindex (spinBasis 2 (pathParentBlockLength b)) (spinBasis 2 (pathParentBlockLength b))
        (localMatrix {p} (fun x => x p) A)) ⊗ₖ
       (Matrix.reindex (spinBasis 2 (pathParentBlockLength c)) (spinBasis 2 (pathParentBlockLength c))
        (localMatrix {q} (fun x => x q) B)))) = _
  rw [pathOrdered_liftSitePair_localMatrix, Finset.map_singleton, Finset.map_singleton]
  rfl

/-- The open-chain bond joining two adjacent positions, regardless of their order. -/
def pathAdjacentBond {N : ℕ} (p q : Fin N) (h : p.val + 1 = q.val ∨ q.val + 1 = p.val) : Fin (N - 1) :=
  ⟨min p.val q.val, by
    have := p.isLt
    have := q.isLt
    rcases h with h | h <;> omega⟩

theorem pathAdjacentBond_endpoints {N : ℕ} (p q : Fin N)
    (h : p.val + 1 = q.val ∨ q.val + 1 = p.val) :
    let e := pathAdjacentBond p q h
    (bondLeft e = p ∧ bondRight e = q) ∨ (bondLeft e = q ∧ bondRight e = p) := by
  intro e
  rcases h with h | h
  · left
    constructor <;> apply Fin.ext
    · change min p.val q.val = p.val
      omega
    · change min p.val q.val + 1 = q.val
      omega
  · right
    constructor <;> apply Fin.ext
    · change min p.val q.val = q.val
      omega
    · change min p.val q.val + 1 = p.val
      omega

/-- A matching-axis pair on adjacent positions gives the same bond in either order. -/
theorem localMatrix_matching_eq_embedBond {N : ℕ} (p q : Fin N)
    (h : p.val + 1 = q.val ∨ q.val + 1 = p.val) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    localMatrix {p, q} (fun x => (x p, x q)) (A ⊗ₖ A) = embedBond (pathAdjacentBond p q h) (A ⊗ₖ A) := by
  unfold embedBond
  rcases pathAdjacentBond_endpoints p q h with h | h
  · rw [h.1, h.2]
  · rw [h.1, h.2]
    ext x y
    simp only [localMatrix, Matrix.of_apply, Finset.pair_comm q p, Matrix.kronecker_apply,
      mul_comm (A (x q) (y q)) (A (x p) (y p))]

/-- The ordered bond corresponding to a local bond within one physical block. -/
def pathBlockBond {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n)
    (e : Fin (pathParentBlockLength b - 1)) : Fin (nPath n - 1) :=
  pathAdjacentBond (pathBlockQubit hn b (bondLeft e)) (pathBlockQubit hn b (bondRight e))
    (pathParentQubitEquiv_neighbors hn b (bondLeft e) (bondRight e) rfl)

theorem pathOrdered_liftSite_blockBond {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n)
    (e : Fin (pathParentBlockLength b - 1)) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.reindex (pathPhysicalSpinEquiv hn) (pathPhysicalSpinEquiv hn)
      (liftSite (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)) b
        (Matrix.reindex (spinBasis 2 (pathParentBlockLength b)) (spinBasis 2 (pathParentBlockLength b))
          (embedBond e (A ⊗ₖ A)))) =
    embedBond (pathBlockBond hn b e) (A ⊗ₖ A) := by
  conv_lhs => unfold embedBond
  rw [pathOrdered_liftSite_localMatrix, Finset.map_insert, Finset.map_singleton]
  exact localMatrix_matching_eq_embedBond _ _ _ A

private def pathBlockLift {n : ℕ} (b : PathParentBlock n) :
    Matrix (Fin (2 ^ pathParentBlockLength b)) (Fin (2 ^ pathParentBlockLength b)) ℂ →ₗ[ℂ]
      Matrix (PathPhysicalConfig n) (PathPhysicalConfig n) ℂ where
  toFun := liftSite (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)) b
  map_add' A B := by
    ext x y
    simp only [liftSite_eq_reindex, Matrix.add_kronecker, Matrix.reindex_apply,
      Matrix.submatrix_apply, Matrix.add_apply]
  map_smul' c A := by
    simpa only [RingHom.id_apply] using
      liftSite_smul (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)) b c A

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- Each physical block's XYZ couplings and fields retain their coefficients in qubit order. -/
theorem pathOrdered_liftSite_XYZ {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n)
    (H : XYZChain (pathParentBlockLength b)) :
    Matrix.reindex (pathPhysicalSpinEquiv hn) (pathPhysicalSpinEquiv hn)
      (liftSite (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)) b H.toMatrix) =
    (H.scalar : ℂ) • 1 +
      (∑ e : Fin (pathParentBlockLength b - 1), ∑ a : PauliAxis,
        (H.exchange e a : ℂ) • embedBond (pathBlockBond hn b e) (pauliMat a ⊗ₖ pauliMat a)) +
      (∑ q : Fin (pathParentBlockLength b), ∑ a : PauliAxis,
        (H.field q a : ℂ) • embedSite (pathBlockQubit hn b q) (pauliMat a)) := by
  let e := pathPhysicalSpinEquiv hn
  let f := spinBasis 2 (pathParentBlockLength b)
  let L := (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap.comp
      ((pathBlockLift b).comp (Matrix.reindexLinearEquiv ℂ ℂ f f).toLinearMap)
  have hOne : L 1 = 1 := by
    change Matrix.reindex e e (liftSite (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)) b
      (Matrix.reindex f f (1 : Matrix (SpinConfig 2 (pathParentBlockLength b)) _ ℂ))) = 1
    simp only [Matrix.reindex_apply, Matrix.submatrix_one_equiv, liftSite_one]
  change L ((H.scalar : ℂ) • 1 + _ + _) = _
  simp only [map_add, map_sum, map_smul, hOne]
  have hBond (j : Fin (pathParentBlockLength b - 1)) (a : PauliAxis) :
      L (embedBond j (pauliMat a ⊗ₖ pauliMat a)) =
        embedBond (pathBlockBond hn b j) (pauliMat a ⊗ₖ pauliMat a) :=
    pathOrdered_liftSite_blockBond hn b j (pauliMat a)
  have hField (j : Fin (pathParentBlockLength b)) (a : PauliAxis) :
      L (embedSite j (pauliMat a)) = embedSite (pathBlockQubit hn b j) (pauliMat a) :=
    pathOrdered_liftSite_qubitOperator hn b j (pauliMat a)
  simp only [hBond, hField]

/-- The ordered parent penalty is the sum of the explicitly placed parent blocks. -/
theorem pathOrdered_parentHamiltonian {n : ℕ} (hn : 1 ≤ n) :
    Matrix.reindex (pathPhysicalSpinEquiv hn) (pathPhysicalSpinEquiv hn) (pathParentHamiltonian n) =
      ∑ b : PathParentBlock n,
        let H := pathParentBlockChain b
        (H.scalar : ℂ) • 1 +
          (∑ e : Fin (pathParentBlockLength b - 1), ∑ a : PauliAxis,
            (H.exchange e a : ℂ) • embedBond (pathBlockBond hn b e) (pauliMat a ⊗ₖ pauliMat a)) +
          (∑ q : Fin (pathParentBlockLength b), ∑ a : PauliAxis,
            (H.field q a : ℂ) • embedSite (pathBlockQubit hn b q) (pauliMat a)) := by
  let e := pathPhysicalSpinEquiv hn
  change Matrix.reindexLinearEquiv ℂ ℂ e e
    (∑ b, liftSite (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)) b
      (pathParentBlockChain b).toMatrix) = _
  simp only [map_sum, Matrix.coe_reindexLinearEquiv, e, pathOrdered_liftSite_XYZ]

end
end QMA1D
