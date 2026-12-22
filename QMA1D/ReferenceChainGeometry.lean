import QMA1D.ReferenceChain

/-! Interleaving the reference blocks in the physical open-chain order. -/

namespace QMA1D

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section

/-- With `m` mediators, the chain has `m` full cells and one final core. -/
def referenceChainLength (m : ℕ) : ℕ := 13 * m + 3

/-- Place the qubits in each cell in their physical order, with the core first. -/
def referencePhysicalPosition {m : ℕ} (b : ReferenceBlock m) :
    Fin (referenceBlockLength b) → Fin (referenceChainLength m) :=
  match b with
  | .inl c => fun q => ⟨13 * c.val + q.val, by
      have hc := c.isLt
      have hq : q.val < 3 := q.isLt
      unfold referenceChainLength
      omega⟩
  | .inr e => fun q => ⟨13 * e.val + 3 + q.val, by
      have he := e.isLt
      have hq : q.val < 10 := q.isLt
      unfold referenceChainLength
      omega⟩

private theorem referencePhysicalPosition_bijective (m : ℕ) :
    Function.Bijective (fun q : (Σ b : ReferenceBlock m, Fin (referenceBlockLength b)) =>
      referencePhysicalPosition q.1 q.2) := by
  constructor
  · rintro ⟨b, q⟩ ⟨c, r⟩ h
    have hh := congrArg Fin.val h
    cases b with
    | inl i =>
        have hq : q.val < 3 := q.isLt
        cases c with
        | inl j =>
            have hr : r.val < 3 := r.isLt
            change 13 * i.val + q.val = 13 * j.val + r.val at hh
            have hij : i = j := Fin.ext (by omega)
            subst j
            have hqr : q = r := Fin.ext (by omega)
            rw [hqr]
        | inr j =>
            have hr : r.val < 10 := r.isLt
            change 13 * i.val + q.val = 13 * j.val + 3 + r.val at hh
            omega
    | inr i =>
        have hq : q.val < 10 := q.isLt
        cases c with
        | inl j =>
            have hr : r.val < 3 := r.isLt
            change 13 * i.val + 3 + q.val = 13 * j.val + r.val at hh
            omega
        | inr j =>
            have hr : r.val < 10 := r.isLt
            change 13 * i.val + 3 + q.val = 13 * j.val + 3 + r.val at hh
            have hij : i = j := Fin.ext (by omega)
            subst j
            have hqr : q = r := Fin.ext (by omega)
            rw [hqr]
  · intro j
    have hj : j.val < 13 * m + 3 := j.isLt
    by_cases h : j.val % 13 < 3
    · let c : Fin (m + 1) := ⟨j.val / 13, by omega⟩
      let q : Fin 3 := ⟨j.val % 13, h⟩
      refine ⟨⟨.inl c, q⟩, Fin.ext ?_⟩
      change 13 * (j.val / 13) + j.val % 13 = j.val
      omega
    · let e : Fin m := ⟨j.val / 13, by omega⟩
      let q : Fin 10 := ⟨j.val % 13 - 3, by omega⟩
      refine ⟨⟨.inr e, q⟩, Fin.ext ?_⟩
      change 13 * (j.val / 13) + 3 + (j.val % 13 - 3) = j.val
      omega

/-- Each physical site has a unique block and within-block position. -/
def referencePhysicalSiteEquiv (m : ℕ) :
    (Σ b : ReferenceBlock m, Fin (referenceBlockLength b)) ≃ Fin (referenceChainLength m) :=
  Equiv.ofBijective (fun q => referencePhysicalPosition q.1 q.2) (referencePhysicalPosition_bijective m)

@[simp] theorem referencePhysicalSiteEquiv_apply (m : ℕ) (b : ReferenceBlock m)
    (q : Fin (referenceBlockLength b)) :
    referencePhysicalSiteEquiv m ⟨b, q⟩ = referencePhysicalPosition b q := rfl

/-- Read an ordered qubit configuration as one configuration per block. -/
def referenceBlockConfig (m : ℕ) : SpinConfig 2 (referenceChainLength m) ≃ ReferenceChainState m where
  toFun x b q := x (referencePhysicalPosition b q)
  invFun x j := let q := (referencePhysicalSiteEquiv m).symm j; x q.1 q.2
  left_inv x := by
    funext j
    exact congrArg x ((referencePhysicalSiteEquiv m).apply_symm_apply j)
  right_inv x := by
    funext b q
    exact congrArg (fun s : Σ b : ReferenceBlock m, Fin (referenceBlockLength b) => x s.1 s.2)
      ((referencePhysicalSiteEquiv m).symm_apply_apply ⟨b, q⟩)

/-- The reference Hamiltonian acting on the physically ordered chain. -/
def referenceOrderedH0 (m : ℕ) :
    Matrix (SpinConfig 2 (referenceChainLength m)) (SpinConfig 2 (referenceChainLength m)) ℂ :=
  (referenceChainH0 m).submatrix (referenceBlockConfig m) (referenceBlockConfig m)

/-- The ground projector in the physically ordered chain. -/
def referenceOrderedProjector (m : ℕ) :
    Matrix (SpinConfig 2 (referenceChainLength m)) (SpinConfig 2 (referenceChainLength m)) ℂ :=
  (referenceChainProjector m).submatrix (referenceBlockConfig m) (referenceBlockConfig m)

theorem referenceOrderedH0_gap (m : ℕ) :
    (referenceOrderedH0 m - (referenceChainGap : ℂ) • (1 - referenceOrderedProjector m)).PosSemidef := by
  let e := referenceBlockConfig m
  have h := (referenceChainH0_gap m).submatrix e
  change (referenceOrderedH0 m - (referenceChainGap : ℂ) •
    ((1 : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ).submatrix e e -
      referenceOrderedProjector m)).PosSemidef at h
  rwa [Matrix.submatrix_one_equiv] at h

theorem referenceOrderedH0_kernel (m : ℕ) :
    LinearMap.ker (referenceOrderedH0 m).mulVecLin =
      LinearMap.range (referenceOrderedProjector m).mulVecLin := by
  refine kernel_eq_range_of_projector_gap (lt_trans (by norm_num) referenceChainGap_gt)
    ((referenceChainProjector_hermitian m).submatrix _) ?_
    (matLe_of_posSemidef_sub (referenceOrderedH0_gap m)) ?_
  · rw [referenceOrderedProjector, Matrix.submatrix_mul_equiv, referenceChainProjector_sq]
  · rw [referenceOrderedH0, referenceOrderedProjector, Matrix.submatrix_mul_equiv,
      referenceChainH0_mul_projector]
    rfl

theorem referenceOrderedH0_kernel_finrank (m : ℕ) :
    Module.finrank ℂ (LinearMap.ker (referenceOrderedH0 m).mulVecLin) = 2 ^ (m + 1) := by
  rw [referenceOrderedH0_kernel]
  let R := referenceOrderedProjector m
  change Module.finrank ℂ (LinearMap.range R.toLin') = _
  have h : IsIdempotentElem R.toLin' := by
    change R.toLin'.comp R.toLin' = R.toLin'
    rw [← Matrix.toLin'_mul]
    simp only [R, referenceOrderedProjector, Matrix.submatrix_mul_equiv, referenceChainProjector_sq]
  have htrace := ((LinearMap.isProj_range_iff_isIdempotentElem _).2 h).trace
  have hr : R.trace = (referenceChainProjector m).trace :=
    Fintype.sum_equiv (referenceBlockConfig m) _ _ (fun _ => rfl)
  rw [Matrix.trace_toLin'_eq, hr, referenceChainProjector_trace] at htrace
  exact_mod_cast htrace.symm

/-- Reindex a block matrix into physical open-chain order. -/
def referenceOrderMatrix (m : ℕ) :
    Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ ≃ₗ[ℂ]
      Matrix (SpinConfig 2 (referenceChainLength m)) (SpinConfig 2 (referenceChainLength m)) ℂ :=
  Matrix.reindexLinearEquiv ℂ ℂ (referenceBlockConfig m).symm (referenceBlockConfig m).symm

theorem referenceOrderMatrix_apply (m : ℕ)
    (A : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ) :
    referenceOrderMatrix m A = A.submatrix (referenceBlockConfig m) (referenceBlockConfig m) := rfl

/-- Embedding an operator within a block and reordering the chain embeds it on the corresponding
physical spins, with identity on every spectator. -/
theorem referenceOrder_liftSite_localMatrix {m : ℕ} (b : ReferenceBlock m)
    (s : Finset (Fin (referenceBlockLength b))) {ι : Type*}
    (restrict : ReferenceBlockState b → ι) (A : Matrix ι ι ℂ) :
    referenceOrderMatrix m (liftSite b (localMatrix s restrict A)) =
      localMatrix (s.image (referencePhysicalPosition b))
        (fun x => restrict (referenceBlockConfig m x b)) A := by
  ext x y
  simp only [referenceOrderMatrix_apply, Matrix.submatrix_apply, liftSite_apply_spectators,
    localMatrix, Matrix.of_apply, Subtype.forall]
  have hGuard :
      ((∀ c, c ≠ b → referenceBlockConfig m x c = referenceBlockConfig m y c) ∧
        ∀ q ∉ s, referenceBlockConfig m x b q = referenceBlockConfig m y b q) ↔
      ∀ p ∉ s.image (referencePhysicalPosition b), x p = y p := by
    constructor
    · rintro ⟨hOther, hHere⟩ p hp
      obtain ⟨⟨c, q⟩, rfl⟩ := (referencePhysicalSiteEquiv m).surjective p
      by_cases hc : c = b
      · subst c
        exact hHere q (fun hq => hp (Finset.mem_image_of_mem _ hq))
      · exact congrFun (hOther c hc) q
    · intro h
      constructor
      · intro c hc
        funext q
        apply h
        rintro hImage
        obtain ⟨r, _, he⟩ := Finset.mem_image.mp hImage
        have hbr : (⟨b, r⟩ : Σ b : ReferenceBlock m, Fin (referenceBlockLength b)) = ⟨c, q⟩ :=
          (referencePhysicalSiteEquiv m).injective he
        exact hc (congrArg Sigma.fst hbr).symm
      · intro q hq
        apply h
        rintro hImage
        obtain ⟨r, hr, he⟩ := Finset.mem_image.mp hImage
        have hbr : (⟨b, r⟩ : Σ b : ReferenceBlock m, Fin (referenceBlockLength b)) = ⟨b, q⟩ :=
          (referencePhysicalSiteEquiv m).injective he
        injection hbr with _ hrq
        exact hq (hrq ▸ hr)
  rw [← ite_and]
  exact ite_cond_congr (propext hGuard)

theorem referenceOrder_liftSite_embedSite {m : ℕ} (b : ReferenceBlock m)
    (q : Fin (referenceBlockLength b)) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    referenceOrderMatrix m (liftSite b (embedSite q A)) = embedSite (referencePhysicalPosition b q) A := by
  unfold embedSite
  rw [referenceOrder_liftSite_localMatrix, Finset.image_singleton]
  rfl

/-- The physical bond of two consecutive qubits within a block. -/
def referencePhysicalBond {m : ℕ} (b : ReferenceBlock m)
    (e : Fin (referenceBlockLength b - 1)) : Fin (referenceChainLength m - 1) :=
  ⟨(referencePhysicalPosition b (bondLeft e)).val, by
    have hr := (referencePhysicalPosition b (bondRight e)).isLt
    cases b
    · change 13 * _ + e.val + 1 < 13 * m + 3 at hr
      change 13 * _ + e.val < 13 * m + 3 - 1
      omega
    · change 13 * _ + 3 + e.val + 1 < 13 * m + 3 at hr
      change 13 * _ + 3 + e.val < 13 * m + 3 - 1
      omega⟩

theorem referencePhysicalBond_left {m : ℕ} (b : ReferenceBlock m)
    (e : Fin (referenceBlockLength b - 1)) :
    bondLeft (referencePhysicalBond b e) = referencePhysicalPosition b (bondLeft e) := rfl

theorem referencePhysicalBond_right {m : ℕ} (b : ReferenceBlock m)
    (e : Fin (referenceBlockLength b - 1)) :
    bondRight (referencePhysicalBond b e) = referencePhysicalPosition b (bondRight e) := by
  apply Fin.ext
  cases b
  · change 13 * _ + e.val + 1 = 13 * _ + (e.val + 1)
    omega
  · change 13 * _ + 3 + e.val + 1 = 13 * _ + 3 + (e.val + 1)
    omega

theorem referenceOrder_liftSite_embedBond {m : ℕ} (b : ReferenceBlock m)
    (e : Fin (referenceBlockLength b - 1))
    (A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    referenceOrderMatrix m (liftSite b (embedBond e A)) = embedBond (referencePhysicalBond b e) A := by
  unfold embedBond
  rw [referenceOrder_liftSite_localMatrix, Finset.image_insert, Finset.image_singleton,
    referencePhysicalBond_left, referencePhysicalBond_right]
  rfl

end
end QMA1D
