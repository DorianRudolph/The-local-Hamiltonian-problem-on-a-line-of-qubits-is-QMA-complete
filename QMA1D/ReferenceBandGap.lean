import QMA1D.EigenvalueCounting
import QMA1D.ReferenceChain

/-! The encoded ground band stays separated under a small Hermitian perturbation. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem complement_range_eq_ker (P : Matrix ι ι ℂ) (hP : P * P = P) :
    LinearMap.range (1 - P).mulVecLin = LinearMap.ker P.mulVecLin := by
  have hPQ : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hP, sub_self]
  ext x
  change (∃ y, (1 - P) *ᵥ y = x) ↔ P *ᵥ x = 0
  constructor
  · rintro ⟨y, rfl⟩
    rw [Matrix.mulVec_mulVec, hPQ, Matrix.zero_mulVec]
  · intro hx
    exact ⟨x, by rw [Matrix.sub_mulVec, Matrix.one_mulVec, hx, sub_zero]⟩

/-- A Hermitian perturbation of norm at most `v` leaves the ground-space eigenvalue
count intact below the midpoint of the original gap. -/
theorem eigenvalues_ground_band (H V P : Matrix ι ι ℂ) (hH : H.IsHermitian) (hV : V.IsHermitian)
    (hP : P * P = P) (hHP : H * P = 0) {g v : ℝ}
    (hGap : (H - (g : ℂ) • (1 - P)).PosSemidef) (hv : opNorm V ≤ v) (hvGap : v < g / 2) :
    let hA := hH.add hV
    haveI : DecidablePred (fun i => hA.eigenvalues i ≤ v) := Classical.decPred _
    Fintype.card {i // hA.eigenvalues i ≤ v} = Module.finrank ℂ (LinearMap.range P.mulVecLin) ∧
      ∀ i, hA.eigenvalues i ≤ v ∨ g - v ≤ hA.eigenvalues i := by
  classical
  let A := H + V
  let hA : A.IsHermitian := hH.add hV
  let Q : Matrix ι ι ℂ := 1 - P
  let G := LinearMap.range P.mulVecLin
  let K := LinearMap.range Q.mulVecLin
  have hDim : Module.finrank ℂ G + Module.finrank ℂ K = Fintype.card ι := by
    change Module.finrank ℂ (LinearMap.range P.mulVecLin) +
      Module.finrank ℂ (LinearMap.range (1 - P).mulVecLin) = _
    rw [complement_range_eq_ker P hP, LinearMap.finrank_range_add_finrank_ker,
      Module.finrank_fintype_fun_eq_card]
  have hRayleigh (x : ι → ℂ) : rayleigh A x = rayleigh H x + rayleigh V x := by
    simp only [A, rayleigh, Matrix.add_mulVec, innerVec_add_right, Complex.add_re]
  have hAbs (x : ι → ℂ) : |rayleigh V x| ≤ v * vecNormSq x :=
    (rayleigh_abs_le_opNorm V x).trans (mul_le_mul_of_nonneg_right hv (vecNormSq_nonneg x))
  have hUpper : ∀ x ∈ G, rayleigh A x ≤ v * vecNormSq x := by
    rintro x ⟨y, rfl⟩
    change rayleigh A (P *ᵥ y) ≤ _
    have hZ : H *ᵥ (P *ᵥ y) = 0 := by rw [Matrix.mulVec_mulVec, hHP, Matrix.zero_mulVec]
    rw [hRayleigh, show rayleigh H (P *ᵥ y) = 0 by simp [rayleigh, hZ, innerVec], zero_add]
    exact (abs_le.mp (hAbs _)).2
  have hQQ : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP, sub_self, sub_zero]
  have hLower : ∀ x ∈ K, (g - v) * vecNormSq x ≤ rayleigh A x := by
    rintro x ⟨y, rfl⟩
    change (g - v) * vecNormSq (Q *ᵥ y) ≤ rayleigh A (Q *ᵥ y)
    have hQ : Q *ᵥ (Q *ᵥ y) = Q *ᵥ y := by rw [Matrix.mulVec_mulVec, hQQ]
    have hBase := matLe_of_posSemidef_sub hGap (Q *ᵥ y)
    change rayleigh ((g : ℂ) • Q) (Q *ᵥ y) ≤ rayleigh H (Q *ᵥ y) at hBase
    rw [rayleigh_real_smul, show rayleigh Q (Q *ᵥ y) = vecNormSq (Q *ᵥ y) by rw [rayleigh,hQ,vecNormSq]] at hBase
    rw [hRayleigh, sub_mul]
    linarith [(abs_le.mp (hAbs (Q *ᵥ y))).1]
  let lo (i : ι) := hA.eigenvalues i ≤ v
  let hi (i : ι) := g - v ≤ hA.eigenvalues i
  have hLo : Module.finrank ℂ G ≤ Fintype.card {i // lo i} := finrank_le_card_eigenvalues_le hA G v hUpper
  have hHi : Module.finrank ℂ K ≤ Fintype.card {i // hi i} := finrank_le_card_eigenvalues_ge hA K (g-v) hLower
  have hSeparated (i : ι) (hhi : hi i) : ¬lo i := by
    intro hlo
    change g - v ≤ hA.eigenvalues i at hhi
    change hA.eigenvalues i ≤ v at hlo
    linarith
  let embed : {i // hi i} ↪ {i // ¬lo i} :=
    ⟨fun i => ⟨i.val, hSeparated i.val i.property⟩,
      fun i j h => Subtype.ext (congrArg (fun z : {i // ¬lo i} => z.val) h)⟩
  have hCard := Fintype.card_le_of_embedding embed
  have hCompl := Fintype.card_subtype_compl lo
  have hLoMax := Fintype.card_subtype_le (p := lo)
  have hCardEq : Fintype.card {i // hi i} = Fintype.card {i // ¬lo i} := by omega
  have hSurj : Function.Surjective embed := (Fintype.bijective_iff_injective_and_card _).2 ⟨embed.injective, hCardEq⟩ |>.2
  constructor
  · change Fintype.card {i // lo i} = Module.finrank ℂ G
    omega
  · intro i
    by_cases h : lo i
    · exact Or.inl h
    · obtain ⟨j, hj⟩ := hSurj ⟨i, h⟩
      have hji : j.val = i := congrArg (fun z : {i // ¬lo i} => z.val) hj
      exact Or.inr (by rw [← hji]; exact j.property)

/-- Exactly one encoded qubit per core remains in the low band of the perturbed reference chain. -/
theorem referenceChain_perturbed_band (m : ℕ)
    (V : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ) (hV : V.IsHermitian) {v : ℝ}
    (hv : opNorm V ≤ v) (hvGap : v < referenceChainGap / 2) :
    let hA := (referenceChainH0_posSemidef m).isHermitian.add hV
    haveI : DecidablePred (fun i => hA.eigenvalues i ≤ v) := Classical.decPred _
    Fintype.card {i // hA.eigenvalues i ≤ v} = 2^(m+1) ∧
      ∀ i, hA.eigenvalues i ≤ v ∨ referenceChainGap - v ≤ hA.eigenvalues i := by
  have h := eigenvalues_ground_band (referenceChainH0 m) V (referenceChainProjector m)
    (referenceChainH0_posSemidef m).isHermitian hV (referenceChainProjector_sq m)
    (referenceChainH0_mul_projector m) (referenceChainH0_gap m) hv hvGap
  refine ⟨h.1.trans ?_, h.2⟩
  rw [← referenceChainH0_kernel, referenceChainH0_kernel_finrank]

end

end QMA1D
