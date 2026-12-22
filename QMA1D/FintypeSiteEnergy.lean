import QMA1D.SiteEnergyBudget
import QMA1D.SiteProductSupport
import QMA1D.MediatorEnergy

/-! Transport the site and mediator energy estimates to finite configuration spaces. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

private theorem vecNormSq_reindex_comp {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (v : β → ℂ) : vecNormSq (v ∘ e) = vecNormSq v := by
  simp only [vecNormSq_sum_normSq, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun _ => rfl

theorem emin_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (A : Matrix α α ℂ) : Emin (Matrix.reindex e e A) = Emin A := by
  unfold Emin
  congr 1
  ext r
  constructor
  · rintro ⟨v, hv, hr⟩
    rw [rayleigh_reindex] at hr
    exact ⟨v ∘ e, (vecNormSq_reindex_comp e v).trans hv, hr⟩
  · rintro ⟨v, hv, hr⟩
    refine ⟨v ∘ e.symm, (vecNormSq_reindex_comp e.symm v).trans hv, ?_⟩
    simpa only [rayleigh_reindex, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using hr

theorem matLe_reindex {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    {A B : Matrix α α ℂ} (h : matLe A B) : matLe (Matrix.reindex e e A) (Matrix.reindex e e B) := by
  intro v
  rw [rayleigh_reindex, rayleigh_reindex]
  exact h _

theorem matrixPullback_comp {α β γ : Type*} [Fintype α] [Fintype β]
    (U : Matrix α β ℂ) (Z : Matrix β γ ℂ) (A : Matrix α α ℂ) :
    matrixPullback Z (matrixPullback U A) = matrixPullback (U * Z) A := by
  change Zᴴ * (Uᴴ * A * U) * Z = (U * Z)ᴴ * A * (U * Z)
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem reindex_mul_matrix {α β γ α' β' γ' : Type*} [Fintype β] [Fintype β']
    (e : α ≃ α') (f : β ≃ β') (g : γ ≃ γ') (A : Matrix α β ℂ) (B : Matrix β γ ℂ) :
    Matrix.reindex e f A * Matrix.reindex f g B = Matrix.reindex e g (A * B) := by
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

private def finReindexedIsometry {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (U : Matrix α β ℂ) (hU : Uᴴ * U = 1) : Isometry (Fintype.card α) (Fintype.card β) where
  mat := Matrix.reindex (Fintype.equivFin α) (Fintype.equivFin β) U
  is_iso := by
    rw [Matrix.conjTranspose_reindex, reindex_mul_matrix, hU]
    simp

private theorem finReindexedIsometry_perpProj {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (U : Matrix α β ℂ) (hU : Uᴴ * U = 1) :
    (finReindexedIsometry U hU).perpProj =
      Matrix.reindex (Fintype.equivFin α) (Fintype.equivFin α) (1 - U * Uᴴ) := by
  unfold Isometry.perpProj Isometry.proj finReindexedIsometry
  rw [Matrix.conjTranspose_reindex, reindex_mul_matrix]
  let e := Fintype.equivFin α
  have h : Matrix.reindex e e (1 - U * Uᴴ) =
      Matrix.reindex e e (1 : Matrix α α ℂ) - Matrix.reindex e e (U * Uᴴ) := rfl
  rw [h]
  simp [e]

private theorem reindex_smul_matrix {α β : Type*} (e : α ≃ β) (c : ℂ) (A : Matrix α α ℂ) :
    Matrix.reindex e e (c • A) = c • Matrix.reindex e e A := rfl

/-- Two-stage projection in finite configuration coordinates. -/
theorem two_site_projections_energy_bounds_fintype {α β κ : Type*}
    [Fintype α] [Fintype β] [Fintype κ] [DecidableEq α] [DecidableEq β] [DecidableEq κ]
    [Nonempty α] [Nonempty β] [Nonempty κ]
    (U : Matrix α β ℂ) (Z : Matrix β κ ℂ) (hU : Uᴴ * U = 1) (hZ : Zᴴ * Z = 1)
    (H Lo Le V : Matrix α α ℂ)
    {γ Δo Δe Mo Me bo be ε : ℝ} (hγ : 0 < γ) (hΔo : 0 < Δo) (hΔe : 0 < Δe)
    (hLo : Lo.IsHermitian) (hLe : Le.IsHermitian) (hV : V.IsHermitian)
    (hKerO : matrixPullback U Lo = 0) (hKerE : matrixPullback Z (matrixPullback U Le) = 0)
    (hGapO : matLe ((γ : ℂ) • (1 - U * Uᴴ)) Lo)
    (hGapE : matLe ((γ : ℂ) • (1 - Z * Zᴴ)) (matrixPullback U Le))
    (hNoCross : (1 - U * Uᴴ) * (Le * U) = 0)
    (hDom : matLe ((Δo : ℂ) • Lo + ((Δe : ℂ) • Le + V)) H)
    (hNormO : opNorm ((Δe : ℂ) • Le + V) ≤ Mo) (hNormE : opNorm (matrixPullback U V) ≤ Me)
    (hActionO : opNorm (V * U) ≤ bo) (hActionE : opNorm (matrixPullback U V * Z) ≤ be)
    (hMarginO : 2 * Mo < Δo * γ) (hMarginE : 2 * Me < Δe * γ)
    (hTop : opNorm (matrixPullback Z (matrixPullback U H) - matrixPullback Z (matrixPullback U V)) ≤ ε) :
    let K := matrixPullback Z (matrixPullback U V)
    Emin K - (bo ^ 2 / (Δo * γ - 2 * Mo) + be ^ 2 / (Δe * γ - 2 * Me)) ≤ Emin H ∧
      Emin H ≤ Emin K + ε := by
  let e := Fintype.equivFin α
  let f := Fintype.equivFin β
  let g := Fintype.equivFin κ
  let rA (A : Matrix α α ℂ) := Matrix.reindex e e A
  let rB (B : Matrix β β ℂ) := Matrix.reindex f f B
  let rK (K : Matrix κ κ ℂ) := Matrix.reindex g g K
  let Wo := finReindexedIsometry U hU
  let We := finReindexedIsometry Z hZ
  have hO (A : Matrix α α ℂ) : compress Wo (rA A) = rB (matrixPullback U A) :=
    matrixPullback_reindex e f U A
  have hE (B : Matrix β β ℂ) : compress We (rB B) = rK (matrixPullback Z B) :=
    matrixPullback_reindex f g Z B
  have hQo : Wo.perpProj = rA (1 - U * Uᴴ) := finReindexedIsometry_perpProj U hU
  have hQe : We.perpProj = rB (1 - Z * Zᴴ) := finReindexedIsometry_perpProj Z hZ
  have hco : compress Wo (rA Lo) = 0 := by rw [hO, hKerO]; rfl
  have hce : compress We (compress Wo (rA Le)) = 0 := by rw [hO, hE, hKerE]; rfl
  have hgo : matLe ((γ : ℂ) • Wo.perpProj) (rA Lo) := by
    rw [hQo]
    dsimp only [rA]
    rw [← reindex_smul_matrix e]
    exact matLe_reindex e hGapO
  have hge : matLe ((γ : ℂ) • We.perpProj) (compress Wo (rA Le)) := by
    rw [hQe, hO]
    dsimp only [rB]
    rw [← reindex_smul_matrix f]
    exact matLe_reindex f hGapE
  have hcross : Wo.perpProj * (rA Le * Wo.mat) = 0 := by
    rw [hQo]
    change Matrix.reindex e e (1 - U * Uᴴ) * (Matrix.reindex e e Le * Matrix.reindex e f U) = 0
    rw [reindex_mul_matrix, reindex_mul_matrix, hNoCross]
    rfl
  have hTop' : opNorm (compress We (compress Wo (rA H)) - compress We (compress Wo (rA V))) ≤ ε := by
    rw [hO, hE, hO, hE]
    change opNorm (rK (matrixPullback Z (matrixPullback U H) - matrixPullback Z (matrixPullback U V))) ≤ ε
    simpa only [rK, operatorNorm_reindex] using hTop
  have hBoundO : opNorm ((Δe : ℂ) • rA Le + rA V) ≤ Mo := by
    change opNorm (rA ((Δe : ℂ) • Le + V)) ≤ Mo
    simpa only [rA, operatorNorm_reindex] using hNormO
  have hActO : opNorm (rA V * Wo.mat) ≤ bo := by
    change opNorm (Matrix.reindex e e V * Matrix.reindex e f U) ≤ bo
    rwa [reindex_mul_matrix, operatorNorm_reindex]
  have hActE : opNorm (compress Wo (rA V) * We.mat) ≤ be := by
    rw [hO]
    change opNorm (Matrix.reindex f f (matrixPullback U V) * Matrix.reindex f g Z) ≤ be
    rwa [reindex_mul_matrix, operatorNorm_reindex]
  have hBoundE : opNorm (compress Wo (rA V)) ≤ Me := by
    rw [hO]
    simpa only [rB, operatorNorm_reindex] using hNormE
  haveI : NeZero (Fintype.card α) := ⟨(Fintype.card_pos (α := α)).ne'⟩
  haveI : NeZero (Fintype.card β) := ⟨(Fintype.card_pos (α := β)).ne'⟩
  haveI : NeZero (Fintype.card κ) := ⟨(Fintype.card_pos (α := κ)).ne'⟩
  have hDom' : matLe ((Δo : ℂ) • rA Lo + ((Δe : ℂ) • rA Le + rA V)) (rA H) := by
    change matLe (rA ((Δo : ℂ) • Lo + ((Δe : ℂ) • Le + V))) (rA H)
    exact matLe_reindex e hDom
  have h := two_site_projections_energy_bounds Wo We (rA H) (rA Lo) (rA Le) (rA V)
    γ Δo Δe Mo Me bo be ε hγ hΔo hΔe (hLo.reindex e) (hLe.reindex e) (hV.reindex e)
    hco hce hgo hge hcross hDom' hBoundO hBoundE hActO hActE hMarginO hMarginE hTop'
  rw [hO, hE] at h
  simpa only [rK, rA, emin_reindex] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- The staggered budget in heterogeneous site configuration coordinates. -/
theorem staggered_site_energy_budget_fintype {α β κ : Type*}
    [Fintype α] [Fintype β] [Fintype κ] [DecidableEq α] [DecidableEq β] [DecidableEq κ]
    [Nonempty α] [Nonempty β] [Nonempty κ]
    (U : Matrix α β ℂ) (Z : Matrix β κ ℂ) (hU : Uᴴ * U = 1) (hZ : Zᴴ * Z = 1)
    (H Lo Le V : Matrix α α ℂ)
    {s a γ η : ℝ} (hs : 0 < s) (hss : s ≤ 1) (ha : 0 ≤ a) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hmargin : 8 * a * s ≤ γ) (hcost : a ^ 2 * s ≤ η * γ / 2) (hterminal : a * s ≤ η)
    (hLo : Lo.IsHermitian) (hLe : Le.IsHermitian) (hV : V.IsHermitian)
    (hKerO : matrixPullback U Lo = 0) (hKerE : matrixPullback Z (matrixPullback U Le) = 0)
    (hGapO : matLe ((γ : ℂ) • (1 - U * Uᴴ)) Lo)
    (hGapE : matLe ((γ : ℂ) • (1 - Z * Zᴴ)) (matrixPullback U Le))
    (hNoCross : (1 - U * Uᴴ) * (Le * U) = 0) :
    let Δo : ℝ := 1 / (s ^ 253) ^ 127
    let Δe : ℝ := 1 / s ^ 127
    let Mo := a * (1 / s ^ 127 + 1 / ((s ^ 253) ^ 126 * s ^ 126))
    let Me := a * (1 / s ^ 126)
    let bo := a * (1 / ((s ^ 253) ^ 63 * s ^ 126))
    let be := a * (1 / s ^ 63)
    let K := matrixPullback Z (matrixPullback U V)
    matLe ((Δo : ℂ) • Lo + ((Δe : ℂ) • Le + V)) H →
    opNorm ((Δe : ℂ) • Le + V) ≤ Mo →
    opNorm (matrixPullback U V) ≤ Me →
    opNorm (V * U) ≤ bo →
    opNorm (matrixPullback U V * Z) ≤ be →
    opNorm (matrixPullback Z (matrixPullback U H) - K) ≤ a * s →
    Emin K - 2 * η ≤ Emin H ∧ Emin H ≤ Emin K + η := by
  intro Δo Δe Mo Me bo be K hDom hNormO hNormE hActionO hActionE hTop
  obtain ⟨⟨hMarginO, hErrorO⟩, ⟨hMarginE, hErrorE⟩⟩ :=
    staggered_projection_budgets hs hss ha hγ hη hmargin hcost
  have hΔo : 0 < Δo := one_div_pos.mpr (pow_pos (pow_pos hs 253) 127)
  have hΔe : 0 < Δe := one_div_pos.mpr (pow_pos hs 127)
  obtain ⟨hl, hu⟩ := two_site_projections_energy_bounds_fintype U Z hU hZ H Lo Le V
    hγ hΔo hΔe hLo hLe hV hKerO hKerE hGapO hGapE hNoCross
    hDom hNormO hNormE hActionO hActionE hMarginO hMarginE (hTop.trans hterminal)
  have ht := add_le_add hErrorO hErrorE
  rw [← two_mul] at ht
  exact ⟨(sub_le_sub_left ht _).trans hl, hu⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 600000 in
/-- The mediator energy budget on the finite product of cluster configurations. -/
theorem mediator_stage_energy_bounds_fintype {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (W : Matrix α β ℂ) (hW : Wᴴ * W = 1) (L S A : Matrix α α ℂ) (H₀ : Matrix β β ℂ)
    {τ a γ η : ℝ} (hτ : 0 < τ) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hMargin : 8 * a * τ ≤ γ) (hError : a ^ 2 * τ ≤ η * γ / 2) (hSmall : a * τ ≤ η)
    (hL : L.IsHermitian) (hA : A.IsHermitian) (hker : matrixPullback W L = 0)
    (hgap : matLe ((γ : ℂ) • (1 - W * Wᴴ)) L) (hdom : matLe L S)
    (hNorm : opNorm A ≤ a / τ ^ 8190) (hAction : opNorm (A * W) ≤ a / τ ^ 4095)
    (hTop : opNorm (matrixPullback W S) ≤ a * τ ^ 8192)
    (hDist : opNorm (matrixPullback W A - H₀) ≤ a * τ) :
    let Δ : ℝ := 1 / τ ^ 8191
    Emin H₀ - 2 * η ≤ Emin ((Δ : ℂ) • S + A) ∧ Emin ((Δ : ℂ) • S + A) ≤ Emin H₀ + 2 * η := by
  have : NeZero (Fintype.card α) := ⟨(Fintype.card_pos (α := α)).ne'⟩
  have : NeZero (Fintype.card β) := ⟨(Fintype.card_pos (α := β)).ne'⟩
  let e := Fintype.equivFin α
  let f := Fintype.equivFin β
  let rA (X : Matrix α α ℂ) := Matrix.reindex e e X
  let rB (X : Matrix β β ℂ) := Matrix.reindex f f X
  let W' := finReindexedIsometry W hW
  have hc (X : Matrix α α ℂ) : compress W' (rA X) = rB (matrixPullback W X) :=
    matrixPullback_reindex e f W X
  have hker' : compress W' (rA L) = 0 := by rw [hc, hker]; rfl
  have hgap' : matLe ((γ : ℂ) • W'.perpProj) (rA L) := by
    rw [finReindexedIsometry_perpProj W hW]
    dsimp only [rA]
    rw [← reindex_smul_matrix e]
    exact matLe_reindex e hgap
  have hn : opNorm (rA A) ≤ a / τ ^ 8190 := by simpa only [rA, operatorNorm_reindex] using hNorm
  have ha : opNorm (rA A * W'.mat) ≤ a / τ ^ 4095 := by
    change opNorm (Matrix.reindex e e A * Matrix.reindex e f W) ≤ _
    calc
      _ = opNorm (Matrix.reindex e f (A * W)) := congrArg opNorm (reindex_mul_matrix e e f A W)
      _ = opNorm (A * W) := operatorNorm_reindex e f (A * W)
      _ ≤ _ := hAction
  have ht : opNorm (compress W' (rA S)) ≤ a * τ ^ 8192 := by
    rw [hc]
    simpa only [rB, operatorNorm_reindex] using hTop
  have hd : opNorm (compress W' (rA A) - rB H₀) ≤ a * τ := by
    rw [hc]
    change opNorm (rB (matrixPullback W A - H₀)) ≤ _
    simpa only [rB, operatorNorm_reindex] using hDist
  have h := mediator_stage_energy_bounds W' (rA L) (rA S) (rA A) (rB H₀)
    hτ hγ hη hMargin hError hSmall (hL.reindex e) (hA.reindex e) hker' hgap'
    (matLe_reindex e hdom) hn ha ht hd
  change Emin (rB H₀) - 2 * η ≤ Emin (rA (((1 / τ ^ 8191 : ℝ) : ℂ) • S + A)) ∧
    Emin (rA (((1 / τ ^ 8191 : ℝ) : ℂ) • S + A)) ≤ Emin (rB H₀) + 2 * η at h
  simpa only [rA, rB, emin_reindex] using h

/-- Integer strength for the last, physical parent projection. -/
noncomputable def parentPenaltyScale (γ M η : ℝ) : ℕ := ⌈(2 * M + M ^ 2 / η + 1) / γ⌉₊

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
/-- Project to a parent code using the rounded-up penalty strength of AI-12. -/
theorem parent_projection_energy_bounds_fintype {α β : Type*}
    [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Nonempty α] [Nonempty β]
    (W : Matrix α β ℂ) (hW : Wᴴ * W = 1) (H U : Matrix α α ℂ)
    {γ M η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hH : H.IsHermitian) (hU : U.IsHermitian)
    (hker : matrixPullback W H = 0) (hgap : matLe ((γ : ℂ) • (1 - W * Wᴴ)) H)
    (hNorm : opNorm U ≤ M) :
    let Δ : ℝ := parentPenaltyScale γ M η
    Emin (matrixPullback W U) - η ≤ Emin ((Δ : ℂ) • H + U) ∧
      Emin ((Δ : ℂ) • H + U) ≤ Emin (matrixPullback W U) := by
  let Δ : ℝ := parentPenaltyScale γ M η
  have hScale : 2 * M + M ^ 2 / η + 1 ≤ Δ * γ :=
    (div_le_iff₀ hγ).mp (Nat.le_ceil ((2 * M + M ^ 2 / η + 1) / γ))
  have hM : 0 ≤ M := (operatorNorm_nonneg U).trans hNorm
  have hQ : 0 ≤ M ^ 2 / η := div_nonneg (sq_nonneg _) hη.le
  have hMargin : 2 * M < Δ * γ := by linarith only [hScale, hQ]
  have hΔ : 0 < Δ := by
    by_contra! h
    linarith only [mul_nonpos_of_nonpos_of_nonneg h hγ.le, hMargin, hM]
  have hError : M ^ 2 / (Δ * γ - 2 * M) ≤ η := by
    apply (div_le_iff₀ (sub_pos.mpr hMargin)).mpr
    calc
      _ = η * (M ^ 2 / η) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hScale]) hη.le
  have : NeZero (Fintype.card α) := ⟨(Fintype.card_pos (α := α)).ne'⟩
  have : NeZero (Fintype.card β) := ⟨(Fintype.card_pos (α := β)).ne'⟩
  let e := Fintype.equivFin α
  let f := Fintype.equivFin β
  let rA (X : Matrix α α ℂ) := Matrix.reindex e e X
  let rB (X : Matrix β β ℂ) := Matrix.reindex f f X
  let W' := finReindexedIsometry W hW
  have hc (X : Matrix α α ℂ) : compress W' (rA X) = rB (matrixPullback W X) :=
    matrixPullback_reindex e f W X
  have hker' : compress W' (rA H) = 0 := by rw [hc, hker]; rfl
  have hgap' : matLe ((γ : ℂ) • W'.perpProj) (rA H) := by
    rw [finReindexedIsometry_perpProj W hW]
    dsimp only [rA]
    rw [← reindex_smul_matrix e]
    exact matLe_reindex e hgap
  have hn : opNorm (rA U) ≤ M := by simpa only [rA, operatorNorm_reindex] using hNorm
  have hw : opNorm W'.mat ≤ 1 := operatorNorm_isometry_le_one _ W'.is_iso
  have ha : opNorm (rA U * W'.mat) ≤ M :=
    (operatorNorm_mul_le _ _).trans
      ((mul_le_of_le_one_right (operatorNorm_nonneg _) hw).trans hn)
  have ht : opNorm (compress W' (rA H)) ≤ 0 := by
    rw [hker', operatorNorm_eq_l2, norm_zero]
  obtain ⟨hl, hu⟩ := one_projection_energy_bounds W' (rA H) (rA H) (rA U)
    hΔ hγ (hH.reindex e) (hU.reindex e) hker' hgap' (fun _ => le_rfl) hn ha hMargin ht
  have hl' := (sub_le_sub_left hError _).trans hl
  change Emin (compress W' (rA U)) - η ≤ Emin (rA ((Δ : ℂ) • H + U)) at hl'
  change Emin (rA ((Δ : ℂ) • H + U)) ≤ Emin (compress W' (rA U)) + Δ * 0 at hu
  simpa only [hc, rA, rB, emin_reindex, mul_zero, add_zero] using And.intro hl' hu

end
end QMA1D
