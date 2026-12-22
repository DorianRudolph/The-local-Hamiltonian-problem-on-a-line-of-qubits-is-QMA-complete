import QMA1D.RationalPathMediatorPhysical
import QMA1D.PhysicalPathEnergy
import QMA1D.PathPhysicalNorm

/-! The final parent projection and its uniform rational coefficients. -/

namespace QMA1D

open Matrix

def rationalPathPerturbationBudget (n : ℕ) (t s τ G Cparent Cread B : ℚ) : ℚ :=
  let N := ((n-1 : ℕ) : ℚ)
  N*(B/τ^8191)+(n : ℚ)*(Cparent/t^127)+N*(Cread*(G/(t^126*s^126))/τ^mStar)

def rationalParentPenalty (γ M η : ℚ) : ℕ :=
  ⌈(2*M+M^2/η+1)/γ⌉₊

def rationalPathXYZ {n : ℕ} (hn : 1≤n) (Δ : ℕ) (t s τ β : ℚ) (u : Fin (n-1) → Fin medD → ℚ) :
    RationalXYZChain (nPath n) :=
  ((rationalPathParentXYZ hn).scale (Δ : ℚ)).add
    (((rationalPathMediatorSquares hn β τ).scale (1/τ^8191)).add
      ((rationalPathSitePenalty hn t s).add (rationalPathMediatorReadout hn τ u)))

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 8192

attribute [local irreducible] pathParentGap pathParentNormConstant pathParentEncoding

private theorem pathParentGap_mono {n : ℕ} {γ : ℝ} (hγ : γ≤pathParentGap) :
    matLe ((γ : ℂ) • (1-pathParentEncoding n*(pathParentEncoding n)ᴴ)) (pathParentHamiltonian n) := by
  let W := pathParentEncoding n
  let P := W*Wᴴ
  have hP : P.IsHermitian := by simp [P,Matrix.IsHermitian]
  have hPP : P*P=P := by
    change (W*Wᴴ)*(W*Wᴴ)=W*Wᴴ
    have hw : Wᴴ*W=1 := pathParentEncoding_isometry n
    rw [Matrix.mul_assoc W Wᴴ (W*Wᴴ),← Matrix.mul_assoc Wᴴ W Wᴴ,hw,Matrix.one_mul]
  have hQ : matLe 0 (1-P) :=
    matLe_of_posSemidef_sub (by simpa only [sub_zero] using projector_complement_posSemidef P hP hPP)
  intro x
  have hn := hQ x
  have hz : rayleigh (0 : Matrix (PathPhysicalConfig n) (PathPhysicalConfig n) ℂ) x=0 := by
    simp [rayleigh,innerVec]
  rw [hz] at hn
  change rayleigh ((γ : ℂ) • (1-P)) x≤_
  have h := (pathParentHamiltonian_gap n).1 x
  change rayleigh ((pathParentGap : ℂ) • (1-P)) x≤_ at h
  rw [rayleigh_real_smul] at h ⊢
  exact (mul_le_mul_of_nonneg_right hγ hn).trans h

private theorem rationalParentPenalty_exact (γ M η : ℚ) :
    rationalParentPenalty γ M η=parentPenaltyScale (γ : ℝ) (M : ℝ) (η : ℝ) := by
  have h : (((2*M+M^2/η+1)/γ : ℚ) : ℝ)=(2*(M : ℝ)+(M : ℝ)^2/(η : ℝ)+1)/(γ : ℝ) := by push_cast; rfl
  unfold rationalParentPenalty parentPenaltyScale
  rw [← h]
  apply eq_of_forall_ge_iff
  intro k
  simp only [Nat.ceil_le]
  exact_mod_cast Iff.rfl

private theorem rationalMediatorSquares_local_compression (β : ℚ) (hβ : (β : ℝ)=betaSep) (τ : ℝ) :
    let l := rationalFieldPairReal (mediatorOuterFieldsRat 1)
    let r := rationalFieldPairReal (mediatorOuterFieldsRat β)
    let c := rationalFieldPairReal mediatorSquareFieldsRat
    Matrix.reindex mediatorSectorIndex mediatorSectorIndex
      (mediatorClusterEncodingᴴ*mediatorClusterOperator τ (τ^2 • l) (τ^2 • r) c*mediatorClusterEncoding)=mediatorSquare τ := by
  intro l r c
  have hl := mediatorOuterFieldsRat_compression 1
  simp only [Rat.cast_one,one_mul] at hl
  have hr := mediatorOuterFieldsRat_compression β
  rw [hβ] at hr
  have hc := mediatorSquareFieldsRat_compression
  rw [mediatorCluster_sector_compression_of_fields l r c hl hr hc]
  let F (j : Fin medD) := centralPhysical medD (centralLadder medD) (mediatorDrive τ j) (centralTerminalCorrection medD)
  unfold mediatorSquare sectorDirectSum sectorMatrix
  ext i j : 1
  let p : Fin 64 × Fin 64 ≃ Fin medD := finProdFinEquiv
  let e : Fin medD × Fin (medD+1) ≃ Fin (medD*(medD+1)) := finProdFinEquiv
  let x := e.symm i
  let y := e.symm j
  change (if p.symm x.1=p.symm y.1 then F (p (p.symm x.1)) x.2 y.2 else 0)=
    (if x.1=y.1 then F x.1 x.2 y.2 else 0)
  simp only [p.symm.injective.eq_iff,Equiv.apply_symm_apply]

private theorem rationalParentPerturbation_hermitian {ι : Type*} (a : ℝ)
    {S P : Matrix ι ι ℂ} (hS : S.IsHermitian) (hP : P.IsHermitian) :
    ((a : ℂ) • S+P).IsHermitian :=
  (hS.smul (k := (a : ℂ)) (Complex.conj_ofReal a)).add hP

attribute [local irreducible] pathPhysicalMediatorLifts pathPhysicalSitePenalty
  pathParentHamiltonian mediatorClusterOperator rationalMediatorTable

theorem rationalPathXYZ_energy :
    ∃ B Csite γ CpNorm : ℚ, 0<B ∧ 0<Csite ∧ 0<γ ∧ 0<CpNorm ∧
      ∀ {n : ℕ} (hn : 2≤n) {t s τ β η G Cp Cr : ℚ},
        0<t → t≤s → s≤1 → 0<τ → τ≤1 → (β : ℝ)=betaSep →
        0<η → 0<G → Csite≤Cp → 0<Cr →
        ∀ u : Fin (n-1) → Fin medD → ℚ,
        (∀ e, opNorm (rationalMediatorTable (τ : ℝ) (fun r => (u e r : ℝ)))≤
          (Cr : ℝ)*((G : ℝ)/((t : ℝ)^126*(s : ℝ)^126))/(τ : ℝ)^mStar) →
        let M := rationalPathPerturbationBudget n t s τ G Cp Cr B
        let Δ := rationalParentPenalty γ M η
        let Q := rationalPathXYZ (show 1≤n by omega) Δ t s τ β u
        let A := pathMediatorHamiltonian hn (t : ℝ) (s : ℝ) (τ : ℝ) (fun e r => (u e r : ℝ))
        Emin A-(η : ℝ)≤Emin Q.interpret.toMatrix ∧ Emin Q.interpret.toMatrix≤Emin A ∧
        opNorm Q.interpret.toMatrix≤(Δ : ℝ)*((n : ℝ)*(CpNorm : ℝ))+(M : ℝ) := by
  obtain ⟨Cs,hCs,hSite⟩ := exists_pathPhysicalSitePenalty_norm_bound
  obtain ⟨Csite,hCsite⟩ := exists_rat_gt Cs
  have hCsite₀ := hCs.trans hCsite
  obtain ⟨γ,hγ,hγGap⟩ := exists_rat_btwn pathParentGap_pos
  obtain ⟨β₀,hβ₀⟩ := betaSep_dyadic
  let β₀q : ℚ := 1/(2 : ℚ)^(β₀+1)
  have he : (β₀q : ℝ)=betaSep := by simp only [β₀q,hβ₀,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
  let l := rationalFieldPairReal (mediatorOuterFieldsRat 1)
  let r := rationalFieldPairReal (mediatorOuterFieldsRat β₀q)
  let c := rationalFieldPairReal mediatorSquareFieldsRat
  obtain ⟨B₀,hB₀,hSq⟩ := mediatorClusterOperator_scaled_norm_bound l r c
  obtain ⟨B,hB⟩ := exists_rat_gt B₀
  obtain ⟨CpNorm,hCpNorm⟩ := exists_rat_gt (1+|4*pathParentNormConstant|)
  have hpNorm : 0<(CpNorm : ℝ) := (by positivity : 0<1+|4*pathParentNormConstant|).trans hCpNorm
  refine ⟨B,Csite,γ,CpNorm,Rat.cast_pos.mp (hB₀.trans hB),Rat.cast_pos.mp hCsite₀,
    Rat.cast_pos.mp hγ,Rat.cast_pos.mp hpNorm,?_⟩
  intro n hn t s τ β η G Cp Cr ht hts hs₁ hτ hτ₁ hβ hη hG hCp hCr u hRead M Δ Q A
  have hβq : β=β₀q := Rat.cast_injective (hβ.trans he.symm)
  subst β
  have htR : 0<(t : ℝ) := Rat.cast_pos.mpr ht
  have htsR := (Rat.cast_le (K := ℝ)).mpr hts
  have hsR₁ := (Rat.cast_le (K := ℝ)).mpr hs₁
  have hτR : 0<(τ : ℝ) := Rat.cast_pos.mpr hτ
  have hτR₁ := (Rat.cast_le (K := ℝ)).mpr hτ₁
  let a : ℝ := 1/(τ : ℝ)^8191
  let square := mediatorClusterOperator (τ : ℝ) ((τ : ℝ)^2 • l) ((τ : ℝ)^2 • r) c
  let S := pathPhysicalMediatorLifts (n := n) (fun _ => square)
  let P := pathPhysicalSitePenalty n (t : ℝ) (s : ℝ)
  let O := pathPhysicalMediatorLifts (fun e => rationalMediatorTable (τ : ℝ) (fun r => (u e r : ℝ)))
  let U := (a : ℂ) • S+(P+O)
  let W := pathParentEncoding n
  let H := ((Δ : ℝ) : ℂ) • pathParentHamiltonian n+U
  have hSH : S.IsHermitian :=
    pathPhysicalMediatorLifts_isHermitian _ (fun _ => mediatorClusterOperator_isHermitian _ _ _ _)
  have hPH : P.IsHermitian := pathPhysicalSitePenalty_isHermitian _ _ _
  have hOH : O.IsHermitian := pathPhysicalMediatorLifts_isHermitian _ (fun _ => rationalMediatorTable_isHermitian _ _)
  have hUH : U.IsHermitian := rationalParentPerturbation_hermitian a hSH (hPH.add hOH)
  have hPN : opNorm P≤(n : ℝ)*((Cp : ℝ)/(t : ℝ)^127) := by
    unfold P pathPhysicalSitePenalty
    refine (operatorNorm_sum_le _ _).trans ((hSite n htR htsR hsR₁).trans ?_)
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (hCsite.le.trans ((Rat.cast_le (K := ℝ)).mpr hCp)) (pow_nonneg htR.le _)) (Nat.cast_nonneg _)
  have hSN : opNorm S≤((n-1 : ℕ) : ℝ)*(B : ℝ) :=
    pathPhysicalMediatorLifts_norm_le _ (fun _ => (hSq (τ : ℝ) hτR.le hτR₁).trans hB.le)
  have hON := pathPhysicalMediatorLifts_norm_le _ hRead
  have ha : 0≤a := by dsimp only [a]; positivity
  have hSD : opNorm ((a : ℂ) • S)≤a*(((n-1 : ℕ) : ℝ)*(B : ℝ)) := by
    refine (operatorNorm_smul_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left hSN ha
  have hUN : opNorm U≤(M : ℝ) := by
    change opNorm ((a : ℂ) • S+(P+O))≤(M : ℝ)
    refine (operatorNorm_add_le ((a : ℂ) • S) (P+O)).trans
      ((add_le_add hSD ((operatorNorm_add_le P O).trans (add_le_add hPN hON))).trans_eq ?_)
    simp only [M,rationalPathPerturbationBudget,Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,a]
    ring
  have hSC : Matrix.reindex (pathParentToClusters n) (pathParentToClusters n) (matrixPullback W S)=
      pathMediatorSquareSum n (τ : ℝ) := by
    dsimp only [S,W]
    rw [pathPhysicalMediatorLifts_compression,pathMediatorSquareSum]
    simp only [matrixPullback_eq_mul,square,rationalMediatorSquares_local_compression β₀q he,l,r,c]
  have hOC : Matrix.reindex (pathParentToClusters n) (pathParentToClusters n) (matrixPullback W O)=
      pathMediatorReadoutSum (τ : ℝ) (fun e r => (u e r : ℝ)) := by
    dsimp only [O,W]
    rw [pathPhysicalMediatorLifts_compression,pathMediatorReadoutSum]
    simp only [matrixPullback_eq_mul,rationalMediatorTable_parent_compression]
  have hUC : Matrix.reindex (pathParentToClusters n) (pathParentToClusters n) (matrixPullback W U)=A := by
    let e := pathParentToClusters n
    change Matrix.reindexLinearEquiv ℂ ℂ e e (matrixPullback W U)=A
    simp only [U,map_add,map_smul,Matrix.coe_reindexLinearEquiv,e,hSC,hOC,W,P,
      pathPhysicalSitePenalty_compression_toClusters hn,A,pathMediatorHamiltonian,a]
  have hE := parent_projection_energy_bounds_fintype W (pathParentEncoding_isometry n)
    (pathParentHamiltonian n) U hγ (Rat.cast_pos.mpr hη) (pathParentHamiltonian_isHermitian n)
    hUH (pathParentHamiltonian_gap n).2 (pathParentGap_mono hγGap.le) hUN
  rw [← rationalParentPenalty_exact] at hE
  have hMatrix : Q.interpret.toMatrix=pathRotatedPhysicalMatrix (by omega : 1≤n) H := by
    simp only [Q,rationalPathXYZ,RationalXYZChain.interpret_add,RationalXYZChain.interpret_scale,
      rationalPathParentXYZ_exact,xyzChainAdd_toMatrix,xyzChainScale_toMatrix,
      pathRotatedParentXYZ_toMatrix,rationalPathMediatorSquares_matrix _ β₀q τ he,rationalPathSitePenalty_exact,
      pathRotatedSitePenaltyXYZ_toMatrix,rationalPathMediatorReadout_matrix,H,U,S,P,O,a,square,l,r,c,
      Rat.cast_natCast,Rat.cast_pow,Rat.cast_div,Rat.cast_one,map_smul,map_add]
  rw [hMatrix,pathRotatedPhysicalMatrix_energy]
  have hemin : Emin (matrixPullback W U)=Emin A := by rw [← hUC,emin_reindex]
  refine ⟨hemin ▸ hE.1,hemin ▸ hE.2,?_⟩
  refine (pathRotatedPhysicalMatrix_norm_le _ _).trans ((operatorNorm_add_le _ _).trans (add_le_add ?_ hUN))
  refine (operatorNorm_smul_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_of_nonneg (Nat.cast_nonneg Δ)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg Δ)
  calc
    _ ≤ (n : ℝ)*(4*pathParentNormConstant) := (pathParentHamiltonian_norm_le n).trans_eq (by ring)
    _ ≤ (n : ℝ)*(CpNorm : ℝ) := mul_le_mul_of_nonneg_left
      (by linarith only [hCpNorm,le_abs_self (4*pathParentNormConstant)]) (Nat.cast_nonneg _)

end

end QMA1D
