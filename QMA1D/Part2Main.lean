import QMA1D.StatementEquiv
import QMA1D.Part2FixedLenCircuit
import QMA1D.Part2PolyTimeCore

/-!
# Part II Completeness: Fixed Period-13 Ferromagnetic Exchange with Constant-Strength Local Fields

Proves `fixedExchangeChain_QMAComplete : QMA1D.Statement.FixedExchangeChainIsQMAComplete`:
1. Proves `ComputableInPolyTime` for the full list-level Part II longitudinal compiler
   (`compilePartIIFields`), matching `partIICompileXYZLongitudinal` entry-for-entry.
2. Transfers `rawPartIXYZOutput_polytime` from `TM2ComputableInPolyTime` to
   `Turing.MultiTapeTM.ComputableInPolyTime` and composes it with
   `cslibVerifierCircuitInputFixedLen` and `compilePartIIFields`.
3. Establishes that for every `P ∈ PromiseQMA (2/3) (1/3) enc`, the resulting polynomial-time
   reduction maps `P` to `fixedExchangeChain` with:
   - fixed period-13 ferromagnetic `-1` two-qubit exchange pattern,
   - constant-strength local fields (`‖h_j‖₂ < 2`),
   - fixed chain length and fixed background fields (all `X`, `Y`, and off-port `Z` fields
     outside `j ≡ 0 (mod 13)` depend only on the input length `|(enc x)|`).
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192

namespace QMA1D.Part2

open scoped BigOperators
open Matrix Cslib.Quantum Cslib.Complexity Turing.MultiTapeTM
open QMA1D QMA1D.Statement QMA1D.PromiseStatement QMA1D.Main

/-! ## Section 1: Polynomial-Time Certificates for Rotation, Field Solve, and Second-Order Helpers -/

private lemma referenceCoreZRotationContractRat_polytime (b : Bool) (C : ℕ) :
    ComputableInPolyTime (referenceCoreZRotationContractRat b C)
      encUnary (encFinMat 2 2 encGaussianRat) := by
  have hW := responseRationalCoreBasis_polytime
  have hcomp : ComputableInPolyTime
      (fun p : ℕ => referenceCanonicalZRat p) encUnary (encFinMat 2 2 encGaussianRat) := by
    apply encFinMat_of_polytime; intro i j
    -- `Wᴴ * referenceRationalCoreControl .Z * W`
    have hmul1 (k : Fin 8) : ComputableInPolyTime
        (fun p : ℕ => ∑ l : Fin 8, star (responseRationalCoreBasis p l i) *
          referenceRationalCoreControl .Z l k) encUnary encGaussianRat :=
      finSum_gaussianRat_polytime fun l => gaussianRat_mul'
        (gaussianRat_star_polytime.comp ((encFinMat_apply_polytime encGaussianRat l i 0).comp hW))
        (ComputableInPolyTime.const (referenceRationalCoreControl .Z l k))
    refine (finSum_gaussianRat_polytime fun k => gaussianRat_mul' (hmul1 k)
      ((encFinMat_apply_polytime encGaussianRat k j 0).comp hW)).of_enc_eq fun p =>
        congrArg encGaussianRat (by
          simp [referenceCanonicalZRat, referenceRationalControlCompression, Matrix.mul_apply,
            Matrix.conjTranspose_apply])
  have hX : ComputableInPolyTime referenceCoreZX encUnary encRat :=
    (gaussianRat_re_polytime.comp ((encFinMat_apply_polytime encGaussianRat 0 1 0).comp hcomp)).of_enc_eq
      fun _ => congrArg encRat rfl
  have hY : ComputableInPolyTime referenceCoreZY encUnary encRat :=
    (ComputableInPolyTime.rat_neg.comp
      (gaussianRat_im_polytime.comp ((encFinMat_apply_polytime encGaussianRat 0 1 0).comp hcomp))).of_enc_eq
      fun _ => congrArg encRat rfl
  have hZ : ComputableInPolyTime referenceCoreZZ encUnary encRat :=
    (ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_sub'
        (gaussianRat_re_polytime.comp ((encFinMat_apply_polytime encGaussianRat 0 0 0).comp hcomp))
        (gaussianRat_re_polytime.comp ((encFinMat_apply_polytime encGaussianRat 1 1 0).comp hcomp)))
      (ComputableInPolyTime.const (2 : ℚ))).of_enc_eq
      fun _ => congrArg encRat rfl
  have hid := ComputableInPolyTime.id' (encIn := encUnary)
  have hrad : ComputableInPolyTime referenceCoreZSplittingRat encUnary encRat := by
    have hsq := ComputableInPolyTime.rat_add'
      (ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_mul' hX hX)
        (ComputableInPolyTime.rat_mul' hY hY))
      (ComputableInPolyTime.rat_mul' hZ hZ)
    have hmax := rat_max_polytime.comp ((ComputableInPolyTime.const (0 : ℚ)).prod hsq)
    exact (rationalSqrtDyadic_polytime.comp (hmax.prod hid)).of_enc_eq fun p => congrArg encRat (by
      simp [referenceCoreZSplittingRat, twoLevelRadiusRat, pow_two])
  have hq1 : ComputableInPolyTime
      (fun p : ℕ => (twoLevelSeedRat b p (referenceCoreZX p) (referenceCoreZY p) (referenceCoreZZ p)).1)
      encUnary encGaussianRat := by
    cases b
    · exact (gaussianRat_mk_polytime hX (ComputableInPolyTime.rat_neg.comp hY)).of_enc_eq
        fun _ => congrArg encGaussianRat rfl
    · exact (gaussianRat_mk_polytime (ComputableInPolyTime.rat_add' hrad hZ)
        (ComputableInPolyTime.const (0 : ℚ))).of_enc_eq
        fun _ => congrArg encGaussianRat rfl
  have hq2 : ComputableInPolyTime
      (fun p : ℕ => (twoLevelSeedRat b p (referenceCoreZX p) (referenceCoreZY p) (referenceCoreZZ p)).2)
      encUnary encGaussianRat := by
    cases b
    · exact (gaussianRat_mk_polytime (ComputableInPolyTime.rat_sub' hrad hZ)
        (ComputableInPolyTime.const (0 : ℚ))).of_enc_eq
        fun _ => congrArg encGaussianRat rfl
    · exact (gaussianRat_mk_polytime hX hY).of_enc_eq
        fun _ => congrArg encGaussianRat rfl
  have hnormSq (q : ℕ → GaussianRat) (hq : ComputableInPolyTime q encUnary encGaussianRat) :
      ComputableInPolyTime (fun p => gaussianNormSqRat (q p)) encUnary encRat := by
    have hr := gaussianRat_re_polytime.comp hq
    have hi := gaussianRat_im_polytime.comp hq
    exact (ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_mul' hr hr)
      (ComputableInPolyTime.rat_mul' hi hi)).of_enc_eq fun p => congrArg encRat (by
        simp [gaussianNormSqRat, pow_two])
  have hd : ComputableInPolyTime
      (fun p : ℕ =>
        let q := twoLevelSeedRat b p (referenceCoreZX p) (referenceCoreZY p) (referenceCoreZZ p)
        rationalSqrtDyadic (max 0 (gaussianNormSqRat q.1 + gaussianNormSqRat q.2)) p)
      encUnary encRat :=
    (rationalSqrtDyadic_polytime.comp
      ((rat_max_polytime.comp ((ComputableInPolyTime.const (0 : ℚ)).prod
        (ComputableInPolyTime.rat_add' (hnormSq _ hq1) (hnormSq _ hq2)))).prod hid)).of_enc_eq
      fun _ => congrArg encRat rfl
  have hdinv := ComputableInPolyTime.rat_inv.comp hd
  have hu := gaussianRatScale' hdinv hq1
  have hv := gaussianRatScale' hdinv hq2
  have hrot : ComputableInPolyTime (referenceCoreZRotationRat b) encUnary (encFinMat 2 2 encGaussianRat) := by
    apply encFinMat_of_polytime; intro i j
    fin_cases i <;> fin_cases j
    · exact hu.of_enc_eq fun _ => congrArg encGaussianRat rfl
    · exact (gaussianRat_neg_polytime.comp (gaussianRat_star_polytime.comp hv)).of_enc_eq
        fun _ => congrArg encGaussianRat rfl
    · exact hv.of_enc_eq fun _ => congrArg encGaussianRat rfl
    · exact (gaussianRat_star_polytime.comp hu).of_enc_eq fun _ => congrArg encGaussianRat rfl
  have hsc : ComputableInPolyTime (fun p : ℕ => (1 : ℚ) / (1 + (C : ℚ) / (2 : ℚ) ^ p)) encUnary encRat :=
    ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (1 : ℚ))
      (ComputableInPolyTime.rat_add' (ComputableInPolyTime.const (1 : ℚ))
        (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (C : ℚ))
          (ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const (2 : ℚ)) hid)))
  apply encFinMat_of_polytime; intro i j
  exact (gaussianRatScale' hsc ((encFinMat_apply_polytime encGaussianRat i j 0).comp hrot)).of_enc_eq fun p =>
    congrArg encGaussianRat (by
      apply gaussianRatComplex.injective
      simp only [referenceCoreZRotationContractRat, Matrix.smul_apply, smul_eq_mul, map_mul, map_one,
        gaussianRatComplex_scale, Function.comp_apply]
      push_cast; ring)

private lemma referenceCoreZScalarRat_polytime :
    ComputableInPolyTime referenceCoreZScalarRat encUnary encRat := by
  have hW := responseRationalCoreBasis_polytime
  have hdiag (i : Fin 2) : ComputableInPolyTime
      (fun p : ℕ => (referenceCanonicalZRat p i i).re) encUnary encRat := by
    have hmul1 (k : Fin 8) : ComputableInPolyTime
        (fun p : ℕ => ∑ l : Fin 8, star (responseRationalCoreBasis p l i) *
          referenceRationalCoreControl .Z l k) encUnary encGaussianRat :=
      finSum_gaussianRat_polytime fun l => gaussianRat_mul'
        (gaussianRat_star_polytime.comp ((encFinMat_apply_polytime encGaussianRat l i 0).comp hW))
        (ComputableInPolyTime.const (referenceRationalCoreControl .Z l k))
    have hent : ComputableInPolyTime (fun p : ℕ => referenceCanonicalZRat p i i)
        encUnary encGaussianRat :=
      (finSum_gaussianRat_polytime fun k => gaussianRat_mul' (hmul1 k)
        ((encFinMat_apply_polytime encGaussianRat k i 0).comp hW)).of_enc_eq fun p =>
          congrArg encGaussianRat (by
            simp [referenceCanonicalZRat, referenceRationalControlCompression, Matrix.mul_apply,
              Matrix.conjTranspose_apply])
    exact gaussianRat_re_polytime.comp hent
  exact ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_add' (hdiag 0) (hdiag 1))
    (ComputableInPolyTime.const (2 : ℚ))

private lemma referenceCoreZSplittingRat_polytime :
    ComputableInPolyTime referenceCoreZSplittingRat encUnary encRat := by
  have hW := responseRationalCoreBasis_polytime
  have hent (i j : Fin 2) : ComputableInPolyTime
      (fun p : ℕ => referenceCanonicalZRat p i j) encUnary encGaussianRat := by
    have hmul1 (k : Fin 8) : ComputableInPolyTime
        (fun p : ℕ => ∑ l : Fin 8, star (responseRationalCoreBasis p l i) *
          referenceRationalCoreControl .Z l k) encUnary encGaussianRat :=
      finSum_gaussianRat_polytime fun l => gaussianRat_mul'
        (gaussianRat_star_polytime.comp ((encFinMat_apply_polytime encGaussianRat l i 0).comp hW))
        (ComputableInPolyTime.const (referenceRationalCoreControl .Z l k))
    exact (finSum_gaussianRat_polytime fun k => gaussianRat_mul' (hmul1 k)
      ((encFinMat_apply_polytime encGaussianRat k j 0).comp hW)).of_enc_eq fun p =>
        congrArg encGaussianRat (by
          simp [referenceCanonicalZRat, referenceRationalControlCompression, Matrix.mul_apply,
            Matrix.conjTranspose_apply])
  have hX : ComputableInPolyTime referenceCoreZX encUnary encRat :=
    gaussianRat_re_polytime.comp (hent 0 1)
  have hY : ComputableInPolyTime referenceCoreZY encUnary encRat :=
    ComputableInPolyTime.rat_neg.comp (gaussianRat_im_polytime.comp (hent 0 1))
  have hZ : ComputableInPolyTime referenceCoreZZ encUnary encRat :=
    ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_sub' (gaussianRat_re_polytime.comp (hent 0 0))
        (gaussianRat_re_polytime.comp (hent 1 1)))
      (ComputableInPolyTime.const (2 : ℚ))
  have hsq := ComputableInPolyTime.rat_add'
    (ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_mul' hX hX)
      (ComputableInPolyTime.rat_mul' hY hY))
    (ComputableInPolyTime.rat_mul' hZ hZ)
  have hmax := rat_max_polytime.comp ((ComputableInPolyTime.const (0 : ℚ)).prod hsq)
  exact (rationalSqrtDyadic_polytime.comp (hmax.prod (ComputableInPolyTime.id' (encIn := encUnary)))).of_enc_eq
    fun p => congrArg encRat (by simp [referenceCoreZSplittingRat, twoLevelRadiusRat, pow_two])

private lemma referenceRationalControlCompression_polytime (a : PauliAxis) :
    ComputableInPolyTime (fun W : Matrix (Fin 8) (Fin 2) GaussianRat =>
      referenceRationalControlCompression W a)
      (encFinMat 8 2 encGaussianRat) (encFinMat 2 2 encGaussianRat) := by
  apply encFinMat_of_polytime; intro i j
  have hmul1 (k : Fin 8) : ComputableInPolyTime
      (fun W : Matrix (Fin 8) (Fin 2) GaussianRat =>
        ∑ l : Fin 8, star (W l i) * referenceRationalCoreControl a l k)
      (encFinMat 8 2 encGaussianRat) encGaussianRat :=
    finSum_gaussianRat_polytime fun l => gaussianRat_mul'
      (gaussianRat_star_polytime.comp (encFinMat_apply_polytime encGaussianRat l i 0))
      (ComputableInPolyTime.const (referenceRationalCoreControl a l k))
  exact (finSum_gaussianRat_polytime fun k => gaussianRat_mul' (hmul1 k)
    (encFinMat_apply_polytime encGaussianRat k j 0)).of_enc_eq fun W =>
      congrArg encGaussianRat (by
        simp [referenceRationalControlCompression, Matrix.mul_apply, Matrix.conjTranspose_apply])

private lemma referenceRationalFieldSolve_polytime :
    ComputableInPolyTime
      (fun q : Matrix (Fin 8) (Fin 2) GaussianRat × (PauliAxis → ℚ) =>
        referenceRationalFieldSolve q.1 q.2)
      (encPair (encFinMat 8 2 encGaussianRat) (encAxisFun encRat)) (encAxisFun encRat) := by
  let E := encPair (encFinMat 8 2 encGaussianRat) (encAxisFun encRat)
  have hW := ComputableInPolyTime.fst (encFinMat 8 2 encGaussianRat) (encAxisFun encRat)
  have hk := ComputableInPolyTime.snd (encFinMat 8 2 encGaussianRat) (encAxisFun encRat)
  have hkA (a : PauliAxis) : ComputableInPolyTime (fun q : Matrix (Fin 8) (Fin 2) GaussianRat × (PauliAxis → ℚ) => q.2 a) E encRat := by
    cases a
    · exact (ComputableInPolyTime.fst encRat (encPair encRat encRat)).comp (hk.of_enc_eq fun _ => rfl)
    · exact (ComputableInPolyTime.fst encRat encRat).comp
        ((ComputableInPolyTime.snd encRat (encPair encRat encRat)).comp (hk.of_enc_eq fun _ => rfl))
    · exact (ComputableInPolyTime.snd encRat encRat).comp
        ((ComputableInPolyTime.snd encRat (encPair encRat encRat)).comp (hk.of_enc_eq fun _ => rfl))
  have hM (a b : PauliAxis) :
      ComputableInPolyTime
        (fun q : Matrix (Fin 8) (Fin 2) GaussianRat × (PauliAxis → ℚ) =>
          referenceRationalFieldMatrix q.1 a b) E encRat := by
    have hcomp := (referenceRationalControlCompression_polytime b).comp hW
    have hdiag (i : Fin 2) : ComputableInPolyTime
        (fun q : Matrix (Fin 8) (Fin 2) GaussianRat × (PauliAxis → ℚ) =>
          (∑ l : Fin 2, gaussianRatPauli a i l * referenceRationalControlCompression q.1 b l i).re) E encRat :=
      gaussianRat_re_polytime.comp (finSum_gaussianRat_polytime fun l =>
        gaussianRat_mul' (ComputableInPolyTime.const (gaussianRatPauli a i l))
          ((encFinMat_apply_polytime encGaussianRat l i 0).comp hcomp))
    exact (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_add' (hdiag 0) (hdiag 1))
      (ComputableInPolyTime.const (2 : ℚ))).of_enc_eq fun q => congrArg encRat (by
        simp [referenceRationalFieldMatrix, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two])
  have hdet (M : PauliAxis → PauliAxis → (Matrix (Fin 8) (Fin 2) GaussianRat × (PauliAxis → ℚ)) → ℚ)
      (hMe : ∀ a b, ComputableInPolyTime (M a b) E encRat) :
      ComputableInPolyTime (fun q => corePauliDeterminant (Matrix.of fun a b => M a b q)) E encRat := by
    unfold corePauliDeterminant
    have t (a1 b1 a2 b2 a3 b3 : PauliAxis) :=
      ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' (hMe a1 b1) (hMe a2 b2)) (hMe a3 b3)
    exact ComputableInPolyTime.rat_sub'
      (ComputableInPolyTime.rat_add'
        (ComputableInPolyTime.rat_add'
          (ComputableInPolyTime.rat_sub'
            (ComputableInPolyTime.rat_sub' (t .X .X .Y .Y .Z .Z) (t .X .X .Y .Z .Z .Y))
            (t .X .Y .Y .X .Z .Z))
          (t .X .Y .Y .Z .Z .X))
        (t .X .Z .Y .X .Z .Y))
      (t .X .Z .Y .Y .Z .X)
  have hD := hdet (fun a b q => referenceRationalFieldMatrix q.1 a b) hM
  have hcol (col : PauliAxis) :
      ComputableInPolyTime
        (fun q : Matrix (Fin 8) (Fin 2) GaussianRat × (PauliAxis → ℚ) =>
          corePauliDeterminant ((referenceRationalFieldMatrix q.1).updateCol col q.2) /
            corePauliDeterminant (referenceRationalFieldMatrix q.1)) E encRat := by
    have hN := hdet (fun a b q => if b = col then q.2 a else referenceRationalFieldMatrix q.1 a b)
      (fun a b => by by_cases hb : b = col <;> simp only [hb, ↓reduceIte]; exact hkA a; exact hM a b)
    exact (ComputableInPolyTime.rat_div' hN hD).of_enc_eq fun q => congrArg encRat (by
      congr 1; congr 1; ext a b; simp [Matrix.updateCol_apply])
  exact ((hcol .X).prod ((hcol .Y).prod (hcol .Z))).of_enc_eq fun q => by
    change encPair encRat (encPair encRat encRat) _ = encPair encRat (encPair encRat encRat) _
    rfl

private lemma referenceRationalFieldTrace_polytime :
    ComputableInPolyTime
      (fun q : Matrix (Fin 8) (Fin 2) GaussianRat × (PauliAxis → ℚ) =>
        referenceRationalFieldTrace q.1 q.2)
      (encPair (encFinMat 8 2 encGaussianRat) (encAxisFun encRat)) encRat := by
  let E := encPair (encFinMat 8 2 encGaussianRat) (encAxisFun encRat)
  have hW := ComputableInPolyTime.fst (encFinMat 8 2 encGaussianRat) (encAxisFun encRat)
  have hf := ComputableInPolyTime.snd (encFinMat 8 2 encGaussianRat) (encAxisFun encRat)
  have hterm (a : PauliAxis) :
      ComputableInPolyTime
        (fun q : Matrix (Fin 8) (Fin 2) GaussianRat × (PauliAxis → ℚ) =>
          q.2 a * (referenceRationalControlCompression q.1 a).trace.re / 2) E encRat := by
    have hfa : ComputableInPolyTime (fun q : Matrix (Fin 8) (Fin 2) GaussianRat × (PauliAxis → ℚ) => q.2 a) E encRat := by
      cases a
      · exact (ComputableInPolyTime.fst encRat (encPair encRat encRat)).comp (hf.of_enc_eq fun _ => rfl)
      · exact (ComputableInPolyTime.fst encRat encRat).comp
          ((ComputableInPolyTime.snd encRat (encPair encRat encRat)).comp (hf.of_enc_eq fun _ => rfl))
      · exact (ComputableInPolyTime.snd encRat encRat).comp
          ((ComputableInPolyTime.snd encRat (encPair encRat encRat)).comp (hf.of_enc_eq fun _ => rfl))
    have hcomp := (referenceRationalControlCompression_polytime a).comp hW
    have htr : ComputableInPolyTime
        (fun q : Matrix (Fin 8) (Fin 2) GaussianRat × (PauliAxis → ℚ) =>
          (referenceRationalControlCompression q.1 a).trace.re) E encRat :=
      (ComputableInPolyTime.rat_add'
        (gaussianRat_re_polytime.comp ((encFinMat_apply_polytime encGaussianRat 0 0 0).comp hcomp))
        (gaussianRat_re_polytime.comp ((encFinMat_apply_polytime encGaussianRat 1 1 0).comp hcomp))).of_enc_eq
        fun q => congrArg encRat (by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two])
    exact ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' hfa htr)
      (ComputableInPolyTime.const (2 : ℚ))
  exact (ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_add' (hterm .X) (hterm .Y)) (hterm .Z)).of_enc_eq
    fun q => congrArg encRat (by
      unfold referenceRationalFieldTrace
      change (∑ a ∈ ({PauliAxis.X, PauliAxis.Y, PauliAxis.Z} : Finset PauliAxis),
        (q.2 a * (referenceRationalControlCompression q.1 a).trace.re / 2)) = _
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc])

private lemma responseRationalSecondOrder_polytime :
    ComputableInPolyTime
      (fun q : Matrix (Fin 24) (Fin 24) GaussianRat × (Fin 12 → ℚ) =>
        responseRationalSecondOrder q.1 (responseRationalComplexCoordinates q.2))
      (encPair (encFinMat 24 24 encGaussianRat) (encFinFun 12 encRat))
      (encFinMat 4 4 encGaussianRat) := by
  let E := encPair (encFinMat 24 24 encGaussianRat) (encFinFun 12 encRat)
  have hG := ComputableInPolyTime.fst (encFinMat 24 24 encGaussianRat) (encFinFun 12 encRat)
  have hv := ComputableInPolyTime.snd (encFinMat 24 24 encGaussianRat) (encFinFun 12 encRat)
  have hx (j : Fin 6) : ComputableInPolyTime
      (fun q : Matrix (Fin 24) (Fin 24) GaussianRat × (Fin 12 → ℚ) =>
        responseRationalComplexCoordinates q.2 j) E encGaussianRat :=
    gaussianRat_mk_polytime
      ((encFinFun_apply_polytime encRat (Fin.castAdd 6 j) 0).comp hv)
      ((encFinFun_apply_polytime encRat (Fin.natAdd 6 j) 0).comp hv)
  apply encFinMat_of_polytime; intro u v
  exact (gaussianRat_neg_polytime.comp (finSum_gaussianRat_polytime fun j =>
    finSum_gaussianRat_polytime fun k =>
      gaussianRat_mul'
        (gaussianRat_mul' (gaussianRat_star_polytime.comp (hx j))
          ((encFinMat_apply_polytime encGaussianRat (responseGramIndex j u) (responseGramIndex k v) 0).comp hG))
        (hx k))).of_enc_eq fun _ => rfl

private lemma responseRationalPauliCoordinate_polytime (p : ResponsePauliPair) :
    ComputableInPolyTime (fun A : Matrix (Fin 4) (Fin 4) GaussianRat => responseRationalPauliCoordinate A p)
      (encFinMat 4 4 encGaussianRat) encRat := by
  unfold responseRationalPauliCoordinate
  have hsum : ComputableInPolyTime
      (fun A : Matrix (Fin 4) (Fin 4) GaussianRat =>
        ∑ u : Fin 4, ∑ v : Fin 4,
          (gaussianIntRat (responseByproductPauliProductInteger p u v) * A v u).re)
      (encFinMat 4 4 encGaussianRat) encRat :=
    finSum_rat_polytime fun u => finSum_rat_polytime fun v =>
      gaussianRat_re_polytime.comp (gaussianRat_mul'
        (ComputableInPolyTime.const (gaussianIntRat (responseByproductPauliProductInteger p u v)))
        (encFinMat_apply_polytime encGaussianRat v u 0))
  have hre_sum : ∀ (s : Finset (Fin 4)) (f : Fin 4 → GaussianRat),
      (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  exact (ComputableInPolyTime.rat_div' hsum (ComputableInPolyTime.const (4 : ℚ))).of_enc_eq fun A =>
    congrArg encRat (by
      rw [Fintype.sum_prod_type]
      dsimp only
      simp_rw [hre_sum])

/-! ## Section 2: List-Level Part II Longitudinal Compiler and Exact Equivalence -/

private def rotateBond (R : Matrix (Fin 2) (Fin 2) GaussianRat) (c : ℚ × ℚ × ℚ) : Fin 9 → ℚ :=
  fun r =>
    let (a, b) := responseAxisPairEquiv.symm r
    let ex : PauliAxis → ℚ | .X => c.1 | .Y => c.2.1 | .Z => c.2.2
    max (-1) (min 1 (∑ k : PauliAxis, ex k * rationalPauliRotation R a k * rationalPauliRotation R b k))

private def rotateSiteBg (R : Matrix (Fin 2) (Fin 2) GaussianRat) (f : ℚ × ℚ × ℚ) :
    Matrix (Fin 2) (Fin 2) GaussianRat :=
  let loc := gaussianRatScale f.1 1 • gaussianRatPauli .X + gaussianRatScale f.2.1 1 • gaussianRatPauli .Y
  R * loc * Rᴴ

private def driveAtSite (cals : List (Fin 12 → ℚ)) (q : ℕ) (a : PauliAxis) : ℚ :=
  let c := q / 13
  let r := q % 13
  if r < 3 then 0
  else
    let e := c
    let v := cals.getD e 0
    ∑ j : Fin 6,
      if r - 3 = (responseActiveSite j).val then
        (if a = responseRealAxis j then v (Fin.castAdd 6 j) else 0) +
        (if a = responseImagAxis j then v (Fin.natAdd 6 j) * responseImagSignRat j else 0)
      else 0

private def controlsAtSite (fSite fLeft fRight : List (PauliAxis → ℚ)) (u : List ℚ)
    (longStr : ℚ) (m q : ℕ) (a : PauliAxis) : ℚ :=
  let c := q / 13
  let r := q % 13
  if r = 0 ∧ !coreControlRight a then
    (fSite.getD c 0) a +
      (if c < m then (fLeft.getD c 0) a else 0) +
      (if 0 < c then (fRight.getD (c - 1) 0) a else 0) +
      (if a = .Z then longStr * u.getD c 0 else 0)
  else if r = 2 ∧ coreControlRight a then
    (fSite.getD c 0) a +
      (if c < m then (fLeft.getD c 0) a else 0) +
      (if 0 < c then (fRight.getD (c - 1) 0) a else 0)
  else 0

/-- Complete list-level Part II longitudinal compiler: maps `(J, h, a, b)` directly to
    `(h_out, A_out, B_out)`. -/
def compilePartIIList (qp : PartIILongitudinalParameters)
    (J h : List (ℚ × ℚ × ℚ)) (a b : ℚ) : List (ℚ × ℚ × ℚ) × ℚ × ℚ :=
  let m := h.length - 1
  let δ := b - a
  let d := δ / 2
  let pRot := sufficientDyadicBits qp.rotationMinimum (partIILongitudinalBackgroundTol δ m qp.rotationBound)
  let R := referenceCoreZRotationContractRat qp.chart qp.rotationBound pRot
  let bits := partIIOutputGrid qp.scale d m
  let p := partIIComputationBits qp.scale d m qp.coefficientBound qp.coefficientMinimum
  let ε := partIIProgramScale qp.scale d m
  let W := responseRationalCoreBasis p
  let G := responseSparseRationalGram responseInverseScale p
  let Jrot := J.map (rotateBond R)
  let Krot := h.map (rotateSiteBg R)
  let u := h.map fun f => f.2.2
  let cals := Jrot.map fun je => responseRationalCalibration p (referenceRationalChartTarget je)
  let fSite := Krot.map fun ki =>
    referenceRationalFieldSolve W (fun ax => responseTargetRat * referenceRationalPauli ax ki)
  let fLeft := cals.map fun cal =>
    let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
    referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (referencePauliChartIndex ax, 0))
  let fRight := cals.map fun cal =>
    let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
    referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (0, referencePauliChartIndex ax))
  let longStr := referenceLongitudinalStrengthRat p
  let longShift := referenceLongitudinalShiftRat p
  let siteShift := ((List.range (m + 1)).map fun i =>
    referenceRationalFieldTrace W (fSite.getD i 0) - responseTargetRat * (Krot.getD i 0).trace.re / 2 +
      longShift * u.getD i 0).foldl (· + ·) 0
  let edgeShift := ((List.range m).map fun e =>
    let A := responseRationalSecondOrder G (responseRationalComplexCoordinates (cals.getD e 0))
    referenceRationalFieldTrace W (fLeft.getD e 0) + referenceRationalFieldTrace W (fRight.getD e 0) +
      responseRationalPauliCoordinate A (0, 0)).foldl (· + ·) 0
  let totalShift := siteShift + edgeShift
  let ω := roundNearestDyadicRat bits (ε ^ 2 * totalShift - referenceUnitShiftRat m p)
  let outFields := (List.range (referenceChainLength m)).map fun q =>
    let mkAxis (ax : PauliAxis) : ℚ :=
      let qF : Fin (referenceChainLength m) := ⟨q % referenceChainLength m, Nat.mod_lt _ (by unfold referenceChainLength; omega)⟩
      let dr := driveAtSite cals q ax
      let ct := controlsAtSite fSite fLeft fRight u longStr m q ax
      roundNearestDyadicRat bits (referenceFixedSpinSignRat q ax * (referenceUnitFieldRat m qF ax + ε * dr + ε ^ 2 * ct))
    (mkAxis .X, mkAxis .Y, mkAxis .Z)
  let thresh := partIICompileThresholds m (qp.scale / 2) ω a b
  (outFields, thresh.1, thresh.2)

/-! ### Exact equivalence between `compilePartIIList` and `partIICompileXYZLongitudinal` -/

private lemma foldl_rat_add_eq_sum (xs : List ℚ) : xs.foldl (· + ·) 0 = xs.sum := by
  have h (l : List ℚ) (init : ℚ) : l.foldl (· + ·) init = init + l.sum := by
    induction l generalizing init with
    | nil => simp
    | cons a l ih => simp [ih, add_assoc]
  simpa using h xs 0

private lemma driveAtSite_exact {m : ℕ} (cals : List (Fin 12 → ℚ)) (hcals : cals.length = m)
    (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    driveAtSite cals q.val a =
      referenceMediatorDriveRat (fun e : Fin m => responseRationalComplexCoordinates (cals.getD e.val 0)) q a := by
  unfold driveAtSite referenceMediatorDriveRat rationalFieldCoefficientAt
  simp only [Finset.sum_apply, Pi.add_apply]
  have hq : q.val < 13 * m + 3 := q.isLt
  have hrmod : q.val % 13 < 13 := Nat.mod_lt _ (by decide)
  by_cases hr3 : q.val % 13 < 3
  · simp only [hr3, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun j _ => ?_
    have hpos : (referencePhysicalPosition (.inr e) (responseActiveSite j)).val =
        13 * e.val + 3 + (responseActiveSite j).val := rfl
    have hne : q ≠ referencePhysicalPosition (.inr e) (responseActiveSite j) := by
      intro h; have hv := congrArg Fin.val h; rw [hpos] at hv
      have hlt : (responseActiveSite j).val < 10 := (responseActiveSite j).isLt
      omega
    simp [hne]
  · simp only [hr3, ↓reduceIte]
    have hcm : q.val / 13 < m := by omega
    let e0 : Fin m := ⟨q.val / 13, hcm⟩
    symm
    rw [Finset.sum_eq_single e0]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hpos : (referencePhysicalPosition (.inr e0) (responseActiveSite j)).val =
          13 * (q.val / 13) + 3 + (responseActiveSite j).val := rfl
      have hlt : (responseActiveSite j).val < 10 := (responseActiveSite j).isLt
      have heq_iff : q = referencePhysicalPosition (.inr e0) (responseActiveSite j) ↔
          q.val % 13 - 3 = (responseActiveSite j).val := by
        rw [Fin.ext_iff, hpos]; omega
      by_cases hj : q.val % 13 - 3 = (responseActiveSite j).val
      · rw [ite_eq_left hj, heq_iff.mpr hj]
        have hdiv : (referencePhysicalPosition (.inr e0) (responseActiveSite j)).val / 13 = e0.val := by
          rw [hpos]; dsimp [e0]; omega
        simp [responseRationalComplexCoordinates, hdiv]
      · rw [ite_eq_right hj]
        have hne : q ≠ referencePhysicalPosition (.inr e0) (responseActiveSite j) := fun h => hj (heq_iff.mp h)
        simp [hne]
    · intro e _ he
      refine Finset.sum_eq_zero fun j _ => ?_
      have hpos : (referencePhysicalPosition (.inr e) (responseActiveSite j)).val =
          13 * e.val + 3 + (responseActiveSite j).val := rfl
      have hlt : (responseActiveSite j).val < 10 := (responseActiveSite j).isLt
      have hne : q ≠ referencePhysicalPosition (.inr e) (responseActiveSite j) := by
        intro h; have hv := congrArg Fin.val h; rw [hpos] at hv
        apply he; ext; change e.val = q.val / 13; omega
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ e0) h

private lemma controlsAtSite_exact {m : ℕ} (fSite fLeft fRight : List (PauliAxis → ℚ)) (u : List ℚ)
    (longStr : ℚ) (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    controlsAtSite fSite fLeft fRight u longStr m q.val a =
      referenceCoreControlsRat (fun i : Fin (m + 1) => fSite.getD i.val 0)
        (fun e : Fin m => fLeft.getD e.val 0) (fun e : Fin m => fRight.getD e.val 0) q a +
      referenceLongitudinalCoefficientsRat (fun i : Fin (m + 1) => longStr * u.getD i.val 0) q a := by
  have hq : q.val < 13 * m + 3 := q.isLt
  have hc_lt : q.val / 13 < m + 1 := by omega
  let c0 : Fin (m + 1) := ⟨q.val / 13, hc_lt⟩
  have hcr_lt : (if coreControlRight a then 2 else 0) < 13 := by
    cases coreControlRight a <;> decide
  have hcore_ctrl : ∀ (i : Fin (m + 1)) (f : PauliAxis → ℚ),
      referenceCoreControlRat i f q a =
        if q.val = 13 * i.val + (if coreControlRight a then 2 else 0) then f a else 0 := by
    intro i f
    unfold referenceCoreControlRat rationalFieldCoefficientAt
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single a]
    · have hpos : (referencePhysicalPosition (.inl i) (if coreControlRight a then (2 : Fin 3) else 0)).val =
          13 * i.val + (if coreControlRight a then 2 else 0) := by
        cases coreControlRight a <;> rfl
      simp only [eq_self_iff_true, and_true, Fin.ext_iff, hpos]
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ a) h
  unfold referenceCoreControlsRat referenceLongitudinalCoefficientsRat
  simp only [Finset.sum_apply, Pi.add_apply, hcore_ctrl]
  have hsumSite : (∑ i : Fin (m + 1), if q.val = 13 * i.val + (if coreControlRight a then 2 else 0)
      then fSite.getD i.val 0 a else 0) =
      if q.val % 13 = (if coreControlRight a then 2 else 0) then fSite.getD (q.val / 13) 0 a else 0 := by
    by_cases hr : q.val % 13 = (if coreControlRight a then 2 else 0)
    · rw [ite_eq_left hr, Finset.sum_eq_single c0]
      · have h1 : q.val = 13 * c0.val + (if coreControlRight a then 2 else 0) := by
          dsimp [c0]; omega
        rw [if_pos h1]
      · intro i _ hi
        have hne : q.val ≠ 13 * i.val + (if coreControlRight a then 2 else 0) := by
          intro h; apply hi; ext; dsimp [c0]; omega
        rw [if_neg hne]
      · intro h; exact absurd (Finset.mem_univ c0) h
    · rw [ite_eq_right hr]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : q.val ≠ 13 * i.val + (if coreControlRight a then 2 else 0) := by
        intro h; apply hr; omega
      rw [if_neg hne]
  have hsumLeft : (∑ e : Fin m, if q.val = 13 * e.castSucc.val + (if coreControlRight a then 2 else 0)
      then fLeft.getD e.val 0 a else 0) =
      if q.val % 13 = (if coreControlRight a then 2 else 0) ∧ q.val / 13 < m then fLeft.getD (q.val / 13) 0 a else 0 := by
    by_cases h : q.val % 13 = (if coreControlRight a then 2 else 0) ∧ q.val / 13 < m
    · rw [ite_eq_left h, Finset.sum_eq_single ⟨q.val / 13, h.2⟩]
      · have h1 : q.val = 13 * (q.val / 13) + (if coreControlRight a then 2 else 0) := by omega
        rw [Fin.val_castSucc, if_pos h1]
      · intro e _ he
        have hne : q.val ≠ 13 * e.castSucc.val + (if coreControlRight a then 2 else 0) := by
          intro heq; rw [Fin.val_castSucc] at heq; apply he; ext; change e.val = q.val / 13; omega
        rw [if_neg hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hne : q.val ≠ 13 * e.castSucc.val + (if coreControlRight a then 2 else 0) := by
        intro heq; rw [Fin.val_castSucc] at heq; apply h; exact ⟨by omega, by omega⟩
      rw [if_neg hne]
  have hsumRight : (∑ e : Fin m, if q.val = 13 * e.succ.val + (if coreControlRight a then 2 else 0)
      then fRight.getD e.val 0 a else 0) =
      if q.val % 13 = (if coreControlRight a then 2 else 0) ∧ 0 < q.val / 13 then fRight.getD (q.val / 13 - 1) 0 a else 0 := by
    by_cases h : q.val % 13 = (if coreControlRight a then 2 else 0) ∧ 0 < q.val / 13
    · have hlt : q.val / 13 - 1 < m := by omega
      rw [ite_eq_left h, Finset.sum_eq_single ⟨q.val / 13 - 1, hlt⟩]
      · have h1 : q.val = 13 * (q.val / 13 - 1 + 1) + (if coreControlRight a then 2 else 0) := by omega
        rw [Fin.val_succ, if_pos h1]
      · intro e _ he
        have hne : q.val ≠ 13 * e.succ.val + (if coreControlRight a then 2 else 0) := by
          intro heq; rw [Fin.val_succ] at heq; apply he; ext; change e.val = q.val / 13 - 1; omega
        rw [if_neg hne]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun e _ => ?_
      have hne : q.val ≠ 13 * e.succ.val + (if coreControlRight a then 2 else 0) := by
        intro heq; rw [Fin.val_succ] at heq; apply h; exact ⟨by omega, by omega⟩
      rw [if_neg hne]
  have hsumLong : (∑ i : Fin (m + 1), if q = referenceLongitudinalSite i ∧ a = .Z then
      longStr * u.getD i.val 0 else 0) =
      if q.val % 13 = 0 ∧ a = .Z then longStr * u.getD (q.val / 13) 0 else 0 := by
    by_cases h : q.val % 13 = 0 ∧ a = .Z
    · rw [ite_eq_left h, Finset.sum_eq_single c0]
      · have h1 : q = referenceLongitudinalSite c0 := by
          ext; change q.val = 13 * (q.val / 13) + 0; omega
        rw [if_pos ⟨h1, h.2⟩]
      · intro i _ hi
        have hne : ¬(q = referenceLongitudinalSite i ∧ a = .Z) := by
          rintro ⟨heq, _⟩; have hv := congrArg Fin.val heq
          change q.val = 13 * i.val + 0 at hv
          apply hi; ext; dsimp [c0]; omega
        rw [if_neg hne]
      · intro hm; exact absurd (Finset.mem_univ c0) hm
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : ¬(q = referenceLongitudinalSite i ∧ a = .Z) := by
        rintro ⟨heq, ha⟩
        have hv := congrArg Fin.val heq
        change q.val = 13 * i.val + 0 at hv
        exact h ⟨by omega, ha⟩
      rw [if_neg hne]
  rw [Finset.sum_add_distrib, hsumSite, hsumLeft, hsumRight, hsumLong]
  unfold controlsAtSite
  cases hcr : coreControlRight a
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, and_true, and_false]
    by_cases hr0 : q.val % 13 = 0
    · simp only [hr0, ↓reduceIte, true_and]; ring
    · simp [hr0]
  · simp only [↓reduceIte, Bool.not_true, and_true]
    have haZ : a ≠ .Z := by
      cases a <;> simp [coreControlRight] at hcr ⊢
    by_cases hr2 : q.val % 13 = 2
    · simp only [hr2, ↓reduceIte, true_and, haZ, OfNat.ofNat_ne_zero, false_and, add_zero]; ring
    · simp [hr2, haZ]

private lemma rationalXYZChain_cast_scalar {n m : ℕ} (h : n = m) (C : RationalXYZChain n) :
    (C.cast h).scalar = C.scalar := by subst h; rfl

private lemma rationalXYZChain_cast_exchange {n m : ℕ} (h : n = m) (C : RationalXYZChain n)
    (e : Fin (m - 1)) (a : PauliAxis) :
    (C.cast h).exchange e a = C.exchange (Fin.cast (congrArg (· - 1) h.symm) e) a := by subst h; rfl

private lemma rationalXYZChain_cast_field {n m : ℕ} (h : n = m) (C : RationalXYZChain n)
    (i : Fin m) (a : PauliAxis) :
    (C.cast h).field i a = C.field (Fin.cast h.symm i) a := by subst h; rfl

theorem compilePartIIList_exact (qp : PartIILongitudinalParameters)
    (J h : List (ℚ × ℚ × ℚ)) (a b : ℚ) (hn : 0 < h.length) (hJlen : J.length + 1 = h.length) :
    let m := h.length - 1
    let H := (listToRationalXYZ J h).cast (by omega : h.length = m + 1)
    let O := partIICompileXYZLongitudinal qp.chart qp.rotationBound qp.rotationMinimum qp.scale
      (b - a) qp.coefficientBound qp.coefficientMinimum H.withoutLongitudinal (fun i => H.field i .Z)
    let T := partIICompileThresholds m (qp.scale / 2) O.2 a b
    let res := compilePartIIList qp J h a b
    res.1.length = referenceChainLength m ∧
    (∀ (q : Fin (referenceChainLength m)),
      res.1.getD q.val (0, 0, 0) = (O.1.field q .X, O.1.field q .Y, O.1.field q .Z)) ∧
    res.2.1 = T.1 ∧ res.2.2 = T.2 := by
  intro m H O T res
  set δ := b - a
  set d := δ / 2
  set pRot := sufficientDyadicBits qp.rotationMinimum (partIILongitudinalBackgroundTol δ m qp.rotationBound)
  set R := referenceCoreZRotationContractRat qp.chart qp.rotationBound pRot
  set bits := partIIOutputGrid qp.scale d m
  set p := partIIComputationBits qp.scale d m qp.coefficientBound qp.coefficientMinimum
  set ε := partIIProgramScale qp.scale d m
  set W := responseRationalCoreBasis p
  set G := responseSparseRationalGram responseInverseScale p
  have hJ_len : J.length = m := by omega
  have hJrot_get (e : Fin m) :
      (J.map (rotateBond R)).getD e.val 0 = referenceRotatedInteractionsRat H.withoutLongitudinal R e := by
    rw [List.getD_eq_getElem _ _ (by simp [hJ_len, e.isLt]), List.getElem_map]
    funext r
    unfold rotateBond referenceRotatedInteractionsRat
    rcases responseAxisPairEquiv.symm r with ⟨ax, bx⟩
    dsimp only
    congr 2
    refine Finset.sum_congr rfl fun k _ => ?_
    have hex : H.withoutLongitudinal.exchange e k =
        match k with | .X => J[e.val].1 | .Y => J[e.val].2.1 | .Z => J[e.val].2.2 := by
      dsimp only [H, RationalXYZChain.withoutLongitudinal]
      rw [rationalXYZChain_cast_exchange]
      dsimp only [listToRationalXYZ, Fin.val_cast]
      rw [List.getD_eq_getElem _ _ (by omega)]
      cases k <;> rfl
    rw [hex]; cases k <;> rfl
  have hKrot_get (i : Fin (m + 1)) :
      (h.map (rotateSiteBg R)).getD i.val 0 = referenceRotatedLocalTermsRat H.withoutLongitudinal R i := by
    rw [List.getD_eq_getElem _ _ (by simp [m]; omega), List.getElem_map]
    unfold rotateSiteBg referenceRotatedLocalTermsRat referenceXYZLocalTermsRat
    congr 2
    have hsum : (∑ ax : PauliAxis, gaussianRatScale (H.withoutLongitudinal.field i ax) 1 • gaussianRatPauli ax) =
        gaussianRatScale (H.withoutLongitudinal.field i .X) 1 • gaussianRatPauli .X +
        gaussianRatScale (H.withoutLongitudinal.field i .Y) 1 • gaussianRatPauli .Y +
        gaussianRatScale (H.withoutLongitudinal.field i .Z) 1 • gaussianRatPauli .Z := by
      change (∑ ax ∈ ({.X, .Y, .Z} : Finset PauliAxis), _) = _
      rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
    rw [hsum]
    have hfZ : H.withoutLongitudinal.field i .Z = 0 := by simp [RationalXYZChain.withoutLongitudinal]
    have hfX : H.withoutLongitudinal.field i .X = h[i.val].1 := by
      dsimp only [H, RationalXYZChain.withoutLongitudinal]
      rw [if_neg (by decide), rationalXYZChain_cast_field]
      rfl
    have hfY : H.withoutLongitudinal.field i .Y = h[i.val].2.1 := by
      dsimp only [H, RationalXYZChain.withoutLongitudinal]
      rw [if_neg (by decide), rationalXYZChain_cast_field]
      rfl
    rw [hfX, hfY, hfZ]
    ext r c : 1 <;> simp [gaussianRatScale]
  have hu_get (i : Fin (m + 1)) :
      (h.map fun f => f.2.2).getD i.val 0 = H.field i .Z := by
    rw [List.getD_eq_getElem _ _ (by simp [m]; omega), List.getElem_map]
    dsimp only [H]
    rw [rationalXYZChain_cast_field]
    rfl
  have hcals_get (e : Fin m) :
      ((J.map (rotateBond R)).map fun je => responseRationalCalibration p (referenceRationalChartTarget je)).getD e.val 0 =
      responseRationalCalibration p (referenceRationalChartTarget (referenceRotatedInteractionsRat H.withoutLongitudinal R e)) := by
    rw [List.getD_eq_getElem _ _ (by simp [hJ_len, e.isLt]), List.getElem_map]
    have h1 := hJrot_get e
    rw [List.getD_eq_getElem _ _ (by simp [hJ_len, e.isLt])] at h1
    rw [h1]
  have hfSite_get (i : Fin (m + 1)) :
      ((h.map (rotateSiteBg R)).map fun ki =>
        referenceRationalFieldSolve W (fun ax => responseTargetRat * referenceRationalPauli ax ki)).getD i.val 0 =
      referenceRationalSiteFields p (referenceRotatedLocalTermsRat H.withoutLongitudinal R i) := by
    rw [List.getD_eq_getElem _ _ (by simp [m]; omega), List.getElem_map]
    have h1 := hKrot_get i
    rw [List.getD_eq_getElem _ _ (by simp [m]; omega)] at h1
    rw [h1]; rfl
  have hfLeft_get (e : Fin m) :
      (((J.map (rotateBond R)).map fun je => responseRationalCalibration p (referenceRationalChartTarget je)).map fun cal =>
        let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
        referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (referencePauliChartIndex ax, 0))).getD e.val 0 =
      referenceRationalByproductFields p (referenceRationalChartTarget (referenceRotatedInteractionsRat H.withoutLongitudinal R e)) false := by
    rw [List.getD_eq_getElem _ _ (by simp [hJ_len, e.isLt]), List.getElem_map]
    have h1 := hcals_get e
    rw [List.getD_eq_getElem _ _ (by simp [hJ_len, e.isLt])] at h1
    rw [h1]
    simp [referenceRationalByproductFields, responseComputedSecondOrder, eagerFiniteMatrix_eq, W, G]
  have hfRight_get (e : Fin m) :
      (((J.map (rotateBond R)).map fun je => responseRationalCalibration p (referenceRationalChartTarget je)).map fun cal =>
        let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
        referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (0, referencePauliChartIndex ax))).getD e.val 0 =
      referenceRationalByproductFields p (referenceRationalChartTarget (referenceRotatedInteractionsRat H.withoutLongitudinal R e)) true := by
    rw [List.getD_eq_getElem _ _ (by simp [hJ_len, e.isLt]), List.getElem_map]
    have h1 := hcals_get e
    rw [List.getD_eq_getElem _ _ (by simp [hJ_len, e.isLt])] at h1
    rw [h1]
    simp [referenceRationalByproductFields, responseComputedSecondOrder, eagerFiniteMatrix_eq, W, G]
  -- Check scalar shift equality `ω = O.2`
  have hshift_eq :
      let Jrot := J.map (rotateBond R)
      let Krot := h.map (rotateSiteBg R)
      let u := h.map fun f => f.2.2
      let cals := Jrot.map fun je => responseRationalCalibration p (referenceRationalChartTarget je)
      let fSite := Krot.map fun ki =>
        referenceRationalFieldSolve W (fun ax => responseTargetRat * referenceRationalPauli ax ki)
      let fLeft := cals.map fun cal =>
        let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
        referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (referencePauliChartIndex ax, 0))
      let fRight := cals.map fun cal =>
        let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
        referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (0, referencePauliChartIndex ax))
      let siteShift := ((List.range (m + 1)).map fun i =>
        referenceRationalFieldTrace W (fSite.getD i 0) - responseTargetRat * (Krot.getD i 0).trace.re / 2 +
          referenceLongitudinalShiftRat p * u.getD i 0).foldl (· + ·) 0
      let edgeShift := ((List.range m).map fun e =>
        let A := responseRationalSecondOrder G (responseRationalComplexCoordinates (cals.getD e 0))
        referenceRationalFieldTrace W (fLeft.getD e 0) + referenceRationalFieldTrace W (fRight.getD e 0) +
          responseRationalPauliCoordinate A (0, 0)).foldl (· + ·) 0
      siteShift + edgeShift =
        (referenceRationalProgram_addLongitudinal p
          (referenceRationalProgram p (referenceRotatedInteractionsRat H.withoutLongitudinal R)
            (referenceRotatedLocalTermsRat H.withoutLongitudinal R))
          (fun i => H.field i .Z)).shift := by
    dsimp only
    rw [foldl_rat_add_eq_sum, foldl_rat_add_eq_sum]
    have hrange (k : ℕ) (f : ℕ → ℚ) : ((List.range k).map f).sum = ∑ i : Fin k, f i.val := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]
        simp
    rw [hrange, hrange]
    unfold referenceRationalProgram_addLongitudinal referenceRationalProgram
    simp only [eagerFiniteMatrix_eq]
    rw [Finset.sum_add_distrib]
    have h1 : (∑ i : Fin (m + 1), (referenceRationalFieldTrace W
        (((h.map (rotateSiteBg R)).map fun ki =>
          referenceRationalFieldSolve W (fun ax => responseTargetRat * referenceRationalPauli ax ki)).getD i.val 0) -
        responseTargetRat * ((h.map (rotateSiteBg R)).getD i.val 0).trace.re / 2)) =
      ∑ i : Fin (m + 1), (referenceRationalFieldTrace W
        (referenceRationalSiteFields p (referenceRotatedLocalTermsRat H.withoutLongitudinal R i)) -
        responseTargetRat * (referenceRotatedLocalTermsRat H.withoutLongitudinal R i).trace.re / 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hfSite_get i, hKrot_get i]
    have h2 : (∑ i : Fin (m + 1), referenceLongitudinalShiftRat p * (h.map fun f => f.2.2).getD i.val 0) =
      ∑ i : Fin (m + 1), referenceLongitudinalShiftRat p * H.field i .Z := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hu_get i]
    have h3 : (∑ e : Fin m, (referenceRationalFieldTrace W
        ((((J.map (rotateBond R)).map fun je => responseRationalCalibration p (referenceRationalChartTarget je)).map fun cal =>
          let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
          referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (referencePauliChartIndex ax, 0))).getD e.val 0) +
        referenceRationalFieldTrace W
        ((((J.map (rotateBond R)).map fun je => responseRationalCalibration p (referenceRationalChartTarget je)).map fun cal =>
          let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
          referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (0, referencePauliChartIndex ax))).getD e.val 0) +
        responseRationalPauliCoordinate
          (responseRationalSecondOrder G (responseRationalComplexCoordinates
            (((J.map (rotateBond R)).map fun je => responseRationalCalibration p (referenceRationalChartTarget je)).getD e.val 0))) (0, 0))) =
      ∑ e : Fin m, (referenceRationalFieldTrace W
        (referenceRationalByproductFields p (referenceRationalChartTarget (referenceRotatedInteractionsRat H.withoutLongitudinal R e)) false) +
        referenceRationalFieldTrace W
        (referenceRationalByproductFields p (referenceRationalChartTarget (referenceRotatedInteractionsRat H.withoutLongitudinal R e)) true) +
        responseRationalPauliCoordinate (responseComputedSecondOrder p
          (referenceRationalChartTarget (referenceRotatedInteractionsRat H.withoutLongitudinal R e))) (0, 0)) := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [hfLeft_get e, hfRight_get e, hcals_get e]
      rfl
    rw [h1, h2, h3]
    dsimp only [W]
    ring
  have hω_eq :
      let Jrot := J.map (rotateBond R)
      let Krot := h.map (rotateSiteBg R)
      let u := h.map fun f => f.2.2
      let cals := Jrot.map fun je => responseRationalCalibration p (referenceRationalChartTarget je)
      let fSite := Krot.map fun ki =>
        referenceRationalFieldSolve W (fun ax => responseTargetRat * referenceRationalPauli ax ki)
      let fLeft := cals.map fun cal =>
        let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
        referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (referencePauliChartIndex ax, 0))
      let fRight := cals.map fun cal =>
        let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
        referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (0, referencePauliChartIndex ax))
      let siteShift := ((List.range (m + 1)).map fun i =>
        referenceRationalFieldTrace W (fSite.getD i 0) - responseTargetRat * (Krot.getD i 0).trace.re / 2 +
          referenceLongitudinalShiftRat p * u.getD i 0).foldl (· + ·) 0
      let edgeShift := ((List.range m).map fun e =>
        let A := responseRationalSecondOrder G (responseRationalComplexCoordinates (cals.getD e 0))
        referenceRationalFieldTrace W (fLeft.getD e 0) + referenceRationalFieldTrace W (fRight.getD e 0) +
          responseRationalPauliCoordinate A (0, 0)).foldl (· + ·) 0
      roundNearestDyadicRat bits (ε ^ 2 * (siteShift + edgeShift) - referenceUnitShiftRat m p) = O.2 := by
    dsimp only
    rw [hshift_eq]
    rfl
  refine ⟨by simp [res, compilePartIIList, m], ?_, ?_, ?_⟩
  · intro q
    have hq_mod : (⟨q.val % referenceChainLength m, Nat.mod_lt _ (by unfold referenceChainLength; omega)⟩ :
        Fin (referenceChainLength m)) = q := by
      ext; exact Nat.mod_eq_of_lt q.isLt
    have hax (ax : PauliAxis) :
        let Jrot := J.map (rotateBond R)
        let Krot := h.map (rotateSiteBg R)
        let u := h.map fun f => f.2.2
        let cals := Jrot.map fun je => responseRationalCalibration p (referenceRationalChartTarget je)
        let fSite := Krot.map fun ki =>
          referenceRationalFieldSolve W (fun ax => responseTargetRat * referenceRationalPauli ax ki)
        let fLeft := cals.map fun cal =>
          let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
          referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (referencePauliChartIndex ax, 0))
        let fRight := cals.map fun cal =>
          let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
          referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (0, referencePauliChartIndex ax))
        roundNearestDyadicRat bits (referenceFixedSpinSignRat q.val ax *
          (referenceUnitFieldRat m q ax + ε * driveAtSite cals q.val ax +
            ε ^ 2 * controlsAtSite fSite fLeft fRight u (referenceLongitudinalStrengthRat p) m q.val ax)) =
        O.1.field q ax := by
      dsimp only
      rw [driveAtSite_exact _ (by simp [hJ_len]) q ax, controlsAtSite_exact _ _ _ _ _ q ax]
      have hdr : referenceMediatorDriveRat (fun e : Fin m =>
          responseRationalComplexCoordinates (((J.map (rotateBond R)).map fun je =>
            responseRationalCalibration p (referenceRationalChartTarget je)).getD e.val 0)) q ax =
          (referenceRationalProgram p (referenceRotatedInteractionsRat H.withoutLongitudinal R)
            (referenceRotatedLocalTermsRat H.withoutLongitudinal R)).drive q ax := by
        unfold referenceRationalProgram; dsimp only
        congr 1; funext e; rw [hcals_get e]
      have hct : referenceCoreControlsRat (fun i : Fin (m + 1) =>
          ((h.map (rotateSiteBg R)).map fun ki =>
            referenceRationalFieldSolve W (fun ax => responseTargetRat * referenceRationalPauli ax ki)).getD i.val 0)
          (fun e : Fin m =>
            (((J.map (rotateBond R)).map fun je => responseRationalCalibration p (referenceRationalChartTarget je)).map fun cal =>
              let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
              referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (referencePauliChartIndex ax, 0))).getD e.val 0)
          (fun e : Fin m =>
            (((J.map (rotateBond R)).map fun je => responseRationalCalibration p (referenceRationalChartTarget je)).map fun cal =>
              let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
              referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (0, referencePauliChartIndex ax))).getD e.val 0) q ax +
          referenceLongitudinalCoefficientsRat (fun i : Fin (m + 1) =>
            referenceLongitudinalStrengthRat p * (h.map fun f => f.2.2).getD i.val 0) q ax =
          (referenceRationalProgram_addLongitudinal p
            (referenceRationalProgram p (referenceRotatedInteractionsRat H.withoutLongitudinal R)
              (referenceRotatedLocalTermsRat H.withoutLongitudinal R))
            (fun i => H.field i .Z)).controls q ax := by
        unfold referenceRationalProgram_addLongitudinal referenceRationalProgram
        dsimp only [Pi.add_apply]
        congr 1
        · congr 1
          · funext i; exact hfSite_get i
          · funext e; exact hfLeft_get e
          · funext e; exact hfRight_get e
        · congr 1; funext i; rw [hu_get i]
      rw [hdr, hct]
      rfl
    unfold res compilePartIIList
    dsimp only [m, δ, d, pRot, R, bits, p, ε, W, G]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]
    rw [hq_mod]
    exact Prod.ext (hax .X) (Prod.ext (hax .Y) (hax .Z))
  · unfold res compilePartIIList
    dsimp only [m, δ, d, pRot, R, bits, p, ε, W, G, T]
    rw [hω_eq]
  · unfold res compilePartIIList
    dsimp only [m, δ, d, pRot, R, bits, p, ε, W, G, T]
    rw [hω_eq]

private lemma compilePartIIList_exact_of_cast (qp : PartIILongitudinalParameters)
    (J h : List (ℚ × ℚ × ℚ)) (a b : ℚ) {m : ℕ}
    (H : RationalXYZChain (m + 1)) (hJlen : J.length + 1 = h.length)
    (hHlen : h.length = m + 1) (hH : (listToRationalXYZ J h).cast hHlen = H) :
    let O := partIICompileXYZLongitudinal qp.chart qp.rotationBound qp.rotationMinimum qp.scale
      (b - a) qp.coefficientBound qp.coefficientMinimum H.withoutLongitudinal (fun i => H.field i .Z)
    let T := partIICompileThresholds m (qp.scale / 2) O.2 a b
    let res := compilePartIIList qp J h a b
    res.1.length = referenceChainLength m ∧
    (∀ (q : Fin (referenceChainLength m)),
      res.1.getD q.val (0, 0, 0) = (O.1.field q .X, O.1.field q .Y, O.1.field q .Z)) ∧
    res.2.1 = T.1 ∧ res.2.2 = T.2 := by
  have hn : 0 < h.length := by omega
  have aux : ∀ (m' : ℕ) (hm' : h.length = m' + 1) (H' : RationalXYZChain (m' + 1)),
      (listToRationalXYZ J h).cast hm' = H' →
      let O := partIICompileXYZLongitudinal qp.chart qp.rotationBound qp.rotationMinimum qp.scale
        (b - a) qp.coefficientBound qp.coefficientMinimum H'.withoutLongitudinal (fun i => H'.field i .Z)
      let T := partIICompileThresholds m' (qp.scale / 2) O.2 a b
      let res := compilePartIIList qp J h a b
      res.1.length = referenceChainLength m' ∧
      (∀ (q : Fin (referenceChainLength m')),
        res.1.getD q.val (0, 0, 0) = (O.1.field q .X, O.1.field q .Y, O.1.field q .Z)) ∧
      res.2.1 = T.1 ∧ res.2.2 = T.2 := by
    intro m' hm' H' hH'
    have heq : m' = h.length - 1 := by omega
    subst heq
    subst hH'
    exact compilePartIIList_exact qp J h a b hn hJlen
  exact aux m hHlen H hH

/-! ## Section 3: `compilePartIIList` is `ComputableInPolyTime` -/

private lemma ratSumList_polytime :
    ComputableInPolyTime (fun l : List ℚ => l.foldl (· + ·) 0) (encList encRat) encRat := by
  -- Use `foldl_of_bounded_growth`? Careful: `length(a + b) ≤ 3*(len a + len b)` multiplies by 3!
  -- Better: exact common-denominator sum via `List.foldl` on `(ℤ × ℕ)`?
  -- Even simpler: keep `(num, den) : ℤ × ℕ` where `den` is the product of denominators —
  -- `(a.1 * b.den + b.num * a.2, a.2 * b.den)` grows ADDITIVELY in bit-length by `len(b)` per element!!
  let step (acc : ℤ × ℕ) (q : ℚ) : ℤ × ℕ :=
    (acc.1 * (q.den : ℤ) + q.num * (acc.2 : ℤ), acc.2 * q.den)
  have hstep : ComputableInPolyTime (fun p : (ℤ × ℕ) × ℚ => step p.1 p.2)
      (encPair (encPair encIntBin encNat) encRat) (encPair encIntBin encNat) := by
    have ha1 := (ComputableInPolyTime.fst (encPair encIntBin encNat) encRat).fst'
    have ha2 := (ComputableInPolyTime.fst (encPair encIntBin encNat) encRat).snd'
    have hq := ComputableInPolyTime.snd (encPair encIntBin encNat) encRat
    have hnum := ComputableInPolyTime.rat_num.comp hq
    have hden := ComputableInPolyTime.rat_den.comp hq
    have hdenZ := ComputableInPolyTime.intBin_natCast.comp hden
    have ha2Z := ComputableInPolyTime.intBin_natCast.comp ha2
    exact (ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_mul' ha1 hdenZ)
      (ComputableInPolyTime.intBin_mul' hnum ha2Z)).prod
      (ComputableInPolyTime.binary_mul' ha2 hden)
  have hfold_val : ∀ (l : List ℚ) (init : ℤ × ℕ), 0 < init.2 →
      let r := l.foldl step init
      0 < r.2 ∧ (r.1 : ℚ) / (r.2 : ℚ) = (init.1 : ℚ) / (init.2 : ℚ) + l.sum := by
    intro l
    induction l with
    | nil => intro init h0; simp [h0]
    | cons q l ih =>
      intro init h0
      simp only [List.foldl_cons, List.sum_cons]
      have hpos : 0 < init.2 * q.den := Nat.mul_pos h0 q.den_pos
      obtain ⟨h1, h2⟩ := ih (step init q) hpos
      refine ⟨h1, ?_⟩
      rw [h2]
      have hstep_eq : ((step init q).1 : ℚ) / ((step init q).2 : ℚ) =
          (init.1 : ℚ) / (init.2 : ℚ) + q := by
        dsimp [step]
        have hi : (init.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h0.ne'
        have hq' : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
        conv_rhs => rw [← Rat.num_div_den q]
        push_cast; field_simp [hi, hq']
      rw [hstep_eq]; ring
  have hfold_size : ∀ (l : List ℚ),
      let r := l.foldl step (0, 1)
      r.2 ≤ 2 ^ (encList encRat l).length ∧
      r.1.natAbs ≤ l.length * 2 ^ (encList encRat l).length := by
    intro l
    induction l using List.reverseRecOn with
    | nil => simp
    | append_singleton l q ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
      have hlen : (encList encRat (l ++ [q])).length =
          (encList encRat l).length + (2 * (encRat q).length + 1) := by
        simp [length_encList]; ring
      set r := l.foldl step (0, 1)
      obtain ⟨hden_r, hnum_r⟩ := ih
      have hq_den : q.den < 2 ^ (encRat q).length := den_lt_two_pow_length_encRat q
      have hq_num : q.num.natAbs < 2 ^ (encRat q).length := natAbs_num_lt_two_pow_length_encRat q
      dsimp only [step]
      refine ⟨?_, ?_⟩
      · calc r.2 * q.den ≤ 2 ^ (encList encRat l).length * 2 ^ (encRat q).length :=
              Nat.mul_le_mul hden_r hq_den.le
          _ = 2 ^ ((encList encRat l).length + (encRat q).length) := by rw [← pow_add]
          _ ≤ 2 ^ (encList encRat (l ++ [q])).length :=
              Nat.pow_le_pow_right (by decide) (by omega)
      · have h1 := Int.natAbs_add_le (r.1 * (q.den : ℤ)) (q.num * (r.2 : ℤ))
        simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
        have hterm1 : r.1.natAbs * q.den ≤ l.length * 2 ^ (encList encRat (l ++ [q])).length := by
          calc r.1.natAbs * q.den ≤ (l.length * 2 ^ (encList encRat l).length) * 2 ^ (encRat q).length :=
                Nat.mul_le_mul hnum_r hq_den.le
            _ = l.length * 2 ^ ((encList encRat l).length + (encRat q).length) := by rw [mul_assoc, ← pow_add]
            _ ≤ l.length * 2 ^ (encList encRat (l ++ [q])).length :=
                Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
        have hterm2 : q.num.natAbs * r.2 ≤ 2 ^ (encList encRat (l ++ [q])).length := by
          calc q.num.natAbs * r.2 ≤ 2 ^ (encRat q).length * 2 ^ (encList encRat l).length :=
                Nat.mul_le_mul hq_num.le hden_r
            _ = 2 ^ ((encList encRat l).length + (encRat q).length) := by rw [← pow_add, add_comm]
            _ ≤ 2 ^ (encList encRat (l ++ [q])).length :=
                Nat.pow_le_pow_right (by decide) (by omega)
        have hmul : (l.length + 1) * 2 ^ (encList encRat (l ++ [q])).length =
            l.length * 2 ^ (encList encRat (l ++ [q])).length + 2 ^ (encList encRat (l ++ [q])).length := by ring
        omega
  have hfold_poly : ComputableInPolyTime (fun l : List ℚ => l.foldl step (0, 1))
      (encList encRat) (encPair encIntBin encNat) := by
    refine ComputableInPolyTime.foldl' (ComputableInPolyTime.id' (encIn := encList encRat))
      (ComputableInPolyTime.const ((0 : ℤ), (1 : ℕ))) hstep
      (B := fun l => 6 * (encList encRat l).length + 20)
      (PolyBounded.of_forall_le 20 1 fun l => by simp only [pow_one]; omega) ?_
    intro l i hi
    obtain ⟨hden, hnum⟩ := hfold_size (l.take i)
    have htake_len : (encList encRat (l.take i)).length ≤ (encList encRat l).length := by
      have hlen_app (l₁ l₂ : List ℚ) :
          (encList encRat (l₁ ++ l₂)).length = (encList encRat l₁).length + (encList encRat l₂).length := by
        simp [length_encList, List.map_append, List.sum_append]
      have h1 : l = l.take i ++ l.drop i := (List.take_append_drop i l).symm
      conv_rhs => rw [h1, hlen_app]
      omega
    have hlt_len : (l.take i).length ≤ (encList encRat l).length := by
      have : (l.take i).length ≤ (encList encRat (l.take i)).length := by
        rw [length_encList]
        induction (l.take i) with
        | nil => simp
        | cons _ _ ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
      exact this.trans htake_len
    have hden_sz : ((l.take i).foldl step (0, 1)).2.size ≤ (encList encRat l).length + 1 :=
      Nat.size_le.mpr (hden.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
    have hnum_lt : ((l.take i).foldl step (0, 1)).1.natAbs < 2 ^ (2 * (encList encRat l).length + 1) := by
      have hli : (l.take i).length < 2 ^ (encList encRat l).length :=
        hlt_len.trans_lt Nat.lt_two_pow_self
      calc ((l.take i).foldl step (0, 1)).1.natAbs
          ≤ (l.take i).length * 2 ^ (encList encRat (l.take i)).length := hnum
        _ ≤ (l.take i).length * 2 ^ (encList encRat l).length :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) htake_len)
        _ < 2 ^ (encList encRat l).length * 2 ^ (encList encRat l).length :=
            Nat.mul_lt_mul_of_pos_right hli (by positivity)
        _ = 2 ^ (2 * (encList encRat l).length) := by rw [← pow_add]; congr 1; ring
        _ < 2 ^ (2 * (encList encRat l).length + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
    have hnum_sz : ((l.take i).foldl step (0, 1)).1.natAbs.size ≤ 2 * (encList encRat l).length + 1 :=
      Nat.size_le.mpr hnum_lt
    simp only [length_encPair, length_encIntBin, encNat_apply, Nat.size_eq_bits_len]
    omega
  have hdiv : ComputableInPolyTime (fun l : List ℚ =>
      let r := l.foldl step (0, 1)
      Rat.divInt r.1 (r.2 : ℤ)) (encList encRat) encRat :=
    ComputableInPolyTime.rat_divInt' (hfold_poly.fst')
      (ComputableInPolyTime.intBin_natCast.comp hfold_poly.snd')
  refine hdiv.of_enc_eq fun l => congrArg encRat ?_
  rw [foldl_rat_add_eq_sum]
  obtain ⟨_, hval⟩ := hfold_val l (0, 1) (by decide)
  rw [Rat.divInt_eq_div]
  simpa using hval.symm

private lemma compilePartII_rotBond_polytime :
    ComputableInPolyTime
      (fun q : Matrix (Fin 2) (Fin 2) GaussianRat × (ℚ × ℚ × ℚ) => rotateBond q.1 q.2)
      (encPair (encFinMat 2 2 encGaussianRat) encRatTriple) (encFinFun 9 encRat) := by
  let E1 := encPair (encFinMat 2 2 encGaussianRat) encRatTriple
  have hU := ComputableInPolyTime.fst (encFinMat 2 2 encGaussianRat) encRatTriple
  have hc := ComputableInPolyTime.snd (encFinMat 2 2 encGaussianRat) encRatTriple
  have hrotP (a b : PauliAxis) : ComputableInPolyTime
      (fun q : Matrix (Fin 2) (Fin 2) GaussianRat × (ℚ × ℚ × ℚ) => rationalPauliRotation q.1 a b) E1 encRat := by
    have hmul1 (i j : Fin 2) : ComputableInPolyTime
        (fun q : Matrix (Fin 2) (Fin 2) GaussianRat × (ℚ × ℚ × ℚ) =>
          (q.1 * gaussianRatPauli b) i j) E1 encGaussianRat :=
      finSum_gaussianRat_polytime fun l => gaussianRat_mul'
        ((encFinMat_apply_polytime encGaussianRat i l 0).comp hU)
        (ComputableInPolyTime.const (gaussianRatPauli b l j))
    have hmul2 (i j : Fin 2) : ComputableInPolyTime
        (fun q : Matrix (Fin 2) (Fin 2) GaussianRat × (ℚ × ℚ × ℚ) =>
          (q.1 * gaussianRatPauli b * q.1ᴴ) i j) E1 encGaussianRat :=
      finSum_gaussianRat_polytime fun l => gaussianRat_mul' (hmul1 i l)
        (gaussianRat_star_polytime.comp ((encFinMat_apply_polytime encGaussianRat j l 0).comp hU))
    have hdiag (i : Fin 2) : ComputableInPolyTime
        (fun q : Matrix (Fin 2) (Fin 2) GaussianRat × (ℚ × ℚ × ℚ) =>
          ((gaussianRatPauli a * (q.1 * gaussianRatPauli b * q.1ᴴ)) i i).re) E1 encRat :=
      gaussianRat_re_polytime.comp (finSum_gaussianRat_polytime fun l =>
        gaussianRat_mul' (ComputableInPolyTime.const (gaussianRatPauli a i l)) (hmul2 l i))
    exact (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_add' (hdiag 0) (hdiag 1))
      (ComputableInPolyTime.const (2 : ℚ))).of_enc_eq fun q => congrArg encRat (by
        simp [rationalPauliRotation, Matrix.trace, Matrix.diag, Fin.sum_univ_two])
  have hex (k : PauliAxis) : ComputableInPolyTime
      (fun q : Matrix (Fin 2) (Fin 2) GaussianRat × (ℚ × ℚ × ℚ) =>
        match k with | .X => q.2.1 | .Y => q.2.2.1 | .Z => q.2.2.2) E1 encRat := by
    cases k
    · exact hc.fst'
    · exact hc.snd'.fst'
    · exact hc.snd'.snd'
  apply encFinFun_ofFn_polytime; intro r
  rcases hr : responseAxisPairEquiv.symm r with ⟨ax, bx⟩
  have hterm (k : PauliAxis) := ComputableInPolyTime.rat_mul'
    (ComputableInPolyTime.rat_mul' (hex k) (hrotP ax k)) (hrotP bx k)
  have hsum := ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_add' (hterm .X) (hterm .Y)) (hterm .Z)
  have hclamp := rat_max_polytime.comp ((ComputableInPolyTime.const (-1 : ℚ)).prod
    (rat_min_polytime.comp ((ComputableInPolyTime.const (1 : ℚ)).prod hsum)))
  exact hclamp.of_enc_eq fun q => congrArg encRat (by
    unfold rotateBond; rw [hr]; dsimp only
    congr 2
    change (∑ k ∈ ({PauliAxis.X, PauliAxis.Y, PauliAxis.Z} : Finset PauliAxis),
      ((match k with | .X => q.2.1 | .Y => q.2.2.1 | .Z => q.2.2.2) *
        rationalPauliRotation q.1 ax k * rationalPauliRotation q.1 bx k)) = _
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only; ring)

private lemma compilePartII_rotSite_polytime :
    ComputableInPolyTime
      (fun q : Matrix (Fin 2) (Fin 2) GaussianRat × (ℚ × ℚ × ℚ) => rotateSiteBg q.1 q.2)
      (encPair (encFinMat 2 2 encGaussianRat) encRatTriple) (encFinMat 2 2 encGaussianRat) := by
  let E1 := encPair (encFinMat 2 2 encGaussianRat) encRatTriple
  have hU := ComputableInPolyTime.fst (encFinMat 2 2 encGaussianRat) encRatTriple
  have hf := ComputableInPolyTime.snd (encFinMat 2 2 encGaussianRat) encRatTriple
  have hloc (i j : Fin 2) : ComputableInPolyTime
      (fun q : Matrix (Fin 2) (Fin 2) GaussianRat × (ℚ × ℚ × ℚ) =>
        (gaussianRatScale q.2.1 1 • gaussianRatPauli .X + gaussianRatScale q.2.2.1 1 • gaussianRatPauli .Y) i j)
      E1 encGaussianRat :=
    (gaussianRat_add'
      (gaussianRatScale' hf.fst' (ComputableInPolyTime.const (gaussianRatPauli .X i j)))
      (gaussianRatScale' hf.snd'.fst' (ComputableInPolyTime.const (gaussianRatPauli .Y i j)))).of_enc_eq
      fun q => congrArg encGaussianRat (by
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        ext <;> simp [gaussianRatScale, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
          show QuadraticAlgebra.re (1 : GaussianRat) = 1 from rfl,
          show QuadraticAlgebra.im (1 : GaussianRat) = 0 from rfl])
  have hmul1 (i j : Fin 2) : ComputableInPolyTime
      (fun q : Matrix (Fin 2) (Fin 2) GaussianRat × (ℚ × ℚ × ℚ) =>
        (q.1 * (gaussianRatScale q.2.1 1 • gaussianRatPauli .X + gaussianRatScale q.2.2.1 1 • gaussianRatPauli .Y)) i j)
      E1 encGaussianRat :=
    finSum_gaussianRat_polytime fun l => gaussianRat_mul'
      ((encFinMat_apply_polytime encGaussianRat i l 0).comp hU) (hloc l j)
  apply encFinMat_of_polytime; intro i j
  exact finSum_gaussianRat_polytime fun l => gaussianRat_mul' (hmul1 i l)
    (gaussianRat_star_polytime.comp ((encFinMat_apply_polytime encGaussianRat j l 0).comp hU))

private lemma compilePartII_fSiteStep_polytime :
    ComputableInPolyTime
      (fun q : Matrix (Fin 8) (Fin 2) GaussianRat × Matrix (Fin 2) (Fin 2) GaussianRat =>
        referenceRationalFieldSolve q.1 (fun ax => responseTargetRat * referenceRationalPauli ax q.2))
      (encPair (encFinMat 8 2 encGaussianRat) (encFinMat 2 2 encGaussianRat)) (encAxisFun encRat) := by
  let E1 := encPair (encFinMat 8 2 encGaussianRat) (encFinMat 2 2 encGaussianRat)
  have hK1 := ComputableInPolyTime.snd (encFinMat 8 2 encGaussianRat) (encFinMat 2 2 encGaussianRat)
  have hpauli (ax : PauliAxis) : ComputableInPolyTime
      (fun q : Matrix (Fin 8) (Fin 2) GaussianRat × Matrix (Fin 2) (Fin 2) GaussianRat =>
        responseTargetRat * referenceRationalPauli ax q.2) E1 encRat := by
    have hdiag (i : Fin 2) : ComputableInPolyTime
        (fun q : Matrix (Fin 8) (Fin 2) GaussianRat × Matrix (Fin 2) (Fin 2) GaussianRat =>
          ((gaussianRatPauli ax * q.2) i i).re) E1 encRat :=
      gaussianRat_re_polytime.comp (finSum_gaussianRat_polytime fun l =>
        gaussianRat_mul' (ComputableInPolyTime.const (gaussianRatPauli ax i l))
          ((encFinMat_apply_polytime encGaussianRat l i 0).comp hK1))
    exact (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const responseTargetRat)
      (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_add' (hdiag 0) (hdiag 1))
        (ComputableInPolyTime.const (2 : ℚ)))).of_enc_eq fun q => congrArg encRat (by
          simp [referenceRationalPauli, Matrix.trace, Matrix.diag, Fin.sum_univ_two])
  have hk_vec : ComputableInPolyTime
      (fun q : Matrix (Fin 8) (Fin 2) GaussianRat × Matrix (Fin 2) (Fin 2) GaussianRat =>
        fun ax => responseTargetRat * referenceRationalPauli ax q.2) E1 (encAxisFun encRat) :=
    ((hpauli .X).prod ((hpauli .Y).prod (hpauli .Z))).of_enc_eq fun _ =>
      congrArg (encPair encRat (encPair encRat encRat)) rfl
  exact (referenceRationalFieldSolve_polytime.comp
    ((ComputableInPolyTime.fst (encFinMat 8 2 encGaussianRat) (encFinMat 2 2 encGaussianRat)).prod hk_vec)).of_enc_eq
    fun _ => congrArg (encAxisFun encRat) rfl

private lemma compilePartII_fBypStep_polytime (coord : PauliAxis → ResponsePauliPair) :
    ComputableInPolyTime
      (fun q : (Matrix (Fin 8) (Fin 2) GaussianRat × Matrix (Fin 24) (Fin 24) GaussianRat) × (Fin 12 → ℚ) =>
        let A := responseRationalSecondOrder q.1.2 (responseRationalComplexCoordinates q.2)
        referenceRationalFieldSolve q.1.1 (fun ax => -responseRationalPauliCoordinate A (coord ax)))
      (encPair (encPair (encFinMat 8 2 encGaussianRat) (encFinMat 24 24 encGaussianRat)) (encFinFun 12 encRat))
      (encAxisFun encRat) := by
  let E1 := encPair (encPair (encFinMat 8 2 encGaussianRat) (encFinMat 24 24 encGaussianRat)) (encFinFun 12 encRat)
  have hW1 := (ComputableInPolyTime.fst (encPair (encFinMat 8 2 encGaussianRat) (encFinMat 24 24 encGaussianRat)) (encFinFun 12 encRat)).fst'
  have hG1 := (ComputableInPolyTime.fst (encPair (encFinMat 8 2 encGaussianRat) (encFinMat 24 24 encGaussianRat)) (encFinFun 12 encRat)).snd'
  have hC1 := ComputableInPolyTime.snd (encPair (encFinMat 8 2 encGaussianRat) (encFinMat 24 24 encGaussianRat)) (encFinFun 12 encRat)
  have hA := responseRationalSecondOrder_polytime.comp (hG1.prod hC1)
  have hcomp (ax : PauliAxis) := ComputableInPolyTime.rat_neg.comp
    ((responseRationalPauliCoordinate_polytime (coord ax)).comp hA)
  have hk_vec : ComputableInPolyTime
      (fun q : (Matrix (Fin 8) (Fin 2) GaussianRat × Matrix (Fin 24) (Fin 24) GaussianRat) × (Fin 12 → ℚ) =>
        fun ax => -responseRationalPauliCoordinate
          (responseRationalSecondOrder q.1.2 (responseRationalComplexCoordinates q.2)) (coord ax))
      E1 (encAxisFun encRat) :=
    ((hcomp .X).prod ((hcomp .Y).prod (hcomp .Z))).of_enc_eq fun _ =>
      congrArg (encPair encRat (encPair encRat encRat)) rfl
  exact (referenceRationalFieldSolve_polytime.comp (hW1.prod hk_vec)).of_enc_eq
    fun _ => congrArg (encAxisFun encRat) rfl

private abbrev encPartIIFieldParams :=
  encPair (encPair encUnary (encPair encUnary encRat))
    (encPair (encList (encFinFun 12 encRat))
      (encPair (encList (encAxisFun encRat))
        (encPair (encList (encAxisFun encRat))
          (encPair (encList (encAxisFun encRat)) (encPair (encList encRat) encRat)))))

private lemma compilePartII_siteStep_polytime :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℚ) × List (Fin 12 → ℚ) × List (PauliAxis → ℚ) × List (PauliAxis → ℚ) ×
          List (PauliAxis → ℚ) × List ℚ × ℚ) × ℕ =>
        let m := q.1.1.1
        let bits := q.1.1.2.1
        let ε := q.1.1.2.2
        let cals := q.1.2.1
        let fSite := q.1.2.2.1
        let fLeft := q.1.2.2.2.1
        let fRight := q.1.2.2.2.2.1
        let u := q.1.2.2.2.2.2.1
        let longStr := q.1.2.2.2.2.2.2
        let qv := q.2
        let mkAxis (ax : PauliAxis) : ℚ :=
          let qF : Fin (referenceChainLength m) := ⟨qv % referenceChainLength m, Nat.mod_lt _ (by unfold referenceChainLength; omega)⟩
          let dr := driveAtSite cals qv ax
          let ct := controlsAtSite fSite fLeft fRight u longStr m qv ax
          roundNearestDyadicRat bits (referenceFixedSpinSignRat qv ax * (referenceUnitFieldRat m qF ax + ε * dr + ε ^ 2 * ct))
        (mkAxis .X, mkAxis .Y, mkAxis .Z))
      (encPair encPartIIFieldParams encUnary) encRatTriple := by
  let E1 := encPair encPartIIFieldParams encUnary
  have hm1 := (ComputableInPolyTime.fst encPartIIFieldParams encUnary).fst'.fst'
  have hb1 := (ComputableInPolyTime.fst encPartIIFieldParams encUnary).fst'.snd'.fst'
  have hε1 := (ComputableInPolyTime.fst encPartIIFieldParams encUnary).fst'.snd'.snd'
  have hC1 := (ComputableInPolyTime.fst encPartIIFieldParams encUnary).snd'.fst'
  have hFS := (ComputableInPolyTime.fst encPartIIFieldParams encUnary).snd'.snd'.fst'
  have hFL := (ComputableInPolyTime.fst encPartIIFieldParams encUnary).snd'.snd'.snd'.fst'
  have hFR := (ComputableInPolyTime.fst encPartIIFieldParams encUnary).snd'.snd'.snd'.snd'.fst'
  have hu1 := (ComputableInPolyTime.fst encPartIIFieldParams encUnary).snd'.snd'.snd'.snd'.snd'.fst'
  have hls := (ComputableInPolyTime.fst encPartIIFieldParams encUnary).snd'.snd'.snd'.snd'.snd'.snd'
  have hq1 := ComputableInPolyTime.snd encPartIIFieldParams encUnary
  have hc1 : ComputableInPolyTime (fun q => q.2 / 13) E1 encUnary :=
    (ComputableInPolyTime.unary_div_const 13).comp hq1
  have hr1 : ComputableInPolyTime (fun q => q.2 % 13) E1 encUnary :=
    ComputableInPolyTime.unary_mod' hq1 (ComputableInPolyTime.const 13)
  have hqmod : ComputableInPolyTime (fun q => q.2 % referenceChainLength q.1.1.1) E1 encUnary := by
    have hN : ComputableInPolyTime (fun q => referenceChainLength q.1.1.1) E1 encUnary := by
      unfold referenceChainLength; fun_prop
    exact ComputableInPolyTime.unary_mod' hq1 hN
  have hqmod_r : ComputableInPolyTime (fun q => q.2 % referenceChainLength q.1.1.1 % 13) E1 encUnary :=
    ComputableInPolyTime.unary_mod' hqmod (ComputableInPolyTime.const 13)
  have hqmod_c : ComputableInPolyTime (fun q => q.2 % referenceChainLength q.1.1.1 / 13) E1 encUnary :=
    (ComputableInPolyTime.unary_div_const 13).comp hqmod
  have hmkAxis (ax : PauliAxis) : ComputableInPolyTime
      (fun q : ((ℕ × ℕ × ℚ) × List (Fin 12 → ℚ) × List (PauliAxis → ℚ) × List (PauliAxis → ℚ) ×
          List (PauliAxis → ℚ) × List ℚ × ℚ) × ℕ =>
        let m := q.1.1.1
        let bits := q.1.1.2.1
        let ε := q.1.1.2.2
        let qF : Fin (referenceChainLength m) := ⟨q.2 % referenceChainLength m, Nat.mod_lt _ (by unfold referenceChainLength; omega)⟩
        let dr := driveAtSite q.1.2.1 q.2 ax
        let ct := controlsAtSite q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2.1 q.1.2.2.2.2.2.1 q.1.2.2.2.2.2.2 m q.2 ax
        roundNearestDyadicRat bits (referenceFixedSpinSignRat q.2 ax * (referenceUnitFieldRat m qF ax + ε * dr + ε ^ 2 * ct)))
      E1 encRat := by
    have hsign : ComputableInPolyTime (fun q => referenceFixedSpinSignRat q.2 ax) E1 encRat := by
      have hbit : ComputableInPolyTime (fun q => fixedGaugeBit q.2) E1 encUnary := by
        unfold fixedGaugeBit
        have h1 : ComputableInPolyTime (fun q => if q.2 % 13 = 1 then 1 else 0) E1 encUnary :=
          (ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hr1 (ComputableInPolyTime.const 1))
            (ComputableInPolyTime.const (encOut := encUnary) (1 : ℕ))
            (ComputableInPolyTime.const (encOut := encUnary) (0 : ℕ))).of_enc_eq
            fun _ => congrArg encUnary (by simp)
        exact (ComputableInPolyTime.unary_mod'
          (ComputableInPolyTime.unary_add' hc1 h1) (ComputableInPolyTime.const 2)).of_enc_eq
          fun _ => congrArg encUnary rfl
      by_cases haxZ : ax = .Z
      · subst haxZ
        exact (ComputableInPolyTime.const (1 : ℚ)).of_enc_eq fun q => congrArg encRat (by
          simp [referenceFixedSpinSignRat])
      · exact (ComputableInPolyTime.ite'
          (ComputableInPolyTime.decide_eq' hbit (ComputableInPolyTime.const 1))
          (ComputableInPolyTime.const (-1 : ℚ)) (ComputableInPolyTime.const (1 : ℚ))).of_enc_eq
          fun q => congrArg encRat (by simp [referenceFixedSpinSignRat, haxZ])
    have hunit : ComputableInPolyTime
        (fun q => referenceUnitFieldRat q.1.1.1
          ⟨q.2 % referenceChainLength q.1.1.1, Nat.mod_lt _ (by unfold referenceChainLength; omega)⟩ ax)
        E1 encRat := by
      have hcpos := ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hqmod_c
      have hcm := ComputableInPolyTime.unary_lt' hqmod_c hm1
      have hreq (k : ℕ) := ComputableInPolyTime.decide_eq' hqmod_r (ComputableInPolyTime.const k)
      let interiorVal (k : ℕ) : ℚ :=
        if hk : k < 10 then referenceInteriorFieldRat ⟨k, hk⟩ ax else 0
      have h0 : ComputableInPolyTime
          (fun q => if (decide (0 < q.2 % referenceChainLength q.1.1.1 / 13) && decide (ax = .X)) = true then (0 : ℚ) else 1)
          E1 encRat :=
        ComputableInPolyTime.ite'
          (ComputableInPolyTime.bool_and.comp (hcpos.prod (ComputableInPolyTime.const (decide (ax = .X)))))
          (ComputableInPolyTime.const (encOut := encRat) (0 : ℚ))
          (ComputableInPolyTime.const (encOut := encRat) (1 : ℚ))
      have h2 : ComputableInPolyTime
          (fun q => if (decide (q.2 % referenceChainLength q.1.1.1 / 13 < q.1.1.1) && decide (ax = .Z)) = true then (0 : ℚ) else -1)
          E1 encRat :=
        ComputableInPolyTime.ite'
          (ComputableInPolyTime.bool_and.comp (hcm.prod (ComputableInPolyTime.const (decide (ax = .Z)))))
          (ComputableInPolyTime.const (encOut := encRat) (0 : ℚ))
          (ComputableInPolyTime.const (encOut := encRat) (-1 : ℚ))
      have hite :=
        ComputableInPolyTime.ite' (hreq 0) h0
        (ComputableInPolyTime.ite' (hreq 1) (ComputableInPolyTime.const (0 : ℚ))
        (ComputableInPolyTime.ite' (hreq 2) h2
        (ComputableInPolyTime.ite' (hreq 3) (ComputableInPolyTime.const (if ax = .Z then -1 else 0))
        (ComputableInPolyTime.ite' (hreq 12) (ComputableInPolyTime.const (if ax = .X then -1 else 0))
        (ComputableInPolyTime.ite' (hreq 4) (ComputableInPolyTime.const (interiorVal 1))
        (ComputableInPolyTime.ite' (hreq 5) (ComputableInPolyTime.const (interiorVal 2))
        (ComputableInPolyTime.ite' (hreq 6) (ComputableInPolyTime.const (interiorVal 3))
        (ComputableInPolyTime.ite' (hreq 7) (ComputableInPolyTime.const (interiorVal 4))
        (ComputableInPolyTime.ite' (hreq 8) (ComputableInPolyTime.const (interiorVal 5))
        (ComputableInPolyTime.ite' (hreq 9) (ComputableInPolyTime.const (interiorVal 6))
        (ComputableInPolyTime.ite' (hreq 10) (ComputableInPolyTime.const (interiorVal 7))
          (ComputableInPolyTime.const (interiorVal 8)))))))))))))
      refine hite.of_enc_eq fun q => congrArg encRat ?_
      have hsub : ∀ (m k : ℕ) (hk : k < referenceChainLength m),
          referenceUnitFieldRat m ⟨k, hk⟩ ax =
          if decide (k % 13 = 0) = true then
            if (decide (0 < k / 13) && decide (ax = .X)) = true then 0 else 1
          else if decide (k % 13 = 1) = true then 0
          else if decide (k % 13 = 2) = true then
            if (decide (k / 13 < m) && decide (ax = .Z)) = true then 0 else -1
          else if decide (k % 13 = 3) = true then (if ax = .Z then -1 else 0)
          else if decide (k % 13 = 12) = true then (if ax = .X then -1 else 0)
          else if decide (k % 13 = 4) = true then interiorVal 1
          else if decide (k % 13 = 5) = true then interiorVal 2
          else if decide (k % 13 = 6) = true then interiorVal 3
          else if decide (k % 13 = 7) = true then interiorVal 4
          else if decide (k % 13 = 8) = true then interiorVal 5
          else if decide (k % 13 = 9) = true then interiorVal 6
          else if decide (k % 13 = 10) = true then interiorVal 7
          else interiorVal 8 := by
        intro m k hk
        unfold referenceUnitFieldRat
        dsimp only
        have hlt : k % 13 < 13 := Nat.mod_lt _ (by decide)
        by_cases h0 : k % 13 = 0
        · simp [h0]
        by_cases h1 : k % 13 = 1
        · simp [h1]
        by_cases h2 : k % 13 = 2
        · simp [h2]
        by_cases h3 : k % 13 = 3
        · simp [h3]
        by_cases h12 : k % 13 = 12
        · simp [h12]
        simp only [h0, h1, h2, h3, h12, decide_eq_true_eq, ↓reduceIte, interiorVal, ↓reduceDIte,
          show (1 : ℕ) < 10 by decide, show (2 : ℕ) < 10 by decide,
          show (3 : ℕ) < 10 by decide, show (4 : ℕ) < 10 by decide,
          show (5 : ℕ) < 10 by decide, show (6 : ℕ) < 10 by decide,
          show (7 : ℕ) < 10 by decide, show (8 : ℕ) < 10 by decide]
        split_ifs <;>
          exact congrArg (fun i => referenceInteriorFieldRat i ax) (Fin.ext (by dsimp only; omega))
      exact hsub q.1.1.1 (q.2 % referenceChainLength q.1.1.1)
        (Nat.mod_lt _ (by unfold referenceChainLength; omega))
    have hdr : ComputableInPolyTime (fun q => driveAtSite q.1.2.1 q.2 ax) E1 encRat := by
      have hcal_c := ComputableInPolyTime.listGetDWithInput hC1 hc1 0
      have hr3 := ComputableInPolyTime.unary_lt' hr1 (ComputableInPolyTime.const 3)
      have hrm3 := ComputableInPolyTime.unary_sub' hr1 (ComputableInPolyTime.const 3)
      have hterm (j : Fin 6) : ComputableInPolyTime
          (fun q =>
            if q.2 % 13 - 3 = (responseActiveSite j).val then
              (if ax = responseRealAxis j then (q.1.2.1.getD (q.2 / 13) 0) (Fin.castAdd 6 j) else 0) +
              (if ax = responseImagAxis j then (q.1.2.1.getD (q.2 / 13) 0) (Fin.natAdd 6 j) * responseImagSignRat j else 0)
            else 0) E1 encRat := by
        have ht1 : ComputableInPolyTime
            (fun q => if ax = responseRealAxis j then (q.1.2.1.getD (q.2 / 13) 0) (Fin.castAdd 6 j) else 0) E1 encRat := by
          by_cases h : ax = responseRealAxis j
          · exact ((encFinFun_apply_polytime encRat (Fin.castAdd 6 j) 0).comp hcal_c).of_enc_eq
              fun _ => congrArg encRat (by simp [h])
          · exact (ComputableInPolyTime.const (0 : ℚ)).of_enc_eq
              fun _ => congrArg encRat (by simp [h])
        have ht2 : ComputableInPolyTime
            (fun q => if ax = responseImagAxis j then
              (q.1.2.1.getD (q.2 / 13) 0) (Fin.natAdd 6 j) * responseImagSignRat j else 0) E1 encRat := by
          by_cases h : ax = responseImagAxis j
          · exact (ComputableInPolyTime.rat_mul'
              ((encFinFun_apply_polytime encRat (Fin.natAdd 6 j) 0).comp hcal_c)
              (ComputableInPolyTime.const (responseImagSignRat j))).of_enc_eq
              fun _ => congrArg encRat (by simp [h])
          · exact (ComputableInPolyTime.const (0 : ℚ)).of_enc_eq
              fun _ => congrArg encRat (by simp [h])
        exact (ComputableInPolyTime.ite'
          (ComputableInPolyTime.decide_eq' hrm3 (ComputableInPolyTime.const (responseActiveSite j).val))
          (ComputableInPolyTime.rat_add' ht1 ht2) (ComputableInPolyTime.const (0 : ℚ))).of_enc_eq
          fun _ => congrArg encRat (by simp)
      exact (ComputableInPolyTime.ite' hr3 (ComputableInPolyTime.const (0 : ℚ))
        (finSum_rat_polytime hterm)).of_enc_eq fun _ => congrArg encRat (by unfold driveAtSite; simp)
    have hct : ComputableInPolyTime
        (fun q => controlsAtSite q.1.2.2.1 q.1.2.2.2.1 q.1.2.2.2.2.1 q.1.2.2.2.2.2.1 q.1.2.2.2.2.2.2 q.1.1.1 q.2 ax)
        E1 encRat := by
      have hproj (f : _ → PauliAxis → ℚ) (hf : ComputableInPolyTime f E1 (encAxisFun encRat)) :
          ComputableInPolyTime (fun q => f q ax) E1 encRat := by
        cases ax
        · exact ((ComputableInPolyTime.fst encRat (encPair encRat encRat)).comp
            (hf.of_enc_eq fun _ => congrArg (encPair encRat (encPair encRat encRat)) rfl)).of_enc_eq
            fun _ => congrArg encRat rfl
        · exact ((ComputableInPolyTime.fst encRat encRat).comp
            ((ComputableInPolyTime.snd encRat (encPair encRat encRat)).comp
              (hf.of_enc_eq fun _ => congrArg (encPair encRat (encPair encRat encRat)) rfl))).of_enc_eq
            fun _ => congrArg encRat rfl
        · exact ((ComputableInPolyTime.snd encRat encRat).comp
            ((ComputableInPolyTime.snd encRat (encPair encRat encRat)).comp
              (hf.of_enc_eq fun _ => congrArg (encPair encRat (encPair encRat encRat)) rfl))).of_enc_eq
            fun _ => congrArg encRat rfl
      have hfs := hproj _ (ComputableInPolyTime.listGetDWithInput hFS hc1 0)
      have hfl : ComputableInPolyTime
          (fun q => if q.2 / 13 < q.1.1.1 then (q.1.2.2.2.1.getD (q.2 / 13) 0) ax else 0) E1 encRat :=
        (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' hc1 hm1)
          (hproj _ (ComputableInPolyTime.listGetDWithInput hFL hc1 0)) (ComputableInPolyTime.const (0 : ℚ))).of_enc_eq
          fun _ => congrArg encRat (by simp)
      have hfr : ComputableInPolyTime
          (fun q => if 0 < q.2 / 13 then (q.1.2.2.2.2.1.getD (q.2 / 13 - 1) 0) ax else 0) E1 encRat :=
        (ComputableInPolyTime.ite' (ComputableInPolyTime.unary_lt' (ComputableInPolyTime.const 0) hc1)
          (hproj _ (ComputableInPolyTime.listGetDWithInput hFR
            (ComputableInPolyTime.unary_sub' hc1 (ComputableInPolyTime.const 1)) 0))
          (ComputableInPolyTime.const (0 : ℚ))).of_enc_eq
          fun _ => congrArg encRat (by simp)
      have hbase := ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_add' hfs hfl) hfr
      have hlong := ComputableInPolyTime.rat_mul' hls (ComputableInPolyTime.listGetDWithInput hu1 hc1 0)
      cases hcr : coreControlRight ax
      · have hval : ComputableInPolyTime
            (fun q => (q.1.2.2.1.getD (q.2 / 13) 0) ax +
              (if q.2 / 13 < q.1.1.1 then (q.1.2.2.2.1.getD (q.2 / 13) 0) ax else 0) +
              (if 0 < q.2 / 13 then (q.1.2.2.2.2.1.getD (q.2 / 13 - 1) 0) ax else 0) +
              (if ax = .Z then q.1.2.2.2.2.2.2 * q.1.2.2.2.2.2.1.getD (q.2 / 13) 0 else 0)) E1 encRat := by
          by_cases hZ : ax = .Z
          · exact (ComputableInPolyTime.rat_add' hbase hlong).of_enc_eq fun _ => congrArg encRat (by simp [hZ])
          · exact (ComputableInPolyTime.rat_add' hbase (ComputableInPolyTime.const (0 : ℚ))).of_enc_eq
              fun _ => congrArg encRat (by simp [hZ])
        exact (ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hr1 (ComputableInPolyTime.const 0))
          hval (ComputableInPolyTime.const (0 : ℚ))).of_enc_eq
          fun _ => congrArg encRat (by unfold controlsAtSite; simp [hcr])
      · exact (ComputableInPolyTime.ite' (ComputableInPolyTime.decide_eq' hr1 (ComputableInPolyTime.const 2))
          hbase (ComputableInPolyTime.const (0 : ℚ))).of_enc_eq
          fun _ => congrArg encRat (by unfold controlsAtSite; simp [hcr])
    have hinner := ComputableInPolyTime.rat_mul' hsign
      (ComputableInPolyTime.rat_add'
        (ComputableInPolyTime.rat_add' hunit (ComputableInPolyTime.rat_mul' hε1 hdr))
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' hε1 hε1) hct))
    exact (roundNearestDyadicRat_polytime.comp (hb1.prod hinner)).of_enc_eq fun q =>
      congrArg encRat (by simp [pow_two])
  exact ((hmkAxis .X).prod ((hmkAxis .Y).prod (hmkAxis .Z))).of_enc_eq fun _ => congrArg encRatTriple rfl

private lemma compilePartIIList_polytime (qp : PartIILongitudinalParameters) :
    ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        compilePartIIList qp x.1 x.2.1 x.2.2.1 x.2.2.2)
      (encPair (encList encRatTriple) (encPair (encList encRatTriple) (encPair encRat encRat)))
      (encPair (encList encRatTriple) (encPair encRat encRat)) := by
  let E := encPair (encList encRatTriple) (encPair (encList encRatTriple) (encPair encRat encRat))
  have hJ : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ => x.1) E (encList encRatTriple) :=
    ComputableInPolyTime.fst _ _
  have hH : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ => x.2.1) E (encList encRatTriple) :=
    (ComputableInPolyTime.snd _ _).fst'
  have ha : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ => x.2.2.1) E encRat :=
    (ComputableInPolyTime.snd _ _).snd'.fst'
  have hb : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ => x.2.2.2) E encRat :=
    (ComputableInPolyTime.snd _ _).snd'.snd'
  have hm : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ => x.2.1.length - 1) E encUnary :=
    ComputableInPolyTime.unary_sub' ((ComputableInPolyTime.length_list encRatTriple).comp hH) (ComputableInPolyTime.const 1)
  have hmp1 : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ => x.2.1.length - 1 + 1) E encUnary := by
    fun_prop
  have hmQ : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ => ((x.2.1.length - 1 : ℕ) : ℚ)) E encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hm)
  have hmp1Q : ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ => ((x.2.1.length - 1 : ℕ) : ℚ) + 1) E encRat :=
    ComputableInPolyTime.rat_add' hmQ (ComputableInPolyTime.const (1 : ℚ))
  have hδ := ComputableInPolyTime.rat_sub' hb ha
  have hd := ComputableInPolyTime.rat_div' hδ (ComputableInPolyTime.const (2 : ℚ))
  have htolRot : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        partIILongitudinalBackgroundTol (x.2.2.2 - x.2.2.1) (x.2.1.length - 1) qp.rotationBound) E encRat :=
    (ComputableInPolyTime.rat_div' hδ
      (ComputableInPolyTime.rat_mul'
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (7680 : ℚ)) hmp1Q)
        (ComputableInPolyTime.const ((qp.rotationBound : ℚ) + 1)))).of_enc_eq
      fun _ => congrArg encRat rfl
  have hpRot : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        sufficientDyadicBits qp.rotationMinimum
          (partIILongitudinalBackgroundTol (x.2.2.2 - x.2.2.1) (x.2.1.length - 1) qp.rotationBound)) E encUnary :=
    (sufficientDyadicBits_polytime.comp ((ComputableInPolyTime.const qp.rotationMinimum).prod htolRot)).of_enc_eq
      fun _ => congrArg encUnary rfl
  have hR := (referenceCoreZRotationContractRat_polytime qp.chart qp.rotationBound).comp hpRot
  have hlenQ : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ => (referenceChainLength (x.2.1.length - 1) : ℚ)) E encRat :=
    (ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp
      (by unfold referenceChainLength; fun_prop :
        ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
          referenceChainLength (x.2.1.length - 1)) E encUnary))).of_enc_eq
      fun _ => congrArg encRat rfl
  have hgridTol : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        partIIGridTolerance qp.scale ((x.2.2.2 - x.2.2.1) / 2) (x.2.1.length - 1)) E encRat := by
    have hd3 := ComputableInPolyTime.rat_pow' hd (ComputableInPolyTime.const 3)
    have hm6 := ComputableInPolyTime.rat_pow' hmp1Q (ComputableInPolyTime.const 6)
    have hnum := ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (partIIEnergyScale qp.scale)) hd3
    have hden := ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (48 : ℚ)) hm6) hlenQ
    exact (rat_min_polytime.comp
      ((ComputableInPolyTime.rat_div' hnum hden).prod (ComputableInPolyTime.const ((1 : ℚ) / 64)))).of_enc_eq
      fun _ => congrArg encRat (by unfold partIIGridTolerance; rfl)
  have hbits : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        partIIOutputGrid qp.scale ((x.2.2.2 - x.2.2.1) / 2) (x.2.1.length - 1)) E encUnary :=
    (sufficientDyadicBits_polytime.comp ((ComputableInPolyTime.const 0).prod hgridTol)).of_enc_eq
      fun _ => congrArg encUnary rfl
  have hε : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        partIIProgramScale qp.scale ((x.2.2.2 - x.2.2.1) / 2) (x.2.1.length - 1)) E encRat :=
    (ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_mul'
        (ComputableInPolyTime.const (qp.scale * (1 / 2 ^ 90))) hd)
      (ComputableInPolyTime.rat_pow' hmp1Q (ComputableInPolyTime.const 3))).of_enc_eq
      fun _ => congrArg encRat (by unfold partIIProgramScale; rfl)
  have hcompTol : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        partIIComputationTolerance qp.scale ((x.2.2.2 - x.2.2.1) / 2) (x.2.1.length - 1) qp.coefficientBound) E encRat := by
    have h2b := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const (2 : ℚ)) hbits
    have he2 := ComputableInPolyTime.rat_mul' hε hε
    have hfactor := ComputableInPolyTime.rat_add'
      (ComputableInPolyTime.rat_add' (ComputableInPolyTime.const (1 : ℚ)) (rat_abs_polytime.comp hε))
      he2
    have hden := ComputableInPolyTime.rat_mul'
      (ComputableInPolyTime.rat_mul'
        (ComputableInPolyTime.rat_mul'
          (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (2 : ℚ)) h2b)
          hfactor)
        hmp1Q)
      (ComputableInPolyTime.const ((qp.coefficientBound : ℚ) + 1))
    exact (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (1 : ℚ)) hden).of_enc_eq fun x =>
      congrArg encRat (by simp [partIIComputationTolerance, pow_two])
  have hp : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        partIIComputationBits qp.scale ((x.2.2.2 - x.2.2.1) / 2) (x.2.1.length - 1) qp.coefficientBound qp.coefficientMinimum)
      E encUnary :=
    (sufficientDyadicBits_polytime.comp ((ComputableInPolyTime.const qp.coefficientMinimum).prod hcompTol)).of_enc_eq
      fun _ => congrArg encUnary rfl
  have hW := responseRationalCoreBasis_polytime.comp hp
  have hG := responseSparseRationalGram_polytime.comp hp
  -- Rotate bonds and sites
  have hJrot : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        x.1.map (rotateBond (referenceCoreZRotationContractRat qp.chart qp.rotationBound
          (sufficientDyadicBits qp.rotationMinimum
            (partIILongitudinalBackgroundTol (x.2.2.2 - x.2.2.1) (x.2.1.length - 1) qp.rotationBound)))))
      E (encList (encFinFun 9 encRat)) :=
    (ComputableInPolyTime.mapWith compilePartII_rotBond_polytime hR hJ).of_enc_eq
      fun _ => congrArg (encList (encFinFun 9 encRat)) (List.map_congr_left fun _ _ => rfl)
  have hKrot : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        x.2.1.map (rotateSiteBg (referenceCoreZRotationContractRat qp.chart qp.rotationBound
          (sufficientDyadicBits qp.rotationMinimum
            (partIILongitudinalBackgroundTol (x.2.2.2 - x.2.2.1) (x.2.1.length - 1) qp.rotationBound)))))
      E (encList (encFinMat 2 2 encGaussianRat)) :=
    (ComputableInPolyTime.mapWith compilePartII_rotSite_polytime hR hH).of_enc_eq
      fun _ => congrArg (encList (encFinMat 2 2 encGaussianRat)) (List.map_congr_left fun _ _ => rfl)
  have hu : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ => x.2.1.map fun f => f.2.2) E (encList encRat) :=
    ((ComputableInPolyTime.map ((ComputableInPolyTime.snd encRat (encPair encRat encRat)).snd')).comp hH).of_enc_eq
      fun _ => congrArg (encList encRat) rfl
  -- Calibrations `cals`
  have htarget : ComputableInPolyTime referenceRationalChartTarget (encFinFun 9 encRat) (encFinFun 9 encRat) := by
    apply encFinFun_ofFn_polytime; intro a
    exact ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (-responseTargetRat))
      (encFinFun_apply_polytime encRat a 0)
  have hcalStep : ComputableInPolyTime
      (fun q : ℕ × (Fin 9 → ℚ) => responseRationalCalibration q.1 (referenceRationalChartTarget q.2))
      (encPair encUnary (encFinFun 9 encRat)) (encFinFun 12 encRat) :=
    (responseRationalCalibration_polytime.comp
      ((ComputableInPolyTime.fst encUnary (encFinFun 9 encRat)).prod
        (htarget.comp (ComputableInPolyTime.snd encUnary (encFinFun 9 encRat))))).of_enc_eq
      fun _ => congrArg (encFinFun 12 encRat) rfl
  have hcals := ComputableInPolyTime.mapWith hcalStep hp hJrot
  have hfSite := ComputableInPolyTime.mapWith compilePartII_fSiteStep_polytime hW hKrot
  have hfLeft := ComputableInPolyTime.mapWith
    (compilePartII_fBypStep_polytime fun ax => (referencePauliChartIndex ax, 0)) (hW.prod hG) hcals
  have hfRight := ComputableInPolyTime.mapWith
    (compilePartII_fBypStep_polytime fun ax => (0, referencePauliChartIndex ax)) (hW.prod hG) hcals
  -- Longitudinal strength and shift
  have hlongStr : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        referenceLongitudinalStrengthRat (partIIComputationBits qp.scale ((x.2.2.2 - x.2.2.1) / 2)
          (x.2.1.length - 1) qp.coefficientBound qp.coefficientMinimum)) E encRat :=
    (ComputableInPolyTime.rat_div' (ComputableInPolyTime.const responseTargetRat)
      (referenceCoreZSplittingRat_polytime.comp hp)).of_enc_eq fun _ => congrArg encRat rfl
  have hlongShift : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        referenceLongitudinalShiftRat (partIIComputationBits qp.scale ((x.2.2.2 - x.2.2.1) / 2)
          (x.2.1.length - 1) qp.coefficientBound qp.coefficientMinimum)) E encRat :=
    (ComputableInPolyTime.rat_mul' hlongStr (referenceCoreZScalarRat_polytime.comp hp)).of_enc_eq
      fun _ => congrArg encRat rfl
  -- Site shift sum and edge shift sum
  have hsiteTerms : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        let m := x.2.1.length - 1
        let p := partIIComputationBits qp.scale ((x.2.2.2 - x.2.2.1) / 2) m qp.coefficientBound qp.coefficientMinimum
        let W := responseRationalCoreBasis p
        let R := referenceCoreZRotationContractRat qp.chart qp.rotationBound
          (sufficientDyadicBits qp.rotationMinimum (partIILongitudinalBackgroundTol (x.2.2.2 - x.2.2.1) m qp.rotationBound))
        let Krot := x.2.1.map (rotateSiteBg R)
        let fSite := Krot.map fun ki =>
          referenceRationalFieldSolve W (fun ax => responseTargetRat * referenceRationalPauli ax ki)
        let u := x.2.1.map fun f => f.2.2
        (List.range (m + 1)).map fun i =>
          referenceRationalFieldTrace W (fSite.getD i 0) - responseTargetRat * (Krot.getD i 0).trace.re / 2 +
            referenceLongitudinalShiftRat p * u.getD i 0)
      E (encList encRat) := by
    let P := encPair (encFinMat 8 2 encGaussianRat)
      (encPair (encList (encAxisFun encRat)) (encPair (encList (encFinMat 2 2 encGaussianRat)) (encPair (encList encRat) encRat)))
    let E1 := encPair P encUnary
    have hpar := hW.prod (hfSite.prod (hKrot.prod (hu.prod hlongShift)))
    have hstep : ComputableInPolyTime
        (fun q : (Matrix (Fin 8) (Fin 2) GaussianRat × List (PauliAxis → ℚ) × List (Matrix (Fin 2) (Fin 2) GaussianRat) × List ℚ × ℚ) × ℕ =>
          referenceRationalFieldTrace q.1.1 (q.1.2.1.getD q.2 0) -
            responseTargetRat * (q.1.2.2.1.getD q.2 0).trace.re / 2 +
            q.1.2.2.2.2 * q.1.2.2.2.1.getD q.2 0) E1 encRat := by
      have hW1 := (ComputableInPolyTime.fst P encUnary).fst'
      have hF1 := (ComputableInPolyTime.fst P encUnary).snd'.fst'
      have hK1 := (ComputableInPolyTime.fst P encUnary).snd'.snd'.fst'
      have hu1 := (ComputableInPolyTime.fst P encUnary).snd'.snd'.snd'.fst'
      have hls := (ComputableInPolyTime.fst P encUnary).snd'.snd'.snd'.snd'
      have hi := ComputableInPolyTime.snd P encUnary
      have htr1 := referenceRationalFieldTrace_polytime.comp
        (hW1.prod (ComputableInPolyTime.listGetDWithInput hF1 hi 0))
      have hKi := ComputableInPolyTime.listGetDWithInput hK1 hi 0
      have hKtr : ComputableInPolyTime (fun q => (q.1.2.2.1.getD q.2 0).trace.re) E1 encRat :=
        (ComputableInPolyTime.rat_add'
          (gaussianRat_re_polytime.comp ((encFinMat_apply_polytime encGaussianRat 0 0 0).comp hKi))
          (gaussianRat_re_polytime.comp ((encFinMat_apply_polytime encGaussianRat 1 1 0).comp hKi))).of_enc_eq
          fun q => congrArg encRat (by simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two])
      have htr2 := ComputableInPolyTime.rat_div'
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const responseTargetRat) hKtr)
        (ComputableInPolyTime.const (2 : ℚ))
      have htr3 := ComputableInPolyTime.rat_mul' hls (ComputableInPolyTime.listGetDWithInput hu1 hi 0)
      exact (ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_sub' htr1 htr2) htr3).of_enc_eq
        fun _ => congrArg encRat rfl
    exact (ComputableInPolyTime.mapWith hstep hpar (ComputableInPolyTime.range.comp hmp1)).of_enc_eq
      fun _ => congrArg (encList encRat) (List.map_congr_left fun _ _ => rfl)
  have hedgeTerms : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        let m := x.2.1.length - 1
        let p := partIIComputationBits qp.scale ((x.2.2.2 - x.2.2.1) / 2) m qp.coefficientBound qp.coefficientMinimum
        let W := responseRationalCoreBasis p
        let G := responseSparseRationalGram responseInverseScale p
        let R := referenceCoreZRotationContractRat qp.chart qp.rotationBound
          (sufficientDyadicBits qp.rotationMinimum (partIILongitudinalBackgroundTol (x.2.2.2 - x.2.2.1) m qp.rotationBound))
        let Jrot := x.1.map (rotateBond R)
        let cals := Jrot.map fun je => responseRationalCalibration p (referenceRationalChartTarget je)
        let fLeft := cals.map fun cal =>
          let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
          referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (referencePauliChartIndex ax, 0))
        let fRight := cals.map fun cal =>
          let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
          referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (0, referencePauliChartIndex ax))
        (List.range m).map fun e =>
          let A := responseRationalSecondOrder G (responseRationalComplexCoordinates (cals.getD e 0))
          referenceRationalFieldTrace W (fLeft.getD e 0) + referenceRationalFieldTrace W (fRight.getD e 0) +
            responseRationalPauliCoordinate A (0, 0))
      E (encList encRat) := by
    let P := encPair (encFinMat 8 2 encGaussianRat)
      (encPair (encFinMat 24 24 encGaussianRat)
        (encPair (encList (encFinFun 12 encRat)) (encPair (encList (encAxisFun encRat)) (encList (encAxisFun encRat)))))
    let E1 := encPair P encUnary
    have hpar := hW.prod (hG.prod (hcals.prod (hfLeft.prod hfRight)))
    have hstep : ComputableInPolyTime
        (fun q : (Matrix (Fin 8) (Fin 2) GaussianRat × Matrix (Fin 24) (Fin 24) GaussianRat ×
            List (Fin 12 → ℚ) × List (PauliAxis → ℚ) × List (PauliAxis → ℚ)) × ℕ =>
          let A := responseRationalSecondOrder q.1.2.1 (responseRationalComplexCoordinates (q.1.2.2.1.getD q.2 0))
          referenceRationalFieldTrace q.1.1 (q.1.2.2.2.1.getD q.2 0) +
            referenceRationalFieldTrace q.1.1 (q.1.2.2.2.2.getD q.2 0) +
            responseRationalPauliCoordinate A (0, 0)) E1 encRat := by
      have hW1 := (ComputableInPolyTime.fst P encUnary).fst'
      have hG1 := (ComputableInPolyTime.fst P encUnary).snd'.fst'
      have hC1 := (ComputableInPolyTime.fst P encUnary).snd'.snd'.fst'
      have hL1 := (ComputableInPolyTime.fst P encUnary).snd'.snd'.snd'.fst'
      have hR1 := (ComputableInPolyTime.fst P encUnary).snd'.snd'.snd'.snd'
      have he := ComputableInPolyTime.snd P encUnary
      have hcal := ComputableInPolyTime.listGetDWithInput hC1 he 0
      have hA := responseRationalSecondOrder_polytime.comp (hG1.prod hcal)
      have ht1 := referenceRationalFieldTrace_polytime.comp (hW1.prod (ComputableInPolyTime.listGetDWithInput hL1 he 0))
      have ht2 := referenceRationalFieldTrace_polytime.comp (hW1.prod (ComputableInPolyTime.listGetDWithInput hR1 he 0))
      have ht3 := (responseRationalPauliCoordinate_polytime (0, 0)).comp hA
      exact (ComputableInPolyTime.rat_add' (ComputableInPolyTime.rat_add' ht1 ht2) ht3).of_enc_eq
        fun _ => congrArg encRat rfl
    exact (ComputableInPolyTime.mapWith hstep hpar (ComputableInPolyTime.range.comp hm)).of_enc_eq
      fun _ => congrArg (encList encRat) (List.map_congr_left fun _ _ => rfl)
  have htotalShift := ComputableInPolyTime.rat_add'
    (ratSumList_polytime.comp hsiteTerms) (ratSumList_polytime.comp hedgeTerms)
  have hunitShift : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        referenceUnitShiftRat (x.2.1.length - 1)
          (partIIComputationBits qp.scale ((x.2.2.2 - x.2.2.1) / 2) (x.2.1.length - 1) qp.coefficientBound qp.coefficientMinimum))
      E encRat :=
    (ComputableInPolyTime.rat_sub'
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (15 : ℚ)) hmQ)
      (ComputableInPolyTime.rat_mul' hmp1Q (coreGroundDyadic_polytime.comp hp))).of_enc_eq
      fun _ => congrArg encRat rfl
  have hω : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        let m := x.2.1.length - 1
        let d := (x.2.2.2 - x.2.2.1) / 2
        let bits := partIIOutputGrid qp.scale d m
        let p := partIIComputationBits qp.scale d m qp.coefficientBound qp.coefficientMinimum
        let ε := partIIProgramScale qp.scale d m
        let W := responseRationalCoreBasis p
        let G := responseSparseRationalGram responseInverseScale p
        let R := referenceCoreZRotationContractRat qp.chart qp.rotationBound
          (sufficientDyadicBits qp.rotationMinimum (partIILongitudinalBackgroundTol (x.2.2.2 - x.2.2.1) m qp.rotationBound))
        let Jrot := x.1.map (rotateBond R)
        let Krot := x.2.1.map (rotateSiteBg R)
        let u := x.2.1.map fun f => f.2.2
        let cals := Jrot.map fun je => responseRationalCalibration p (referenceRationalChartTarget je)
        let fSite := Krot.map fun ki =>
          referenceRationalFieldSolve W (fun ax => responseTargetRat * referenceRationalPauli ax ki)
        let fLeft := cals.map fun cal =>
          let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
          referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (referencePauliChartIndex ax, 0))
        let fRight := cals.map fun cal =>
          let A := responseRationalSecondOrder G (responseRationalComplexCoordinates cal)
          referenceRationalFieldSolve W (fun ax => -responseRationalPauliCoordinate A (0, referencePauliChartIndex ax))
        let siteShift := ((List.range (m + 1)).map fun i =>
          referenceRationalFieldTrace W (fSite.getD i 0) - responseTargetRat * (Krot.getD i 0).trace.re / 2 +
            referenceLongitudinalShiftRat p * u.getD i 0).foldl (· + ·) 0
        let edgeShift := ((List.range m).map fun e =>
          let A := responseRationalSecondOrder G (responseRationalComplexCoordinates (cals.getD e 0))
          referenceRationalFieldTrace W (fLeft.getD e 0) + referenceRationalFieldTrace W (fRight.getD e 0) +
            responseRationalPauliCoordinate A (0, 0)).foldl (· + ·) 0
        roundNearestDyadicRat bits (ε ^ 2 * (siteShift + edgeShift) - referenceUnitShiftRat m p)) E encRat :=
    (roundNearestDyadicRat_polytime.comp (hbits.prod
      (ComputableInPolyTime.rat_sub'
        (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.rat_mul' hε hε) htotalShift)
        hunitShift))).of_enc_eq fun x => congrArg encRat (by simp [pow_two])
  -- Output thresholds `partIICompileThresholds`
  have hα : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        partIIEnergyScale (qp.scale / 2) * (x.2.2.2 - x.2.2.1) ^ 2 / ((x.2.1.length - 1 : ℕ) + 1 : ℚ) ^ 6)
      E encRat :=
    (ComputableInPolyTime.rat_div'
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (partIIEnergyScale (qp.scale / 2)))
        (ComputableInPolyTime.rat_mul' hδ hδ))
      (ComputableInPolyTime.rat_pow' hmp1Q (ComputableInPolyTime.const 6))).of_enc_eq fun x =>
        congrArg encRat (by simp [pow_two])
  have hdecBits : ComputableInPolyTime
      (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        let α := partIIEnergyScale (qp.scale / 2) * (x.2.2.2 - x.2.2.1) ^ 2 / ((x.2.1.length - 1 : ℕ) + 1 : ℚ) ^ 6
        partIIDecisionBits α x.2.2.1 x.2.2.2) E encUnary :=
    (sufficientDyadicBits_polytime.comp ((ComputableInPolyTime.const 0).prod
      (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' hα hδ) (ComputableInPolyTime.const (32 : ℚ))))).of_enc_eq
      fun _ => congrArg encUnary rfl
  have hthA := roundDyadicRat_polytime'.comp (hdecBits.prod
    (ComputableInPolyTime.rat_add'
      (ComputableInPolyTime.rat_add' hω (ComputableInPolyTime.rat_mul' hα ha))
      (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' hα hδ) (ComputableInPolyTime.const (4 : ℚ)))))
  have hthB := ComputableInPolyTime.rat_neg.comp (roundDyadicRat_polytime'.comp (hdecBits.prod
    (ComputableInPolyTime.rat_neg.comp
      (ComputableInPolyTime.rat_sub'
        (ComputableInPolyTime.rat_add' hω (ComputableInPolyTime.rat_mul' hα hb))
        (ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' hα hδ) (ComputableInPolyTime.const (4 : ℚ)))))))
  -- Output fields `outFields`
  have hparFields : ComputableInPolyTime _ E encPartIIFieldParams :=
    (hm.prod (hbits.prod hε)).prod (hcals.prod (hfSite.prod (hfLeft.prod (hfRight.prod (hu.prod hlongStr)))))
  have houtFields := ComputableInPolyTime.mapWith compilePartII_siteStep_polytime hparFields
    (ComputableInPolyTime.range.comp (by unfold referenceChainLength; fun_prop :
      ComputableInPolyTime (fun x : List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ =>
        referenceChainLength (x.2.1.length - 1)) E encUnary))
  exact (houtFields.prod (hthA.prod hthB)).of_enc_eq fun x =>
    congrArg (encPair (encList encRatTriple) (encPair encRat encRat)) (by
      unfold compilePartIIList partIICompileThresholds partIIDecisionThresholdsRat
      refine Prod.ext (List.map_congr_left fun q _ => rfl) (Prod.ext rfl rfl))

/-! ## Section 4: Part II `PromiseQMA (2/3) (1/3)`-Hardness and Completeness -/

/-- Extract `(J, h, a, b)` from the binary tape produced by `rawPartIXYZOutput_polytime`. -/
noncomputable def rawPartIQuad (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × ℚ × ℚ :=
  let bs := encOpenXYZBits (rawPartIXYZOutputRecords params true p, 0)
  let rs := xyzRuntimeValues bs
  let n := rs.length / 6
  (sliceTriples rs 1 (n - 1), sliceTriples rs (1 + 3 * (n - 1)) n,
    rs.getD (rs.length - 2) 0, rs.getD (rs.length - 1) 0)

/-- Transfer `rawPartIXYZOutput_polytime params true` into `Turing.MultiTapeTM.ComputableInPolyTime`
    producing `(J, h, a, b)`. -/
private lemma rawPartIQuad_polytime (params : PartIRationalParameters) :
    ComputableInPolyTime (rawPartIQuad params) encCircuitVerification
      (encPair (encList encRatTriple) (encPair (encList encRatTriple) (encPair encRat encRat))) := by
  -- Transfer `rawPartIXYZOutput_polytime params true` via `machineMapOutputLetters_polytime` and `xyzBits_polytime`
  let F := machineMapOutputLetters_polytime (rawPartIXYZOutput_polytime params true)
    (Sum.inl : Option RationalWordLetter → OpenXYZLetter) none (.inl none)
  let F' : Turing.TM2ComputableInPolyTime rawHNNHardnessTape encOpenXYZ
      (fun p => (rawPartIXYZOutputRecords params true p, 0)) :=
    { toTM2ComputableAux := F.toTM2ComputableAux
      time := F.time
      outputsFun := fun p => by
        simpa only [Function.comp_def, encOpenXYZ, List.replicate_zero, List.append_nil] using F.outputsFun p }
  let M := machineComposition_polytime F' xyzBits_polytime (.inl none)
  let N := M.restrictAlphabet
  let : ∀ k, Finite (N.tm.Γ k) := M.restrictAlphabet_finite
  have hG := N.computableInPolyTime_encList (encA := encFinite _) (encB := encFinEnum Bool)
    rawHNNHardnessTape_injective encOpenXYZBits.injective
  obtain ⟨_, hbits⟩ := trans_encList_polyTime encOpenXYZBits (encFinEnum Bool)
  have hfBits : ComputableInPolyTime
      (fun p : RawHNNHardnessInput => encOpenXYZBits (rawPartIXYZOutputRecords params true p, 0))
      encCircuitVerification encBits :=
    (hbits.comp hG).of_enc_eq fun _ => congrArg encBits rfl
  have hparse : ComputableInPolyTime
      (fun bs : List Bool =>
        let rs := xyzRuntimeValues bs
        let n := rs.length / 6
        (sliceTriples rs 1 (n - 1), sliceTriples rs (1 + 3 * (n - 1)) n,
          rs.getD (rs.length - 2) 0, rs.getD (rs.length - 1) 0))
      encBits
      (encPair (encList encRatTriple) (encPair (encList encRatTriple) (encPair encRat encRat))) := by
    have hrs := xyzRuntimeValues_polytime
    have hlen : ComputableInPolyTime (fun bs : List Bool => (xyzRuntimeValues bs).length) encBits encUnary :=
      (ComputableInPolyTime.length_list encRat).comp hrs
    have hn : ComputableInPolyTime (fun bs : List Bool => (xyzRuntimeValues bs).length / 6) encBits encUnary :=
      (ComputableInPolyTime.unary_div_const 6).comp hlen
    have hnm1 : ComputableInPolyTime (fun bs : List Bool => (xyzRuntimeValues bs).length / 6 - 1) encBits encUnary :=
      ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.const 1)
    have hoff : ComputableInPolyTime (fun bs : List Bool => 1 + 3 * ((xyzRuntimeValues bs).length / 6 - 1))
        encBits encUnary := by fun_prop
    have hslice {off m : List Bool → ℕ}
        (hoff' : ComputableInPolyTime off encBits encUnary)
        (hm' : ComputableInPolyTime m encBits encUnary) :
        ComputableInPolyTime (fun bs => sliceTriples (xyzRuntimeValues bs) (off bs) (m bs))
          encBits (encList encRatTriple) := by
      let E1 := encPair (encPair (encList encRat) encUnary) encUnary
      have hL := (ComputableInPolyTime.fst (encPair (encList encRat) encUnary) encUnary).fst'
      have hO := (ComputableInPolyTime.fst (encPair (encList encRat) encUnary) encUnary).snd'
      have hI := ComputableInPolyTime.snd (encPair (encList encRat) encUnary) encUnary
      have hg0 := ComputableInPolyTime.listGetDWithInput hL
        (by fun_prop : ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℕ => p.1.2 + 3 * p.2) E1 encUnary) 0
      have hg1 := ComputableInPolyTime.listGetDWithInput hL
        (by fun_prop : ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℕ => p.1.2 + 3 * p.2 + 1) E1 encUnary) 0
      have hg2 := ComputableInPolyTime.listGetDWithInput hL
        (by fun_prop : ComputableInPolyTime (fun p : (List ℚ × ℕ) × ℕ => p.1.2 + 3 * p.2 + 2) E1 encUnary) 0
      exact ComputableInPolyTime.mapWith (hg0.prod (hg1.prod hg2))
        (hrs.prod hoff') (ComputableInPolyTime.range.comp hm')
    have hJ := hslice (ComputableInPolyTime.const 1) hnm1
    have hH := hslice hoff hn
    have ha := ComputableInPolyTime.listGetDWithInput hrs
      (ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 2)) 0
    have hb := ComputableInPolyTime.listGetDWithInput hrs
      (ComputableInPolyTime.unary_sub' hlen (ComputableInPolyTime.const 1)) 0
    exact hJ.prod (hH.prod (ha.prod hb))
  exact hparse.comp hfBits

private lemma fixedExchangeBond_eq_fixedPhysicalExchangeRat (e : ℕ) (a : PauliAxis) :
    (match a with
     | .X => (fixedExchangeBond e).1
     | .Y => (fixedExchangeBond e).2.1
     | .Z => (fixedExchangeBond e).2.2) = fixedPhysicalExchangeRat e a := by
  have hfin : ∀ (r : Fin 13) (ax : PauliAxis),
      (match ax with
       | .X => (fixedExchangeBond r.val).1
       | .Y => (fixedExchangeBond r.val).2.1
       | .Z => (fixedExchangeBond r.val).2.2) =
      if ax ∈ fixedAxes r then (-1 : ℚ) else 0 := by decide
  have hmod : fixedExchangeBond e = fixedExchangeBond (e % 13) := by
    unfold fixedExchangeBond; simp [Nat.mod_mod]
  rw [hmod]
  exact hfin ⟨e % 13, Nat.mod_lt e (by decide)⟩ a

private lemma rawPartIQuad_exact (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    let H := rawPartIOutputXYZ params true p
    let a := ((rawPartIThreshold params false).value p).value
    let b := ((rawPartIThreshold params true).value p).value
    let q := rawPartIQuad params p
    let n := nPath (rawHNNPhysicalLength p)
    q.1.length = n - 1 ∧ q.2.1.length = n ∧
    (∃ hHlen : q.2.1.length = n, (listToRationalXYZ q.1 q.2.1).cast hHlen = H) ∧
    q.2.2.1 = a ∧ q.2.2.2 = b := by
  intro H a b q n
  have hn : 0 < n := by
    have hL : 2 ≤ rawHNNPhysicalLength p := (rawHNNPartISetupInput p).lengthValid
    dsimp only [n]; rw [nPath_eq _ (by omega)]; omega
  have hvals : (rawPartIXYZOutputRecords params true p).map BinaryRational.value = xyzValues H a b := by
    have hout := rawPartIXYZOutput_exact params true p
    have ha := rawPartIThreshold_value params p false
    have hb := rawPartIThreshold_value params p true
    dsimp only [H, a, b]
    rw [ha, hb]
    exact hout
  have hrs : xyzRuntimeValues (encOpenXYZBits (rawPartIXYZOutputRecords params true p, 0)) = xyzValues H a b := by
    rw [xyzRuntimeValues_exact, hvals]
  obtain ⟨hJlen, hHlen, hrec_J, hrec_H, ha_eq, hb_eq⟩ :=
    openXYZBitsToXYZChain_decode (encOpenXYZBits (rawPartIXYZOutputRecords params true p, 0)) H a b hn hrs
  have hS : H.scalar = 0 := by
    simp [H, rawPartIOutputXYZ, partIRationalNormalize, RationalXYZChain.scale, RationalXYZChain.scalarless]
  refine ⟨hJlen, hHlen, ⟨hHlen, ?_⟩, ha_eq, hb_eq⟩
  have hcast : ∀ {m : ℕ} (J h : List (ℚ × ℚ × ℚ)) (C : RationalXYZChain m),
      C.scalar = 0 → ∀ (hh : h.length = m),
      (∀ e : Fin (m - 1), J.getD e.val (0, 0, 0) = (C.exchange e .X, C.exchange e .Y, C.exchange e .Z)) →
      (∀ i : Fin m, h.getD i.val (0, 0, 0) = (C.field i .X, C.field i .Y, C.field i .Z)) →
      (listToRationalXYZ J h).cast hh = C := by
    intro m J h C hCs hh hJ hF
    subst hh
    cases C with | mk s ex fi =>
    dsimp only at hCs hJ hF
    subst s
    simp only [RationalXYZChain.cast, listToRationalXYZ]
    congr 1
    · funext e ax; rw [hJ e]; cases ax <;> rfl
    · funext i ax
      have hi : h[i] = h.getD i.val (0, 0, 0) := (List.getD_eq_getElem _ _ i.isLt).symm
      rw [hi, hF i]; cases ax <;> rfl
  exact hcast q.1 q.2.1 H hS hHlen hrec_J hrec_H

/-- **`PromiseQMA (2/3) (1/3)`-Hardness for Part II (`QMA1D.Statement.fixedExchangeChain`)**,
    including the fixed-background property that for equal-length inputs only single-qubit `Z`
    fields on core port sites `j ≡ 0 (mod 13)` depend on the problem instance. -/
theorem fixedExchangeChain_QMAHard
    {α : Type} (enc : α ↪ List Bool) (P : Cslib.Complexity.PromiseProblem α)
    (hP : P ∈ PromiseQMA (fun _ => 2 / 3) (fun _ => 1 / 3) enc) :
    ∃ f : α → List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ,
      ComputableInPolyTime f enc encFixedExchange ∧
      (∀ x ∈ P.yes, f x ∈ fixedExchangeChain.yes) ∧
      (∀ x ∈ P.no, f x ∈ fixedExchangeChain.no) ∧
      (∀ x y : α, (enc x).length = (enc y).length →
        (f x).1.length = (f y).1.length ∧
        ∀ j : ℕ,
          ((f x).1.getD j (0, 0, 0)).1 = ((f y).1.getD j (0, 0, 0)).1 ∧
          ((f x).1.getD j (0, 0, 0)).2.1 = ((f y).1.getD j (0, 0, 0)).2.1 ∧
          (j % 13 ≠ 0 → ((f x).1.getD j (0, 0, 0)).2.2 = ((f y).1.getD j (0, 0, 0)).2.2)) := by
  obtain ⟨V, hV⟩ := hP
  obtain ⟨params, hp, hPartI_asm⟩ := rawPartIPhysicalAssembly_promises
  obtain ⟨c1, hc1, d1, hGap1⟩ := rawPartIPhysicalAssembly_gapOn params hp (fun p => (hPartI_asm p).1)
  obtain ⟨bChart, Crot, prot, c₀, C, p₀, hc₀, hPartII⟩ := partIICompileXYZLongitudinal_output
  let qp : PartIILongitudinalParameters := ⟨bChart, Crot, prot, c₀, C, p₀⟩
  let pIn (x : α) : RawHNNHardnessInput := cslibVerifierCircuitInputFixedLen V (enc x)
  let qIn (x : α) := rawPartIQuad params (pIn x)
  let cOut (x : α) := compilePartIIList qp (qIn x).1 (qIn x).2.1 (qIn x).2.2.1 (qIn x).2.2.2
  have hbits : ComputableInPolyTime enc enc encBits := ComputableInPolyTime.of_eq fun _ => rfl
  have hpIn_poly : ComputableInPolyTime pIn enc encCircuitVerification :=
    (cslibVerifierCircuitInputFixedLen_polytime V).comp hbits
  have hqIn_poly := (rawPartIQuad_polytime params).comp hpIn_poly
  have hcOut_poly := (compilePartIIList_polytime qp).comp hqIn_poly
  -- Polynomial bound on `rawHNNPhysicalLength (pIn x)` in terms of `(enc x).length`
  obtain ⟨cT, dT, hT_poly⟩ := hpIn_poly.polyBounded_length.exists_le
  have hTape_le (x : α) : (rawHNNHardnessTape (pIn x)).length ≤ cT * ((enc x).length + 1) ^ dT := by
    have h1 : (rawHNNHardnessTape (pIn x)).length ≤ (encCircuitVerification (pIn x)).length := by
      unfold encCircuitVerification
      change (rawHNNHardnessTape (pIn x)).length ≤
        (encList (encFinite _) (rawHNNHardnessTape (pIn x))).length
      rw [length_encList]
      induction (rawHNNHardnessTape (pIn x)) with
      | nil => simp
      | cons _ _ ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
    exact h1.trans (hT_poly x)
  -- Explicit polynomial inverse-gap bound `K_C * ((enc x).length + 1) ^ K_D`
  have hc2_pos : (0 : ℝ) < (partIIEnergyScale (qp.scale / 2) : ℝ) := by
    have : 0 < qp.scale / 2 := div_pos hc₀ (by norm_num)
    exact_mod_cast (by unfold partIIEnergyScale; positivity : (0 : ℚ) < partIIEnergyScale (qp.scale / 2))
  have hc1R : (0 : ℝ) < (c1 : ℝ) := Rat.cast_pos.mpr hc1
  let B_const : ℝ := (2 * (4229 * 14 * (cT + 1 : ℝ) ^ 3) ^ 6) /
    ((partIIEnergyScale (qp.scale / 2) : ℝ) * ((c1 : ℝ) / (14 * (cT + 1 : ℝ) ^ 3) ^ d1) ^ 3)
  let K_C : ℕ := max 1 ⌈B_const⌉₊
  let K_D : ℕ := (18 + 9 * d1) * dT
  have hKC_pos : 0 < K_C := lt_of_lt_of_le (by decide : 0 < 1) (le_max_left 1 _)
  let kOut (x : α) : ℕ := K_C * ((enc x).length + 1) ^ K_D
  have hkOut_poly : ComputableInPolyTime kOut enc encUnary := by
    have hlen : ComputableInPolyTime (fun x : α => (enc x).length + 1) enc encUnary :=
      ComputableInPolyTime.unary_add' (ComputableInPolyTime.encoding_length enc) (ComputableInPolyTime.const 1)
    have hpow : ComputableInPolyTime (fun x : α => ((enc x).length + 1) ^ K_D) enc encUnary := by
      induction K_D with
      | zero => simpa only [pow_zero] using ComputableInPolyTime.const 1
      | succ k ih => simpa only [pow_succ] using ComputableInPolyTime.unary_mul' ih hlen
    exact ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const K_C) hpow
  let f (x : α) : List (ℚ × ℚ × ℚ) × ℚ × ℚ × ℕ :=
    ((cOut x).1, (cOut x).2.1, (cOut x).2.2, kOut x)
  have hf_poly : ComputableInPolyTime f enc encFixedExchange :=
    hcOut_poly.fst'.prod (hcOut_poly.snd'.fst'.prod (hcOut_poly.snd'.snd'.prod hkOut_poly))
  have hpath_succ (x : α) :
      nPath (rawHNNPhysicalLength (pIn x)) = nPath (rawHNNPhysicalLength (pIn x)) - 1 + 1 :=
    (pathSize_succ (rawHNNPartISetupInput (pIn x)).lengthValid).symm
  -- Common spectral & structural properties of `f x`
  have hspec (x : α) :
      let n := nPath (rawHNNPhysicalLength (pIn x))
      let m := n - 1
      let H := (rawPartIOutputXYZ params true (pIn x)).cast (hpath_succ x)
      let a1 := ((rawPartIThreshold params false).value (pIn x)).value
      let b1 := ((rawPartIThreshold params true).value (pIn x)).value
      let O := partIICompileXYZLongitudinal qp.chart qp.rotationBound qp.rotationMinimum qp.scale
        (b1 - a1) qp.coefficientBound qp.coefficientMinimum H.withoutLongitudinal (fun i => H.field i .Z)
      0 < (f x).1.length ∧
      (∀ g ∈ (f x).1, g.1 ^ 2 + g.2.1 ^ 2 + g.2.2 ^ 2 < 4) ∧
      0 < (f x).2.2.2 ∧
      ((f x).2.1 : ℝ) + ((f x).2.2.2 : ℝ)⁻¹ ≤ ((f x).2.2.1 : ℝ) ∧
      (pairVerifierAccepts (pIn x).ancillas (pIn x).circuit.gates →
        ∃ ψ : Qubits (f x).1.length, ‖ψ‖ = 1 ∧
          (star ψ.ofLp ⬝ᵥ (fixedExchangeHam (f x).1 *ᵥ ψ.ofLp)).re ≤ ((f x).2.1 : ℝ)) ∧
      (pairVerifierRejects (pIn x).ancillas (pIn x).circuit.gates →
        ∀ ψ : Qubits (f x).1.length, ‖ψ‖ = 1 →
          ((f x).2.2.1 : ℝ) ≤ (star ψ.ofLp ⬝ᵥ (fixedExchangeHam (f x).1 *ᵥ ψ.ofLp)).re) ∧
      (f x).1.length = referenceChainLength m ∧
      (∀ q : Fin (referenceChainLength m),
        (f x).1.getD q.val (0, 0, 0) = (O.1.field q .X, O.1.field q .Y, O.1.field q .Z)) := by
    intro n m H a1 b1 O
    have hL_ge : 2 ≤ rawHNNPhysicalLength (pIn x) := (rawHNNPartISetupInput (pIn x)).lengthValid
    have hn_pos : 0 < n := by dsimp [n]; rw [nPath_eq _ (by omega)]; omega
    have hm_succ : n = m + 1 := (pathSize_succ hL_ge).symm
    obtain ⟨hJlen, hHlen, ⟨_, hHcast⟩, ha_eq, hb_eq⟩ := rawPartIQuad_exact params (pIn x)
    obtain ⟨hB1, hS1, hEx1, hFi1, hYes1, hNo1, hGapEq1, hGapPos1⟩ := hPartI_asm (pIn x)
    have ha1_val : a1 = (partIRationalThresholds (rawPartIPhysicalAssembly params (pIn x)).1
        (rawPartIPhysicalAssembly params (pIn x)).2
        (hnnPairSetupRecord (pIn x).circuit).lower.value
        (hnnPairSetupRecord (pIn x).circuit).upper.value).1 := rawPartIThreshold_value params (pIn x) false
    have hb1_val : b1 = (partIRationalThresholds (rawPartIPhysicalAssembly params (pIn x)).1
        (rawPartIPhysicalAssembly params (pIn x)).2
        (hnnPairSetupRecord (pIn x).circuit).lower.value
        (hnnPairSetupRecord (pIn x).circuit).upper.value).2 := rawPartIThreshold_value params (pIn x) true
    have hgap_pos : 0 < b1 - a1 := by rw [ha1_val, hb1_val]; exact hGapPos1
    have hgap_le1 : b1 - a1 ≤ 1 := by
      rw [ha1_val, hb1_val, hGapEq1]
      have hraw_le1 : (hnnPairSetupRecord (pIn x).circuit).gap.value ≤ 1 := by
        obtain ⟨_, hLe⟩ := rawHNNPartISetupInput_gap_bounds (pIn x)
        exact hLe
      exact div_le_one_of_le₀ (hraw_le1.trans (by linarith)) (by positivity)
    -- Apply `hPartII` to `H`
    have hH_scalar : H.withoutLongitudinal.scalar = 0 := by
      dsimp only [H, RationalXYZChain.withoutLongitudinal]
      rw [rationalXYZChain_cast_scalar]
      exact hS1
    have hH_ex : ∀ e a, |H.withoutLongitudinal.exchange e a| ≤ 1 := fun e a => by
      dsimp only [H, RationalXYZChain.withoutLongitudinal]
      rw [rationalXYZChain_cast_exchange]
      have := hEx1 (Fin.cast (congrArg (· - 1) hm_succ.symm) e) a
      exact_mod_cast this
    have hH_fi : ∀ i a, |H.withoutLongitudinal.field i a| ≤ 1 := fun i a => by
      by_cases haZ : a = .Z
      · simp [RationalXYZChain.withoutLongitudinal, haZ]
      · dsimp only [H, RationalXYZChain.withoutLongitudinal]
        rw [if_neg haZ, rationalXYZChain_cast_field]
        have := hFi1 (Fin.cast hm_succ.symm i) a
        exact_mod_cast this
    have hH_u : ∀ i, |H.field i .Z| ≤ 1 := fun i => by
      dsimp only [H]
      rw [rationalXYZChain_cast_field]
      have := hFi1 (Fin.cast hm_succ.symm i) .Z
      exact_mod_cast this
    have hOutSpec := hPartII hgap_pos hgap_le1 H.withoutLongitudinal hH_scalar hH_ex hH_fi (fun i => H.field i .Z) hH_u
    dsimp only at hOutSpec
    rw [H.longitudinal_decomposition, cast_rationalXYZ_energy] at hOutSpec
    have hThresh := partIICompileThresholds_of_spec (div_pos hc₀ (by norm_num)) (sub_pos.mp hgap_pos)
      (QMA1D.Emin (rawPartIOutputXYZ params true (pIn x)).interpret.toMatrix) O.1.interpret O.2 hOutSpec
    -- Connect `compilePartIIList` (`cOut x`) to `O` and `partIICompileThresholds`
    have hHlen' : (qIn x).2.1.length = m + 1 := by
      change (rawPartIQuad params (pIn x)).2.1.length = n - 1 + 1; omega
    have hJlen' : (qIn x).1.length + 1 = (qIn x).2.1.length := by
      change (rawPartIQuad params (pIn x)).1.length + 1 = (rawPartIQuad params (pIn x)).2.1.length; omega
    have hH_eq_H : (listToRationalXYZ (qIn x).1 (qIn x).2.1).cast hHlen' = H := by
      have h1 : ∀ {n₁ n₂ n₃ : ℕ} {C₁ : RationalXYZChain n₁} {C₂ : RationalXYZChain n₂}
          (e12 : n₁ = n₂) (e23 : n₂ = n₃) (e13 : n₁ = n₃),
          C₁.cast e12 = C₂ → C₁.cast e13 = C₂.cast e23 := by
        intro _ _ _ _ _ e12 e23 _ h; subst e12 e23; exact h
      exact h1 hHlen (hpath_succ x) hHlen' hHcast
    have hcompile := compilePartIIList_exact_of_cast qp (qIn x).1 (qIn x).2.1 (qIn x).2.2.1 (qIn x).2.2.2
      H hJlen' hHlen' hH_eq_H
    have ha_q : (qIn x).2.2.1 = a1 := ha_eq
    have hb_q : (qIn x).2.2.2 = b1 := hb_eq
    dsimp only at hcompile
    have hf_len : (f x).1.length = referenceChainLength m := hcompile.1
    have hf_fields : ∀ q : Fin (referenceChainLength m),
        (f x).1.getD q.val (0, 0, 0) = (O.1.field q .X, O.1.field q .Y, O.1.field q .Z) := by
      intro q
      have h1 := hcompile.2.1 q
      change (compilePartIIList qp (qIn x).1 (qIn x).2.1 (qIn x).2.2.1 (qIn x).2.2.2).1.getD q.val (0, 0, 0) = _
      rw [h1, ha_q, hb_q]
    have hf_A : (f x).2.1 = (partIICompileThresholds m (qp.scale / 2) O.2 a1 b1).1 := by
      have h1 := hcompile.2.2.1
      change (compilePartIIList qp (qIn x).1 (qIn x).2.1 (qIn x).2.2.1 (qIn x).2.2.2).2.1 = _
      rw [h1, ha_q, hb_q]
    have hf_B : (f x).2.2.1 = (partIICompileThresholds m (qp.scale / 2) O.2 a1 b1).2 := by
      have h1 := hcompile.2.2.2
      change (compilePartIIList qp (qIn x).1 (qIn x).2.1 (qIn x).2.2.1 (qIn x).2.2.2).2.2 = _
      rw [h1, ha_q, hb_q]
    -- Show `listToRationalXYZ ((List.range ((f x).1.length - 1)).map fixedExchangeBond) (f x).1` equals `O.1`
    have hHam_eq : (listToRationalXYZ ((List.range ((f x).1.length - 1)).map fixedExchangeBond) (f x).1).cast hf_len = O.1 := by
      have hcast_list : ∀ {N : ℕ} (J h : List (ℚ × ℚ × ℚ)) (C : RationalXYZChain N),
          C.scalar = 0 → ∀ (hh : h.length = N),
          (∀ e : Fin (N - 1), J.getD e.val (0, 0, 0) = (C.exchange e .X, C.exchange e .Y, C.exchange e .Z)) →
          (∀ i : Fin N, h.getD i.val (0, 0, 0) = (C.field i .X, C.field i .Y, C.field i .Z)) →
          (listToRationalXYZ J h).cast hh = C := by
        intro N J h C hCs hh hJ hF
        subst hh
        cases C with | mk s ex fi =>
        dsimp only at hCs hJ hF
        subst s
        simp only [RationalXYZChain.cast, listToRationalXYZ]
        congr 1
        · funext e ax; rw [hJ e]; cases ax <;> rfl
        · funext i ax
          have hi : h[i] = h.getD i.val (0, 0, 0) := (List.getD_eq_getElem _ _ i.isLt).symm
          rw [hi, hF i]; cases ax <;> rfl
      refine hcast_list _ _ O.1 rfl hf_len ?_ hf_fields
      intro e
      have he_lt : e.val < (f x).1.length - 1 := by rw [hf_len]; exact e.isLt
      rw [List.getD_eq_getElem _ _ (by simp [he_lt]), List.getElem_map, List.getElem_range]
      exact Prod.ext (fixedExchangeBond_eq_fixedPhysicalExchangeRat e.val .X)
        (Prod.ext (fixedExchangeBond_eq_fixedPhysicalExchangeRat e.val .Y)
          (fixedExchangeBond_eq_fixedPhysicalExchangeRat e.val .Z))
    have hEmin_out : QMA1D.Emin (listToRationalXYZ ((List.range ((f x).1.length - 1)).map fixedExchangeBond) (f x).1).interpret.toMatrix =
        QMA1D.Emin O.1.interpret.toMatrix := by
      rw [← hHam_eq]
      exact (cast_rationalXYZ_energy hf_len _).symm
    -- Local field norm `< 2`, i.e., `f.1^2 + f.2.1^2 + f.2.2^2 < 4`
    have hFieldNorm : ∀ g ∈ (f x).1, g.1 ^ 2 + g.2.1 ^ 2 + g.2.2 ^ 2 < 4 := by
      intro g hg
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hg
      have hget : (f x).1[idx] = (f x).1.getD idx (0, 0, 0) := (List.getD_eq_getElem _ _ hidx).symm
      let q : Fin (referenceChainLength m) := ⟨idx, by omega⟩
      rw [hget, hf_fields q]
      have hsq := hOutSpec.local_field_length q
      have hsum_real : ((O.1.field q .X : ℝ) ^ 2 + (O.1.field q .Y : ℝ) ^ 2 + (O.1.field q .Z : ℝ) ^ 2) < 4 := by
        have hsum_eq : (∑ a : PauliAxis, (O.1.interpret.field q a) ^ 2) =
            (O.1.field q .X : ℝ) ^ 2 + (O.1.field q .Y : ℝ) ^ 2 + (O.1.field q .Z : ℝ) ^ 2 := by
          change (∑ a ∈ ({.X, .Y, .Z} : Finset PauliAxis), (O.1.field q a : ℝ) ^ 2) = _
          rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton, add_assoc]
        rw [hsum_eq] at hsq
        set S : ℝ := (O.1.field q .X : ℝ) ^ 2 + (O.1.field q .Y : ℝ) ^ 2 + (O.1.field q .Z : ℝ) ^ 2
        have hnn : 0 ≤ S := by positivity
        have hlt2 : (Real.sqrt S) ^ 2 < 2 ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg S]) hsq
        rw [Real.sq_sqrt hnn] at hlt2
        linarith
      exact_mod_cast hsum_real
    -- Gap lower bound `((f x).2.2.2 : ℝ)⁻¹ ≤ (f x).2.2.1 - (f x).2.1`
    have hGap_out : ((f x).2.1 : ℝ) + ((f x).2.2.2 : ℝ)⁻¹ ≤ ((f x).2.2.1 : ℝ) := by
      rw [hf_A, hf_B]
      have hgap2 := hThresh.2.2
      -- Bound `rawHNNPhysicalLength (pIn x) ≤ 14 * (cT + 1)^3 * ((enc x).length + 1)^(3 * dT)`
      set L := rawHNNPhysicalLength (pIn x)
      set Nlen := (enc x).length + 1
      have hNlen_ge1 : (1 : ℝ) ≤ (Nlen : ℝ) := by exact_mod_cast (show 1 ≤ Nlen by omega)
      have hL_bound : (L : ℝ) ≤ 14 * (cT + 1 : ℝ) ^ 3 * (Nlen : ℝ) ^ (3 * dT) := by
        have h1 : L ≤ 14 * (rawHNNHardnessTape (pIn x)).length ^ 3 := rawPartIPhysicalLength_le_input (pIn x)
        have h2 : (rawHNNHardnessTape (pIn x)).length ≤ (cT + 1) * Nlen ^ dT :=
          (hTape_le x).trans (Nat.mul_le_mul_right _ (Nat.le_succ cT))
        have h3 : L ≤ 14 * ((cT + 1) * Nlen ^ dT) ^ 3 :=
          h1.trans (Nat.mul_le_mul_left 14 (Nat.pow_le_pow_left h2 3))
        have h4 : ((cT + 1) * Nlen ^ dT) ^ 3 = (cT + 1) ^ 3 * Nlen ^ (3 * dT) := by
          rw [mul_pow, ← pow_mul, mul_comm dT 3]
        rw [h4, ← mul_assoc] at h3
        exact_mod_cast h3
      have hm1_bound : (m + 1 : ℝ) ≤ 4229 * (L : ℝ) := by
        have hNat : m + 1 ≤ 4229 * L := by
          rw [← hm_succ]
          dsimp only [n]
          rw [nPath_eq L (by omega)]
          exact Nat.sub_le _ _
        exact_mod_cast hNat
      have hm1_bound' : (m + 1 : ℝ) ≤ 4229 * 14 * (cT + 1 : ℝ) ^ 3 * (Nlen : ℝ) ^ (3 * dT) :=
        hm1_bound.trans ((mul_le_mul_of_nonneg_left hL_bound (by norm_num)).trans_eq (by ring))
      have hdelta_lb : (c1 : ℝ) / (14 * (cT + 1 : ℝ) ^ 3 * (Nlen : ℝ) ^ (3 * dT)) ^ d1 ≤ (b1 : ℝ) - (a1 : ℝ) := by
        have hG := hGap1 (pIn x)
        dsimp only at hG
        rw [← ha1_val, ← hb1_val] at hG
        have hGR : (c1 : ℝ) / (L : ℝ) ^ d1 ≤ (b1 : ℝ) - (a1 : ℝ) := by
          simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_sub] using
            (Rat.cast_le (K := ℝ)).mpr hG
        refine (div_le_div_of_nonneg_left hc1R.le (pow_pos (by exact_mod_cast (show 0 < L by omega)) d1)
          (pow_le_pow_left₀ (by positivity) hL_bound d1)).trans hGR
      have hdelta_lb' : ((c1 : ℝ) / (14 * (cT + 1 : ℝ) ^ 3) ^ d1) / (Nlen : ℝ) ^ (3 * d1 * dT) ≤ (b1 : ℝ) - (a1 : ℝ) := by
        refine (le_of_eq ?_).trans hdelta_lb
        rw [div_div]
        congr 1
        rw [show 3 * d1 * dT = 3 * dT * d1 by ring, pow_mul, ← mul_pow]
      have hgap_final : 1 / ((K_C : ℝ) * (Nlen : ℝ) ^ K_D) ≤
          (partIIEnergyScale (qp.scale / 2) : ℝ) * ((b1 : ℝ) - (a1 : ℝ)) ^ 3 / (2 * (m + 1 : ℝ) ^ 6) := by
        have hnum_lb : (partIIEnergyScale (qp.scale / 2) : ℝ) *
            (((c1 : ℝ) / (14 * (cT + 1 : ℝ) ^ 3) ^ d1) / (Nlen : ℝ) ^ (3 * d1 * dT)) ^ 3 ≤
            (partIIEnergyScale (qp.scale / 2) : ℝ) * ((b1 : ℝ) - (a1 : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (div_nonneg (div_nonneg hc1R.le (by positivity)) (by positivity)) hdelta_lb' 3)
            hc2_pos.le
        have hden_ub : 2 * (m + 1 : ℝ) ^ 6 ≤ 2 * (4229 * 14 * (cT + 1 : ℝ) ^ 3 * (Nlen : ℝ) ^ (3 * dT)) ^ 6 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm1_bound' 6) (by norm_num)
        have hfrac := div_le_div₀
          ((mul_nonneg hc2_pos.le (pow_nonneg (div_nonneg (div_nonneg hc1R.le (by positivity)) (by positivity)) 3)).trans hnum_lb)
          hnum_lb (by positivity) hden_ub
        refine (le_trans ?_ hfrac)
        have hKC_ge : B_const ≤ (K_C : ℝ) := (Nat.le_ceil B_const).trans (by exact_mod_cast le_max_right 1 _)
        have hB_pos : 0 < B_const :=
          div_pos (by positivity) (mul_pos hc2_pos (pow_pos (div_pos hc1R (by positivity)) 3))
        have hpow_eq : (Nlen : ℝ) ^ K_D = ((Nlen : ℝ) ^ (3 * dT)) ^ 6 * ((Nlen : ℝ) ^ (3 * d1 * dT)) ^ 3 := by
          dsimp [K_D]; rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
        have hsimp : (partIIEnergyScale (qp.scale / 2) : ℝ) *
            (((c1 : ℝ) / (14 * (cT + 1 : ℝ) ^ 3) ^ d1) / (Nlen : ℝ) ^ (3 * d1 * dT)) ^ 3 /
            (2 * (4229 * 14 * (cT + 1 : ℝ) ^ 3 * (Nlen : ℝ) ^ (3 * dT)) ^ 6) =
            1 / (B_const * (Nlen : ℝ) ^ K_D) := by
          rw [hpow_eq, div_pow, mul_pow]
          dsimp only [B_const]
          field_simp
          simp only [mul_pow]; ring
        rw [hsimp]
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hKC_ge (by positivity))
      have hk_cast : ((f x).2.2.2 : ℝ)⁻¹ = 1 / ((K_C : ℝ) * (Nlen : ℝ) ^ K_D) := by
        rw [inv_eq_one_div]; dsimp only [f, kOut, Nlen]; push_cast; rfl
      rw [hk_cast]
      linarith
    refine ⟨by rw [hf_len]; unfold referenceChainLength; omega, hFieldNorm,
      Nat.mul_pos hKC_pos (pow_pos (Nat.succ_pos _) _), hGap_out, ?_, ?_, hf_len, hf_fields⟩
    · intro hAcc
      rw [hf_A, fixedExchangeHam, ← Emin_le_iff_exists_qubit, hEmin_out]
      exact hThresh.1 (by rw [ha1_val]; exact hYes1 hAcc)
    · intro hRej
      rw [hf_B, fixedExchangeHam, ← le_Emin_iff_forall_qubit, hEmin_out]
      exact hThresh.2.1 (by rw [hb1_val]; exact hNo1 hRej)
  refine ⟨f, hf_poly, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨h1, h2, h3, h4, hYes, _, _, _⟩ := hspec x
    exact ⟨h1, h2, h3, h4, hYes ((cslibVerifierCircuitInputFixedLen_promises V (enc x)).1 ((hV x).1 hx))⟩
  · intro x hx
    obtain ⟨h1, h2, h3, h4, _, hNo, _, _⟩ := hspec x
    exact ⟨h1, h2, h3, h4, hNo ((cslibVerifierCircuitInputFixedLen_promises V (enc x)).2 ((hV x).2 hx))⟩
  · -- Fixed-background / Z-field-only instance encoding property!
    intro x y hxy
    obtain ⟨hlen, hgap_eq, hbg_eq⟩ := cslibVerifierCircuitInputFixedLen_same_partI_setup V params hp hxy
    have sx := hspec x
    have sy := hspec y
    have hlen_n : nPath (rawHNNPhysicalLength (pIn x)) = nPath (rawHNNPhysicalLength (pIn y)) :=
      congrArg nPath hlen
    have hlen_m : nPath (rawHNNPhysicalLength (pIn x)) - 1 = nPath (rawHNNPhysicalLength (pIn y)) - 1 :=
      congrArg (· - 1) hlen_n
    refine ⟨sx.2.2.2.2.2.2.1.trans ((congrArg referenceChainLength hlen_m).trans sy.2.2.2.2.2.2.1.symm), ?_⟩
    intro j
    by_cases hj : j < referenceChainLength (nPath (rawHNNPhysicalLength (pIn y)) - 1)
    · let qy : Fin (referenceChainLength (nPath (rawHNNPhysicalLength (pIn y)) - 1)) := ⟨j, hj⟩
      let qx : Fin (referenceChainLength (nPath (rawHNNPhysicalLength (pIn x)) - 1)) := ⟨j, by rw [hlen_m]; exact hj⟩
      have hfx := sx.2.2.2.2.2.2.2 qx
      have hfy := sy.2.2.2.2.2.2.2 qy
      change (f x).1.getD j (0, 0, 0) = _ at hfx
      change (f y).1.getD j (0, 0, 0) = _ at hfy
      rw [hfx, hfy]
      -- Show the two `partIICompileXYZLongitudinal` outputs agree on every `(j, a)` unless `j % 13 = 0 ∧ a = .Z`
      have hcomp_eq (a : PauliAxis) (hnot : ¬(j % 13 = 0 ∧ a = .Z)) :
          (partIICompileXYZLongitudinal qp.chart qp.rotationBound qp.rotationMinimum qp.scale
            (((rawPartIThreshold params true).value (pIn x)).value -
              ((rawPartIThreshold params false).value (pIn x)).value)
            qp.coefficientBound qp.coefficientMinimum
            ((rawPartIOutputXYZ params true (pIn x)).cast (hpath_succ x)).withoutLongitudinal
            (fun i => ((rawPartIOutputXYZ params true (pIn x)).cast (hpath_succ x)).field i .Z)).1.field qx a =
          (partIICompileXYZLongitudinal qp.chart qp.rotationBound qp.rotationMinimum qp.scale
            (((rawPartIThreshold params true).value (pIn y)).value -
              ((rawPartIThreshold params false).value (pIn y)).value)
            qp.coefficientBound qp.coefficientMinimum
            ((rawPartIOutputXYZ params true (pIn y)).cast (hpath_succ y)).withoutLongitudinal
            (fun i => ((rawPartIOutputXYZ params true (pIn y)).cast (hpath_succ y)).field i .Z)).1.field qy a := by
        rw [hgap_eq]
        -- Transport `x`'s background to `y`'s length using `hlen_m` and `hbg_eq`
        have hbg_cast :
            (((rawPartIOutputXYZ params true (pIn x)).cast (hpath_succ x)).withoutLongitudinal).cast
              (congrArg (· + 1) hlen_m) =
            ((rawPartIOutputXYZ params true (pIn y)).cast (hpath_succ y)).withoutLongitudinal := by
          have h1 : ∀ {n1 n2 : ℕ} (e : n1 = n2) (Q : RationalXYZChain n1),
              (Q.cast e).withoutLongitudinal = Q.withoutLongitudinal.cast e := by
            intro _ _ e _; cases e; rfl
          have hcc : ∀ {n1 n2 n3 : ℕ} (e1 : n1 = n2) (e2 : n2 = n3) (Q : RationalXYZChain n1),
              (Q.cast e1).cast e2 = Q.cast (e1.trans e2) := by
            intro _ _ _ e1 e2 _; subst e1 e2; rfl
          rw [h1, h1, hcc]
          rw [← hbg_eq, h1, hcc]
        have hsupport_transport : ∀ {mx my : ℕ} (hm : mx = my) (δ : ℚ)
            (Hbgx : RationalXYZChain (mx + 1)) (Hbgy : RationalXYZChain (my + 1))
            (hbg : Hbgx.cast (congrArg (· + 1) hm) = Hbgy)
            (ux : Fin (mx + 1) → ℚ) (uy : Fin (my + 1) → ℚ)
            (qx' : Fin (referenceChainLength mx)) (qy' : Fin (referenceChainLength my)),
            qx'.val = qy'.val → qy'.val = j →
            (partIICompileXYZLongitudinal qp.chart qp.rotationBound qp.rotationMinimum qp.scale δ
              qp.coefficientBound qp.coefficientMinimum Hbgx ux).1.field qx' a =
            (partIICompileXYZLongitudinal qp.chart qp.rotationBound qp.rotationMinimum qp.scale δ
              qp.coefficientBound qp.coefficientMinimum Hbgy uy).1.field qy' a := by
          intro mx my hm δ Hbgx Hbgy hbg ux uy qx' qy' hqval hqj
          subst hm
          have hbg' : Hbgx = Hbgy := by simpa [RationalXYZChain.cast] using hbg
          subst hbg'
          have hqeq : qx' = qy' := Fin.ext hqval
          subst hqeq
          refine partIICompileXYZLongitudinal_support _ _ _ _ _ _ _ _ _ _ qx' a fun e => ?_
          by_cases haZ : a = .Z
          · left
            intro heq
            have hv := congrArg Fin.val heq
            change qx'.val = 13 * e.val + 0 at hv
            exact hnot ⟨by omega, haZ⟩
          · exact Or.inr haZ
        exact hsupport_transport hlen_m _ _ _ hbg_cast _ _ qx qy rfl rfl
      exact ⟨hcomp_eq .X (by simp), hcomp_eq .Y (by simp), fun hmod => hcomp_eq .Z (by simp [hmod])⟩
    · have h1 : (f x).1.getD j (0, 0, 0) = (0, 0, 0) :=
        List.getD_eq_default _ _ (by rw [sx.2.2.2.2.2.2.1, hlen_m]; omega)
      have h2 : (f y).1.getD j (0, 0, 0) = (0, 0, 0) :=
        List.getD_eq_default _ _ (by rw [sy.2.2.2.2.2.2.1]; omega)
      rw [h1, h2]; simp

/-- **`PromiseQMA (2/3) (1/3)`-Completeness for Part II (`QMA1D.Statement.fixedExchangeChain`)**. -/
theorem fixedExchangeChain_QMAComplete : FixedExchangeChainIsQMAComplete :=
  ⟨fixedExchangeChain_mem_PromiseQMA, fun enc P hP => fixedExchangeChain_QMAHard enc P hP⟩

end QMA1D.Part2

