import QMA1D.BinaryHNNSetup
import QMA1D.BinaryHNNClockCount
import QMA1D.BinaryHNNGroupedBond

/-! End-to-end binary computation of all coefficients and thresholds of the HNN instance. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure BinaryHNNInput (L : ℕ) where
  lower : BinaryRational
  upper : BinaryRational
  gap : BinaryRational
  bond : Fin ((L-2)+1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat

def binaryHNNCompile {w : ℕ} (hw : 2≤w) (ancillas : ℕ) (g : FiniteAdjacentCircuit w) :
    BinaryHNNInput (2*w*(g.length+1)) × ℕ :=
  let r := g.length+1
  let L := 2*w*r
  let N := hnnCompiledClockCountWithWork w r
  let S := binaryHNNSetup L N.1
  let G := binaryHNNGateTable g S.1.precision
  have hL : 2≤L := (by omega : 2≤2*w).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos g.length))
  let gates (e : Fin ((L-2)+1)) := G.1 (Fin.cast (by change (L-2)+1=L-1; omega) e)
  let R := eagerFiniteVector fun e : Fin ((L-2)+1) => eagerFiniteMatrix (Matrix.of fun y x =>
    (binaryHNNGroupedExpression w ancillas (L-2) S.1.legality S.1.propagation S.1.scale (gates e) e y x).run)
  (⟨S.1.lower,S.1.upper,S.1.gap,fun e y x => (R e y x).1⟩,
    N.2+S.2+G.2+(∑ e, ∑ y, ∑ x, ((R e y x).2+1))+L+g.length+1)

def binaryHNNCompileBudget (L N p gates : ℕ) : ℕ :=
  let w := L+N+18
  let W := binaryHNNWidth w+p+1
  hnnCompiledClockCountBudget L+binaryHNNSetupBudget L N w+
    (binaryRationalSqrtDyadicBudget 2 p+32*L*(L+gates+1))+
    L*(64*64*(1016*stepBudget (508*(W+1))+3))+L+gates+1

attribute [local irreducible] binaryHNNSetup binaryHNNGateTable binaryHNNGroupedExpression
  hnnCompiledClockCountWithWork hnnCompileDyadicBond

theorem binaryHNNCompile_spec {w : ℕ} (hw : 2≤w) (ancillas : ℕ) (g : FiniteAdjacentCircuit w) :
    let L := 2*w*(g.length+1)
    let N := (hnnCompiledClockTrace w (g.length+1)).length+1
    let p := hnnCompileGatePrecision L N
    let T := hnnCompileRationalThresholds L N
    let R := binaryHNNCompile hw ancillas g
    let v := L+N+18
    let W := binaryHNNWidth v
    (R.1.lower.Canonical ∧ R.1.lower.value=T.1) ∧ (R.1.upper.Canonical ∧ R.1.upper.value=T.2) ∧
    (R.1.gap.Canonical ∧ R.1.gap.value=T.2-T.1 ∧ RatFitsBits (4*(20*(W+1)+1)) R.1.gap.value) ∧
    (∀ e, (R.1.bond e).map BinaryGaussianRat.value=hnnCompileDyadicBond hw ancillas g e) ∧
    (∀ e y x, ((R.1.bond e) y x).re.Canonical ∧ ((R.1.bond e) y x).im.Canonical) ∧
    R.2≤binaryHNNCompileBudget L N p g.length := by
  intro L N p T Out v W
  let r := g.length+1
  let P := hnnCompiledClockCountWithWork w r
  let S := binaryHNNSetup L P.1
  let G := binaryHNNGateTable g S.1.precision
  have hL : 2≤L := (by omega : 2≤2*w).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos g.length))
  have hCast : (L-2)+1=2*w*(g.length+1)-1 := by change (L-2)+1=L-1; omega
  let gate (e : Fin ((L-2)+1)) := G.1 (Fin.cast hCast e)
  let R (e : Fin ((L-2)+1)) (y x : Fin 64) :=
    (binaryHNNGroupedExpression w ancillas (L-2) S.1.legality S.1.propagation S.1.scale (gate e) e y x).run
  obtain ⟨hNe,hN,hPC⟩ := hnnCompiledClockCountWithWork_spec w r
  have hN' : P.1=N := hNe
  have hS : S=binaryHNNSetup L N := congrArg (binaryHNNSetup L) hN'
  obtain ⟨hJ,hD,hScale,hp',ha,hb,hg,hSC⟩ := binaryHNNSetup_spec L N
  have hJ' : S.1.propagation.Canonical ∧ S.1.propagation.value=hnnCompilePropagationWeight L ∧
      RatFitsBits W S.1.propagation.value := hS.symm ▸ hJ
  have hD' : S.1.legality.Canonical ∧ S.1.legality.value=hnnCompileParentWeight L N ∧ RatFitsBits W S.1.legality.value :=
    hS.symm ▸ hD
  have hScale' : S.1.scale.Canonical ∧ S.1.scale.value=(2*hnnCompileNormalizer L N)⁻¹ ∧ RatFitsBits W S.1.scale.value :=
    hS.symm ▸ hScale
  have hp : S.1.precision=p := hS.symm ▸ hp'.1
  have hα : S.1.lower.Canonical ∧ S.1.lower.value=T.1 := hS.symm ▸ ⟨ha.1,ha.2.1⟩
  have hβ : S.1.upper.Canonical ∧ S.1.upper.value=T.2 := hS.symm ▸ ⟨hb.1,hb.2.1⟩
  have hδ : S.1.gap.Canonical ∧ S.1.gap.value=T.2-T.1 ∧ RatFitsBits (4*(20*(W+1)+1)) S.1.gap.value := hS.symm ▸ hg
  let Z := W+p+1
  have hWZ : W≤Z := by dsimp only [Z]; omega
  have hG (e i j) : (gate e i j).fits Z := by
    have h := binaryHNNGateTable_bits g S.1.precision (Fin.cast hCast e) i j
    have hpZ : S.1.precision+1≤Z := by dsimp only [Z]; omega
    exact BinaryGaussianRat.fits_mono h hpZ
  have hE (e y x) := binaryHNNGroupedExpression_spec w ancillas (L-2) S.1.legality S.1.propagation
    S.1.scale gate e y x Z (by dsimp only [Z]; omega) ⟨hD'.1,ratFitsBits_mono hWZ hD'.2.2⟩
    ⟨hJ'.1,ratFitsBits_mono hWZ hJ'.2.2⟩ ⟨hScale'.1,ratFitsBits_mono hWZ hScale'.2.2⟩ (hG e)
  have hGate (i) : (gate i).map BinaryGaussianRat.value=hnnDyadicGateSchedule g p (Fin.cast hCast i) := by
    rw [← hp]
    exact binaryHNNGateTable_exact g S.1.precision _
  simp only [Out,binaryHNNCompile,eagerFiniteVector_eq,eagerFiniteMatrix_apply,Matrix.of_apply]
  refine ⟨hα,hβ,hδ,fun e => ?_,fun e y x => ⟨(hE e y x).2.1.1.1,(hE e y x).2.1.2.1⟩,?_⟩
  · ext y x : 1
    change (R e y x).1.value=_
    refine (hE e y x).1.trans ?_
    simp only [hScale'.2.1,hJ'.2.1,hD'.2.1,hGate,hnnCompileDyadicBond,L,N,p]
  · have hSz : S.2≤binaryHNNSetupBudget L N v := hS.symm ▸ hSC
    have hGC : G.2≤binaryRationalSqrtDyadicBudget 2 p+32*L*(L+g.length+1) := by
      have h := binaryHNNGateTable_cost g S.1.precision
      change G.2≤_ at h
      exact h.trans (by
        rw [hp]
        apply Nat.add_le_add_left
        apply Nat.mul_le_mul_left
        have hW : w≤L := (by omega : w≤2*w).trans (Nat.le_mul_of_pos_right (2*w) (Nat.succ_pos g.length))
        omega)
    let price := 1016*stepBudget (508*(Z+1))+3
    have hEntry (e y x) : (R e y x).2+1≤price := Nat.add_le_add_right (hE e y x).2.2 1
    have hRow (e y) : (∑ x : Fin 64, ((R e y x).2+1))≤64*price := by
      calc
        _ ≤ ∑ _ : Fin 64, price := Finset.sum_le_sum (fun x _ => hEntry e y x)
        _ = _ := by simp
    have hMatrix (e) : (∑ y : Fin 64, ∑ x : Fin 64, ((R e y x).2+1))≤64*(64*price) := by
      calc
        _ ≤ ∑ _ : Fin 64, (64*price) := Finset.sum_le_sum (fun y _ => hRow e y)
        _ = _ := by simp
    have hWrite : (∑ e, ∑ y : Fin 64, ∑ x : Fin 64, ((R e y x).2+1))≤L*(64*64*price) := by
      calc
        _ ≤ ∑ _ : Fin ((L-2)+1), (64*(64*price)) := Finset.sum_le_sum (fun e _ => hMatrix e)
        _ ≤ L*(64*64*price) := by
          simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (show (L-2)+1≤L from by omega)
    change P.2+S.2+G.2+(∑ e, ∑ y : Fin 64, ∑ x : Fin 64, ((R e y x).2+1))+L+g.length+1≤_
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hPC hSz) hGC) hWrite) L) g.length) 1

end QMA1D
