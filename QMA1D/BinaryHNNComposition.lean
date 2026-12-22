import QMA1D.BinaryComposedReduction
import QMA1D.BinaryHNNPolynomial

/-! Feed the binary eight-state compiler into a certified binary coefficient reduction. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev BinaryHNNMap :=
  ∀ {n : ℕ}, 2≤n → BinaryRational → BinaryRational → BinaryRational →
    (Fin (n-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat) →
    BinaryFixedExchangeInstance (referenceChainLength (nPath n-1)) × ℕ

abbrev ExactRationalHNNMap :=
  ∀ {n : ℕ}, 2≤n → ℚ → ℚ → (Fin (n-1) → Matrix (Fin 64) (Fin 64) GaussianRat) →
    RationalXYZChain (referenceChainLength (nPath n-1)) × (ℚ × ℚ)

def binaryHNNMapOfVerifier {w : ℕ} (f : BinaryHNNMap) (hw : 2≤w) (ancillas : ℕ) (g : FiniteAdjacentCircuit w) :
    BinaryFixedExchangeInstance (referenceChainLength (nPath (2*w*(g.length+1))-1)) × ℕ :=
  let L := 2*w*(g.length+1)
  let R := binaryHNNCompile hw ancillas g
  have hL : 2≤L := (by omega : 2≤2*w).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos g.length))
  let H (e : Fin (L-1)) := R.1.bond (Fin.cast (show L-1=(L-2)+1 by omega) e)
  let Q := f hL R.1.gap R.1.lower R.1.upper H
  (Q.1,R.2+Q.2+1)

def rationalHNNMapOfVerifier {w : ℕ} (f : ExactRationalHNNMap) (hw : 2≤w) (ancillas : ℕ) (g : FiniteAdjacentCircuit w) :
    RationalXYZChain (referenceChainLength (nPath (2*w*(g.length+1))-1)) × (ℚ × ℚ) :=
  let L := 2*w*(g.length+1)
  let N := (hnnCompiledClockTrace w (g.length+1)).length+1
  let T := hnnCompileRationalThresholds L N
  have hL : 2≤L := (by omega : 2≤2*w).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos g.length))
  let H (e : Fin (L-1)) := hnnCompileDyadicBond hw ancillas g (Fin.cast (show L-1=(L-2)+1 by omega) e)
  f hL T.1 T.2 H

def BinaryHNNMap.Certified (f : BinaryHNNMap) (r : ExactRationalHNNMap) : Prop :=
  ∃ A D : ℕ, ∀ (x : PartIRationalSize) (w u : ℕ) (g a b : BinaryRational)
      (H : Fin (x.length-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat),
    g.Canonical → g.value=x.gap → b.value-a.value=x.gap →
    (a.Canonical ∧ RatFitsBits u a.value) → (b.Canonical ∧ RatFitsBits u b.value) →
    (∀ e i j, (H e i j).fits w) →
    let R := f x.length_ge g a b H
    let Q := r x.length_ge a.value b.value (fun e => (H e).map BinaryGaussianRat.value)
    R.1.chain.value=Q.1 ∧ (R.1.lower.value,R.1.upper.value)=Q.2 ∧
      R.1.lower.Canonical ∧ R.1.upper.Canonical ∧
      (∀ i a, (R.1.chain.field i a).Canonical) ∧ (∀ i a, (R.1.chain.exchange i a).Canonical) ∧
      R.2≤A*(binaryComposeXYZSize (x,w,u)+1)^D

theorem hnnRationalThresholdGap (L N : ℕ) (hN : 0<N) :
    let T := hnnCompileRationalThresholds L N
    0<T.2-T.1 ∧ T.2-T.1≤1 := by
  intro T
  let B := hnnCompileNormalizer L N
  have hB : 1≤B := one_le_pow₀ (by norm_num : (1:ℚ)≤2)
  have hNq : (1:ℚ)≤N := by exact_mod_cast hN
  have hN0 : (0:ℚ)<N := zero_lt_one.trans_le hNq
  have hB0 : 0<B := zero_lt_one.trans_le hB
  have hGap : T.2-T.1=1/(48*(N:ℚ)*B) := by
    change (5/(12*(N:ℚ))-1/(48*(N:ℚ)))/(2*B)-(1/(3*(N:ℚ))+1/(48*(N:ℚ)))/(2*B)=_
    field_simp [hB0.ne',hN0.ne']
    ring
  rw [hGap]
  refine ⟨by positivity,div_le_one_of_le₀ ?_ (by positivity)⟩
  calc
    _ ≤ (48 : ℚ)*1*1 := by norm_num
    _ ≤ _ := by gcongr

theorem hnnBinaryCompositionBudget_polynomial (a b d e K : ℕ) :
    PolynomialResourceBound (fun i : ℕ × ℕ => i.1+i.2) (fun i =>
      let n := 2*i.1*(i.2+1)
      let w := K*(n.log2+1)
      a*(i.1+i.2+1)^d+b*(n+w+(n+(2*w+1))+w+1)^e+1) := by
  let input (i : ℕ × ℕ) := i.1+i.2
  have h₁ : PolynomialResourceBound input (fun i => i.1) :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input; omega)
  have h₂ : PolynomialResourceBound input (fun i => i.2) :=
    PolynomialResourceBound.linear 1 (by intro i; unfold input; omega)
  change PolynomialResourceBound input _
  dsimp only
  solve_polynomial_resource

attribute [local irreducible] binaryHNNCompile hnnCompileDyadicBond

theorem binaryHNNMapOfVerifier_spec (f : BinaryHNNMap) (r : ExactRationalHNNMap) (hf : f.Certified r) :
    ∃ c d : ℕ, ∀ {w : ℕ} (hw : 2≤w) (ancillas : ℕ) (g : FiniteAdjacentCircuit w),
      let R := binaryHNNMapOfVerifier f hw ancillas g
      let Q := rationalHNNMapOfVerifier r hw ancillas g
      R.1.chain.value=Q.1 ∧ (R.1.lower.value,R.1.upper.value)=Q.2 ∧ R.1.lower.Canonical ∧ R.1.upper.Canonical ∧
        (∀ i a, (R.1.chain.field i a).Canonical) ∧ (∀ i a, (R.1.chain.exchange i a).Canonical) ∧
        R.2≤c*(w+g.length+1)^d := by
  obtain ⟨a,d,hHCost⟩ := binaryHNNCompile_polynomial_work
  obtain ⟨K,hHSize⟩ := binaryHNNCompile_encoding
  obtain ⟨b,e,hCompose⟩ := hf
  obtain ⟨c,k,hCost⟩ := hnnBinaryCompositionBudget_polynomial a b d e K
  refine ⟨c,k,?_⟩
  intro w hw anc g Out Q
  let L := 2*w*(g.length+1)
  let N := (hnnCompiledClockTrace w (g.length+1)).length+1
  let t := hnnCompileRationalThresholds L N
  let R := binaryHNNCompile hw anc g
  have hL : 2≤L := (by omega : 2≤2*w).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos g.length))
  have hx : L-1=(L-2)+1 := by omega
  let H (i : Fin (L-1)) := R.1.bond (Fin.cast hx i)
  let V := K*(L.log2+1)
  obtain ⟨hRa,hRb,hRg,hRe,_,_⟩ := binaryHNNCompile_spec hw anc g
  obtain ⟨hRF,hRaF,hRbF,hRgF⟩ := hHSize hw anc g
  have hGa : R.1.gap.value=t.2-t.1 := hRg.2.1
  have hTa : R.1.lower.value=t.1 := hRa.2
  have hTb : R.1.upper.value=t.2 := hRb.2
  obtain ⟨hδpos,hδle⟩ := hnnRationalThresholdGap L N (Nat.succ_pos _)
  let x : PartIRationalSize := ⟨L,hL,t.2-t.1,hδpos,hδle⟩
  let Z := f hL R.1.gap R.1.lower R.1.upper H
  let X := r hL R.1.lower.value R.1.upper.value (fun i => (H i).map BinaryGaussianRat.value)
  have hH (i j k) : (H i j k).fits V := hRF (Fin.cast hx i) j k
  have hH' : (fun i => (H i).map BinaryGaussianRat.value)=
      (fun i => hnnCompileDyadicBond hw anc g (Fin.cast hx i)) := funext (fun i => hRe (Fin.cast hx i))
  obtain ⟨hQ,hT,hQa,hQb,hQf,hQe,hQC⟩ := hCompose x V V R.1.gap R.1.lower R.1.upper H
    hRg.1 hGa (by rw [hTa,hTb]) ⟨hRa.1,hRaF⟩ ⟨hRb.1,hRbF⟩ hH
  have hX : X=Q := by
    change r hL R.1.lower.value R.1.upper.value (fun i => (H i).map BinaryGaussianRat.value)=
      r hL t.1 t.2 (fun i => hnnCompileDyadicBond hw anc g (Fin.cast hx i))
    rw [hTa,hTb,hH']
  refine ⟨hQ.trans (congrArg Prod.fst hX),hT.trans (congrArg Prod.snd hX),hQa,hQb,hQf,hQe,?_⟩
  have hH := hHCost hw anc g
  have hBit : rationalInputBits L (t.2-t.1)≤L+(2*V+1) :=
    rationalInputBits_le_of_fits L (hGa ▸ hRgF)
  have hSize : binaryComposeXYZSize (x,V,V)≤L+V+(L+(2*V+1))+V := by
    change L+V+rationalInputBits L (t.2-t.1)+V≤_
    exact Nat.add_le_add_right (Nat.add_le_add_left hBit _) _
  have hZ : Z.2≤b*(binaryComposeXYZSize (x,V,V)+1)^e := hQC
  have hQCost := hZ.trans (Nat.mul_le_mul_left b (Nat.pow_le_pow_left (Nat.succ_le_succ hSize) e))
  change R.2+Z.2+1≤_
  exact (Nat.add_le_add_right (Nat.add_le_add hH hQCost) 1).trans (hCost (w,g.length))

end QMA1D
