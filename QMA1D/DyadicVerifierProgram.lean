import QMA1D.DyadicVerifierEffect
import QMA1D.LocalEnergyAmplification

/-! Executable sampling, repetition count, and decision threshold for a dyadic local Hamiltonian. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def dyadicVerifierSamplingBits (z : List ℤ) : ℕ :=
  let m := (z.map Int.natAbs).sum
  if m≤1 then 0 else (m-1).log2+1

def dyadicVerifierRounds (L a b : ℚ) : ℕ := ⌈(3/((b-a)/(2*L))^2 : ℚ)⌉₊+1

def dyadicVerifierThreshold (m : ℕ) (L a b : ℚ) : ℕ :=
  ⌈((m : ℚ)*((1/2-b/(2*L))+(1/2-a/(2*L)))/2 : ℚ)⌉₊

def dyadicVerifierSelect (z : List ℤ) (x : Fin (2^dyadicVerifierSamplingBits z)) : Option (ℕ × Bool) :=
  (sampleIntegerWeights (z.map Int.natAbs) x.val).map (fun i => (i,decide (z[i]?.getD 0<0)))

theorem dyadicVerifierSamplingBits_spec (z : List ℤ) :
    (z.map Int.natAbs).sum≤2^dyadicVerifierSamplingBits z := by
  let m := (z.map Int.natAbs).sum
  change m ≤ 2^(if m≤1 then 0 else (m-1).log2+1)
  split
  next h => simpa only [pow_zero]
  next h =>
    have h' : m-1<2^((m-1).log2+1) := Nat.lt_log2_self
    omega

theorem dyadicVerifierSamplingBits_upper (z : List ℤ) :
    2^dyadicVerifierSamplingBits z≤2*(z.map Int.natAbs).sum+1 := by
  let m := (z.map Int.natAbs).sum
  change 2^(if m≤1 then 0 else (m-1).log2+1)≤2*m+1
  split
  next h => simp
  next h =>
    have hPos : m-1≠0 := by omega
    rw [pow_succ]
    have hN := Nat.mul_le_mul_right 2 (Nat.log2_self_le hPos)
    exact hN.trans (by omega)

theorem dyadicVerifierNormalization_upper (z : List ℤ) (p : ℕ) :
    let L : ℚ := (2 : ℚ)^dyadicVerifierSamplingBits z/(2 : ℚ)^p
    L≤2*((z.map Int.natAbs).sum : ℚ)/(2 : ℚ)^p+1 := by
  intro L
  have hNat := dyadicVerifierSamplingBits_upper z
  have hRat : ((2^dyadicVerifierSamplingBits z : ℕ) : ℚ)≤((2*(z.map Int.natAbs).sum+1 : ℕ) : ℚ) :=
    Nat.cast_le.mpr hNat
  have hP : (1 : ℚ)≤2^p := one_le_pow₀ (by norm_num)
  change (2 : ℚ)^dyadicVerifierSamplingBits z/(2 : ℚ)^p≤_
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow] at hRat
  calc
    _ ≤ (2*((z.map Int.natAbs).sum : ℚ)+1)/(2 : ℚ)^p := div_le_div_of_nonneg_right hRat (by positivity)
    _ = 2*((z.map Int.natAbs).sum : ℚ)/(2 : ℚ)^p+1/(2 : ℚ)^p := add_div _ _ _
    _ ≤ _ := add_le_add (le_refl _) (div_le_one_of_le₀ hP (by positivity))

noncomputable section

private theorem rat_natCeil_cast (q : ℚ) : ⌈(q : ℝ)⌉₊=⌈q⌉₊ := by
  apply eq_of_forall_ge_iff
  intro n
  simp only [Nat.ceil_le]
  exact_mod_cast (Iff.rfl : q≤(n : ℚ) ↔ q≤(n : ℚ))

private theorem repeatedTestAcceptance_nat_threshold {ι : Type*} [Fintype ι] [DecidableEq ι]
    (E : Matrix ι ι ℂ) (m : ℕ) (T : ℝ) :
    repeatedTestAcceptance E m (⌈T⌉₊ : ℝ)=repeatedTestAcceptance E m T := by
  classical
  unfold repeatedTestAcceptance
  congr 1
  apply Finset.ext
  intro x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  have hCount : binarySuccessCount x=((∑ i, (x i).toNat : ℕ) : ℝ) := by
    simp only [binarySuccessCount,Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by cases x i <;> rfl
  rw [hCount,Nat.cast_le]
  exact Nat.ceil_le

theorem dyadicVerifierRounds_cast (L a b : ℚ) :
    dyadicVerifierRounds L a b = ⌈(3/(((b : ℝ)-a)/(2*(L : ℝ)))^2 : ℝ)⌉₊+1 := by
  unfold dyadicVerifierRounds
  rw [← rat_natCeil_cast]
  push_cast
  rfl

theorem dyadicVerifierProgram_promises_of_bits_rounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (z : List ℤ) (p : ℕ) (P : Fin z.length → Matrix ι ι ℂ) {a b : ℚ}
    (hab : a<b) (hP : ∀ i, (P i).IsHermitian ∧ opNorm (P i)≤1) (bits m : ℕ)
    (hTotal : (z.map Int.natAbs).sum ≤ 2^bits)
    (hEnough : dyadicVerifierRounds ((2 : ℚ)^bits/(2 : ℚ)^p) a b ≤ m) :
    let L : ℚ := (2 : ℚ)^bits/(2 : ℚ)^p
    let T := dyadicVerifierThreshold m L a b
    let e : Fin (z.map Int.natAbs).length ≃ Fin z.length := finCongr (List.length_map Int.natAbs)
    let H := ∑ i : Fin z.length, ((((z[i.val] : ℝ)/(2 : ℝ)^p) : ℝ) : ℂ) • P i
    let E := sampledLocalEffect (z.map Int.natAbs) (2^bits)
      (fun i => signedPauliTest (if z[(e i).val]<0 then -1 else 1) (P (e i))) (((1/2 : ℝ) : ℂ) • 1)
    let A := repeatedTestAcceptance E m T
    (Emin H≤(a : ℝ) → ∃ v : (Fin m → ι) → ℂ, vecNormSq v=1 ∧ (2/3 : ℝ)≤rayleigh A v) ∧
    ((b : ℝ)≤Emin H → ∀ v : (Fin m → ι) → ℂ, vecNormSq v=1 → rayleigh A v≤1/3) := by
  intro L T e H E A
  have hL : 0<(L : ℝ) := by dsimp only [L]; push_cast; positivity
  have hL' : 0<L := Rat.cast_pos.mp hL
  have hGap : (a : ℝ)<(b : ℝ) := Rat.cast_lt.mpr hab
  have hM : 0<m := (Nat.succ_pos _).trans_le hEnough
  have hHerm : H.IsHermitian := by
    unfold H
    rw [Matrix.IsHermitian,Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => ((hP i).1.smul (Complex.conj_ofReal _)).eq
  have hNorm : opNorm H≤(L : ℝ) := by
    have hZ : (∑ i : Fin z.length, |(z[i.val] : ℝ)|)≤(2 : ℝ)^bits := by
      have hh : (∑ i : Fin z.length, z[i.val].natAbs)=(z.map Int.natAbs).sum := by
        rw [← List.sum_ofFn]
        change (List.ofFn (Int.natAbs ∘ (fun i : Fin z.length => z[i.val]))).sum=_
        rw [← List.map_ofFn,List.ofFn_getElem]
      have hN : (∑ i : Fin z.length, z[i.val].natAbs)≤2^bits := hh.trans_le hTotal
      have hR : ((∑ i : Fin z.length, z[i.val].natAbs : ℕ) : ℝ)≤((2^bits : ℕ) : ℝ) := Nat.cast_le.mpr hN
      simpa only [Nat.cast_sum,Nat.cast_natAbs,Int.cast_abs,Nat.cast_pow,Nat.cast_ofNat] using hR
    calc
      _ ≤ ∑ i : Fin z.length, |(z[i.val] : ℝ)/(2 : ℝ)^p| := by
        refine (operatorNorm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (operatorNorm_smul_le _ _).trans ?_
        rw [Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hP i).2
      _ ≤ _ := by
        simp_rw [abs_div,abs_of_nonneg (by positivity : 0≤(2 : ℝ)^p),← Finset.sum_div]
        dsimp only [L]
        push_cast
        exact div_le_div_of_nonneg_right hZ (show 0≤(2 : ℝ)^p by positivity)
  have hE : E=localEnergyTestEffect H (L : ℝ) := by
    have h := sampledLocalEffect_signedPauli z p bits hTotal P
    simpa only [L,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat] using h
  let d := ((b : ℝ)-a)/(2*(L : ℝ))
  have hd : 0<d := div_pos (sub_pos.mpr hGap) (by positivity)
  have hceil : ⌈(3/d^2 : ℝ)⌉₊+1 ≤ m := by
    rw [← show dyadicVerifierRounds L a b = ⌈(3/d^2 : ℝ)⌉₊+1 from dyadicVerifierRounds_cast L a b]
    exact hEnough
  have hLower : 3/d^2≤(m : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (Nat.le_succ _).trans hceil)
  have hProd : 3≤(m : ℝ)*d^2 := (div_le_iff₀ (sq_pos_of_pos hd)).mp hLower
  have hT : T=⌈repeatedTestThreshold m (1/2-(b : ℝ)/(2*(L : ℝ))) (1/2-(a : ℝ)/(2*(L : ℝ)))⌉₊ := by
    dsimp only [T,dyadicVerifierThreshold,repeatedTestThreshold]
    rw [← rat_natCeil_cast]
    push_cast
    rfl
  have hResult := localEnergyTest_amplified_at H hHerm hL hNorm hGap m hM hProd
  dsimp only at hResult
  unfold A
  rw [hE,hT,repeatedTestAcceptance_nat_threshold]
  exact hResult

theorem dyadicVerifierProgram_promises_of_rounds {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (z : List ℤ) (p : ℕ) (P : Fin z.length → Matrix ι ι ℂ) {a b : ℚ}
    (hab : a<b) (hP : ∀ i, (P i).IsHermitian ∧ opNorm (P i)≤1) (m : ℕ)
    (hEnough : dyadicVerifierRounds ((2 : ℚ)^dyadicVerifierSamplingBits z/(2 : ℚ)^p) a b ≤ m) :
    let bits := dyadicVerifierSamplingBits z
    let L : ℚ := (2 : ℚ)^bits/(2 : ℚ)^p
    let T := dyadicVerifierThreshold m L a b
    let e : Fin (z.map Int.natAbs).length ≃ Fin z.length := finCongr (List.length_map Int.natAbs)
    let H := ∑ i : Fin z.length, ((((z[i.val] : ℝ)/(2 : ℝ)^p) : ℝ) : ℂ) • P i
    let E := sampledLocalEffect (z.map Int.natAbs) (2^bits)
      (fun i => signedPauliTest (if z[(e i).val]<0 then -1 else 1) (P (e i))) (((1/2 : ℝ) : ℂ) • 1)
    let A := repeatedTestAcceptance E m T
    (Emin H≤(a : ℝ) → ∃ v : (Fin m → ι) → ℂ, vecNormSq v=1 ∧ (2/3 : ℝ)≤rayleigh A v) ∧
    ((b : ℝ)≤Emin H → ∀ v : (Fin m → ι) → ℂ, vecNormSq v=1 → rayleigh A v≤1/3) :=
  dyadicVerifierProgram_promises_of_bits_rounds z p P hab hP _ m
    (dyadicVerifierSamplingBits_spec z) hEnough

theorem dyadicVerifierProgram_promises {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (z : List ℤ) (p : ℕ) (P : Fin z.length → Matrix ι ι ℂ) {a b : ℚ}
    (hab : a<b) (hP : ∀ i, (P i).IsHermitian ∧ opNorm (P i)≤1) :
    let bits := dyadicVerifierSamplingBits z
    let L : ℚ := (2 : ℚ)^bits/(2 : ℚ)^p
    let m := dyadicVerifierRounds L a b
    let T := dyadicVerifierThreshold m L a b
    let e : Fin (z.map Int.natAbs).length ≃ Fin z.length := finCongr (List.length_map Int.natAbs)
    let H := ∑ i : Fin z.length, ((((z[i.val] : ℝ)/(2 : ℝ)^p) : ℝ) : ℂ) • P i
    let E := sampledLocalEffect (z.map Int.natAbs) (2^bits)
      (fun i => signedPauliTest (if z[(e i).val]<0 then -1 else 1) (P (e i))) (((1/2 : ℝ) : ℂ) • 1)
    let A := repeatedTestAcceptance E m T
    (m : ℝ)≤3/(((b : ℝ)-a)/(2*(L : ℝ)))^2+2 ∧
    (Emin H≤(a : ℝ) → ∃ v : (Fin m → ι) → ℂ, vecNormSq v=1 ∧ (2/3 : ℝ)≤rayleigh A v) ∧
    ((b : ℝ)≤Emin H → ∀ v : (Fin m → ι) → ℂ, vecNormSq v=1 → rayleigh A v≤1/3) := by
  intro bits L m T e H E A
  refine ⟨?_,dyadicVerifierProgram_promises_of_rounds z p P hab hP m le_rfl⟩
  unfold m
  rw [dyadicVerifierRounds_cast,Nat.cast_succ]
  linarith only [Nat.ceil_lt_add_one (by positivity : 0≤3/(((b : ℝ)-a)/(2*(L : ℝ)))^2)]

end
end QMA1D
