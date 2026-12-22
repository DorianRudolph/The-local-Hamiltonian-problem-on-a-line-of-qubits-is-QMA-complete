import QMA1D.CslibXYZRuntime

/-! The two independent coin registers used by the runtime selector implement
the exact signed-Pauli sampling effect. -/

namespace QMA1D.PromiseStatement

open Matrix Finset

noncomputable section

private theorem sum_under_cutoff {ι : Type*} (D w : ℕ) (h : w≤D)
    (A F : Matrix ι ι ℂ) :
    (∑ u : Fin D, if u.val<w then A else F) = (D : ℂ) • F+(w : ℂ) • (A-F) := by
  have f (u : Fin D) : (if u.val<w then A else F) = F+if u.val<w then A-F else 0 := by
    split_ifs <;> abel
  simp_rw [f,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    ← Finset.sum_filter]
  have hc : (univ.filter fun u : Fin D => u.val<w).card=w := by
    let e : Fin w ≃ {u : Fin D // u.val<w} :=
      ⟨fun i => ⟨i.castLE h,i.isLt⟩,fun i => ⟨i.val.val,i.property⟩,
        fun i => Fin.ext rfl,fun i => Subtype.ext (Fin.ext rfl)⟩
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr e).symm.trans (Fintype.card_fin w)
  rw [Finset.sum_const,hc,← Nat.cast_smul_eq_nsmul ℂ,← Nat.cast_smul_eq_nsmul ℂ]

/-- Sample a slot and a grid value. The grid cutoff supplies the weight of the
selected slot. Outside the table and above the cutoff the fallback is used. -/
def xyzSlotEffect {ι : Type*} (weights : List ℕ) (p q : ℕ)
    (A : Fin weights.length → Matrix ι ι ℂ) (F : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (((2^(q+p) : ℕ) : ℂ)⁻¹) • ∑ j : Fin (2^q), ∑ u : Fin (2^p),
    if h : j.val<weights.length then if u.val<weights[j.val] then A ⟨j.val,h⟩ else F else F

private theorem xyzSlotEffect_eq {ι : Type*} (weights : List ℕ) (p q : ℕ)
    (hLen : weights.length≤2^q)
    (hWeights : ∀ i : Fin weights.length, weights[i.val]≤2^p)
    (hTotal : weights.sum≤2^(q+p))
    (A : Fin weights.length → Matrix ι ι ℂ) (F : Matrix ι ι ℂ) :
    xyzSlotEffect weights p q A F = sampledLocalEffect weights (2^(q+p)) A F := by
  let D := (2 : ℕ)^p
  let B := (2 : ℕ)^q
  let K := (2 : ℕ)^(q+p)
  have hK : 0<K := by positivity
  have hKc : (K : ℂ)≠0 := by exact_mod_cast hK.ne'
  let tail (j : Fin B) : Matrix ι ι ℂ :=
    if h : j.val<weights.length then ((weights[j.val] : ℕ) : ℂ) • (A ⟨j.val,h⟩-F) else 0
  have hInner (j : Fin B) : (∑ u : Fin D,
      if h : j.val<weights.length then if u.val<weights[j.val] then A ⟨j.val,h⟩ else F else F) =
        (D : ℂ) • F+tail j := by
    by_cases hj : j.val<weights.length
    · simpa only [hj,dite_true,tail] using
        sum_under_cutoff D weights[j.val] (hWeights ⟨j.val,hj⟩) (A ⟨j.val,hj⟩) F
    · simp [hj,tail,Nat.cast_smul_eq_nsmul]
  let emb : Fin weights.length ↪ Fin B := Fin.castLEEmb hLen
  have hSum : (∑ j, tail j) = ∑ i : Fin weights.length, (weights[i.val] : ℂ) • (A i-F) := by
    have hSupport : ∑ j ∈ (univ.map emb), tail j = ∑ j, tail j := by
      apply sum_subset (subset_univ _)
      intro j _ hj
      have h : ¬j.val<weights.length := by
        intro hx
        exact hj (Finset.mem_map.mpr ⟨⟨j.val,hx⟩,mem_univ _,Fin.ext rfl⟩)
      simp [tail,h]
    rw [← hSupport,sum_map]
    apply sum_congr rfl
    intro i _
    have hi : (emb i).val=i.val := rfl
    simp only [tail,hi,i.isLt,dite_true]
  have hMul : (B : ℂ)*(D : ℂ)=(K : ℂ) := by
    exact_mod_cast (pow_add (2 : ℕ) q p).symm
  change (K : ℂ)⁻¹ • (∑ j : Fin B, ∑ u : Fin D, _) = _
  simp_rw [hInner]
  rw [sum_add_distrib,hSum,sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,hMul,
    smul_add,smul_smul,inv_mul_cancel₀ hKc,one_smul,Finset.smul_sum,
    sampledLocalEffect_eq weights K hK hTotal]
  rw [add_comm]
  apply congrArg (·+F)
  apply sum_congr rfl
  intro i _
  rw [smul_smul,div_eq_mul_inv,mul_comm]

/-- Two-register coin sampling for the exact dyadic XYZ chain. -/
def xyzRuntimeEffect {n : ℕ} (H : DyadicXYZChain n) (q : ℕ) : Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ :=
  let z := H.coefficientList
  let ws := z.map Int.natAbs
  let e : Fin ws.length ≃ Fin z.length := finCongr (List.length_map Int.natAbs)
  xyzSlotEffect ws H.exponent q
    (fun j => signedPauliTest (if z[(e j).val]<0 then -1 else 1) (H.measurementTerm (e j))) (((1/2 : ℝ) : ℂ) • 1)

theorem xyzSlotNormalization_bounds (l : ℕ) :
    (6*l+1 : ℕ)<2^xyzSelectorBits l ∧ xyzSlotNormalization l≤(24*l+5 : ℕ) := by
  have hPos : 6*l+1≠0 := by omega
  have hUpper := Nat.mul_le_mul_right 2 (Nat.log2_self_le hPos)
  constructor
  · exact Nat.lt_log2_self
  · unfold xyzSlotNormalization xyzSelectorBits
    rw [pow_succ]
    have hn : (2 : ℕ)^(6*l+1).log2*2≤24*l+5 := by omega
    exact_mod_cast hn

private theorem runtimeRounds_sufficient {l : ℕ} {a b L : ℚ} (hl : 0<l) (hL : 0<L)
    (hBound : L≤(24*l+5 : ℕ)) (hGap : 1/(l : ℚ)≤b-a) :
    dyadicVerifierRounds L a b≤openXYZRoundsForLength l := by
  have hd : (0 : ℝ)<(b : ℝ)-a := by
    exact sub_pos.mpr (Rat.cast_lt.mpr (sub_pos.mp (lt_of_lt_of_le (by positivity) hGap)))
  have hGap' : 1/(l : ℝ)≤(b : ℝ)-a := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast,Rat.cast_sub] using (Rat.cast_le (K := ℝ)).mpr hGap
  have hl' : 0<(l : ℝ) := by exact_mod_cast hl
  have hr : 1/((b : ℝ)-a)≤(l : ℝ) := by
    apply (div_le_iff₀ hd).mpr
    have hx := (div_le_iff₀ hl').mp hGap'
    rwa [mul_comm] at hx
  have hBound' : (L : ℝ)≤24*(l : ℝ)+5 := by exact_mod_cast hBound
  have hL' : 0<(L : ℝ) := Rat.cast_pos.mpr hL
  have hm := mul_le_mul hBound' hr (one_div_nonneg.mpr hd.le) (by positivity : 0≤24*(l : ℝ)+5)
  have hs := pow_le_pow_left₀ (mul_nonneg hL'.le (one_div_nonneg.mpr hd.le)) hm 2
  have he : 3/(((b : ℝ)-a)/(2*(L : ℝ)))^2 = 12*((L : ℝ)*(1/((b : ℝ)-a)))^2 := by
    field_simp [hd.ne',hL'.ne'] <;> ring
  let M := 12*(24*l+5)^2*l^2
  have hR : 3/(((b : ℝ)-a)/(2*(L : ℝ)))^2≤(M : ℝ) := by
    rw [he,mul_pow]
    rw [mul_pow,mul_pow] at hs
    have hx := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ)≤12)
    dsimp only [M]
    push_cast
    linarith only [hx]
  rw [dyadicVerifierRounds_cast]
  have hCeil := Nat.ceil_le.mpr hR
  exact (Nat.add_le_add_right hCeil 1).trans (show M+1≤openXYZRoundsForLength l by
    dsimp only [M,openXYZRoundsForLength]
    omega)

/-- The effect computed by the runtime slot scheme obeys both energy
promises at the common repetition count. -/
theorem xyzRuntimeEffect_promises {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) :
    let l := (encOpenXYZBits x).length
    let Q := H.onMesh l
    let m := openXYZRoundsForLength l
    let T := dyadicVerifierThreshold m (xyzSlotNormalization l) a b
    let E := repeatedTestAcceptance (xyzRuntimeEffect Q (xyzSelectorBits l)) m T
    (Emin (xyzHam H)≤(a : ℝ) → ∃ v, vecNormSq v=1 ∧ (2/3 : ℝ)≤rayleigh E v) ∧
    ((b : ℝ)≤Emin (xyzHam H) → ∀ v, vecNormSq v=1 → rayleigh E v≤1/3) := by
  intro l Q m T E
  let z := Q.coefficientList
  let q := xyzSelectorBits l
  have he : Q.exponent=l := rfl
  have hMesh : Q.toXYZ=H.interpret := h.onMesh_of_tape_le (openXYZTape_le_bits x)
  have hn : n≤l := h.sites_le_bits
  have hGrid : ∀ i : Fin z.length, z[i.val].natAbs≤2^l := by
    intro i
    let t := (xyzPauliTermIndex n).symm (Fin.cast (by simp [z,DyadicXYZChain.coefficientList]) i)
    have hc : |xyzTermCoefficient Q.toXYZ t|≤1 := by
      rw [hMesh]
      obtain ⟨_,_,_,hs,hb,hf,_,_⟩ := h
      rcases t with _|⟨e,j⟩|⟨s,j⟩
      · simp [xyzTermCoefficient,RationalXYZChain.interpret,hs]
      · exact hb e j
      · exact hf s j
    have ht : (z[i.val] : ℝ)/(2 : ℝ)^l=xyzTermCoefficient Q.toXYZ t := by
      have hEntry : z[i.val]=Q.coefficient t := by
        let u (j : Fin (xyzPauliTermCount n)) := Q.coefficient ((xyzPauliTermIndex n).symm j)
        change (List.ofFn u)[i.val]'(show i.val<(List.ofFn u).length from i.isLt) = _
        rw [List.getElem_ofFn]
        rfl
      rw [hEntry]
      rcases t with _|_|_ <;> rfl
    rw [← ht,abs_div,abs_of_pos (by positivity : 0<(2 : ℝ)^l)] at hc
    have H' := (div_le_iff₀ (by positivity : 0<(2 : ℝ)^l)).mp hc
    rw [one_mul,← Int.cast_abs,← Int.natCast_natAbs] at H'
    exact_mod_cast H'
  have hLen : (z.map Int.natAbs).length≤2^q := by
    have hk : 6*l+1<2^q := (xyzSlotNormalization_bounds l).1
    simp only [List.length_map,z,DyadicXYZChain.coefficientList,List.length_ofFn,xyzPauliTermCount]
    omega
  have hWeight (i : Fin (z.map Int.natAbs).length) : (z.map Int.natAbs)[i.val]≤2^Q.exponent := by
    simpa only [List.getElem_map,he,Fin.val_cast] using hGrid (Fin.cast (List.length_map Int.natAbs) i)
  have hTotal : (z.map Int.natAbs).sum≤2^(q+Q.exponent) := by
    rw [pow_add]
    have hsum : (z.map Int.natAbs).sum≤(z.map Int.natAbs).length * 2^Q.exponent := by
      calc
        _ = ∑ i : Fin (z.map Int.natAbs).length, (z.map Int.natAbs)[i.val] := by
          rw [← List.sum_ofFn,List.ofFn_getElem]
        _ ≤ _ := (Finset.sum_le_sum fun i _ => hWeight i).trans_eq (by simp)
    exact hsum.trans (Nat.mul_le_mul_right _ hLen)
  have hTape : 0<(encOpenXYZ x).length := by
    obtain ⟨_,_,_,_,_,_,hk,_⟩ := h
    simp [encOpenXYZ]
    omega
  have hab : a<b := sub_pos.mp (lt_of_lt_of_le (by positivity : 0<1/((encOpenXYZ x).length : ℚ))
    h.gap_from_tape_length)
  have hg : 1/(l : ℚ)≤b-a := by
    apply le_trans _ h.gap_from_tape_length
    exact one_div_le_one_div_of_le (by exact_mod_cast hTape)
      (by exact_mod_cast openXYZTape_le_bits x)
  have hL : (2 : ℚ)^(q+Q.exponent)/(2 : ℚ)^Q.exponent=xyzSlotNormalization l := by
    rw [pow_add]
    unfold xyzSlotNormalization
    field_simp
    rfl
  have hRounds := runtimeRounds_sufficient (h.1.trans_le hn) (by unfold xyzSlotNormalization; positivity)
    (xyzSlotNormalization_bounds l).2 hg
  have hTerm (i : Fin z.length) :
      (Q.measurementTerm i).IsHermitian ∧ opNorm (Q.measurementTerm i)≤1 :=
    ⟨pauliWord_isHermitian _,operatorNorm_isometry_le_one _ (pauliWord_isometry _)⟩
  have hP := dyadicVerifierProgram_promises_of_bits_rounds z Q.exponent Q.measurementTerm
    hab hTerm (q+Q.exponent) m hTotal (by rw [hL]; exact hRounds)
  dsimp only at hP
  rw [Q.sampledHamiltonian,emin_reindex,hMesh,hL] at hP
  unfold E xyzRuntimeEffect
  rw [xyzSlotEffect_eq _ _ _ hLen hWeight hTotal]
  exact hP

end
end QMA1D.PromiseStatement
