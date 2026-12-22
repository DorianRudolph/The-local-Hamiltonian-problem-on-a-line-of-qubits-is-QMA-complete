import QMA1D.DyadicLocalSampling
import QMA1D.PauliMeasurement

/-! The acceptance effect of the executable integer sampler. -/

namespace QMA1D

open Matrix

noncomputable section

def sampledLocalEffect {ι : Type*} (w : List ℕ) (D : ℕ)
    (A : Fin w.length → Matrix ι ι ℂ) (fallback : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (D : ℂ)⁻¹ • ∑ x : Fin D,
    match sampleIntegerWeights w x.val with
    | none => fallback
    | some i => if h : i < w.length then A ⟨i,h⟩ else fallback

private theorem sampleMatrix_add_indicators {ι : Type*} (w : List ℕ) (x : ℕ)
    (A : Fin w.length → Matrix ι ι ℂ) (F : Matrix ι ι ℂ) :
    (match sampleIntegerWeights w x with
    | none => F
    | some i => if h : i < w.length then A ⟨i,h⟩ else F) =
      F + ∑ i : Fin w.length, if sampleIntegerWeights w x = some i.val then A i-F else 0 := by
  cases h : sampleIntegerWeights w x with
  | none => simp
  | some i =>
    by_cases hi : i < w.length
    · let j : Fin w.length := ⟨i,hi⟩
      simp only [dif_pos hi, Option.some.injEq]
      rw [Finset.sum_eq_single j]
      · simp [j]
      · intro k _ hkj
        have hn : i ≠ k.val := fun he => hkj (Fin.ext he.symm)
        simp [hn]
      · simp
    · simp [hi, show ∀ k : Fin w.length, i ≠ k.val from fun k he => hi (he ▸ k.isLt)]

/-- Averaging the actual sampler over uniformly random indices realizes the desired effect
exactly, including its leftover probability. -/
theorem sampledLocalEffect_eq {ι : Type*} (w : List ℕ) (D : ℕ) (hD : 0 < D) (hTotal : w.sum ≤ D)
    (A : Fin w.length → Matrix ι ι ℂ) (F : Matrix ι ι ℂ) :
    sampledLocalEffect w D A F =
      (∑ i : Fin w.length, ((w[i.val] : ℂ) / (D : ℂ)) • (A i-F)) + F := by
  have hD₀ : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  unfold sampledLocalEffect
  simp_rw [sampleMatrix_add_indicators]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_add, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hD₀, one_smul,
    Finset.sum_comm, Finset.smul_sum, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hCount : (Finset.univ.filter fun x : Fin D => sampleIntegerWeights w x.val = some i.val).card =
      w[i.val] := by
    rw [← Fintype.card_subtype]
    exact sampleIntegerWeights_count w D hTotal i
  rw [hCount, div_eq_mul_inv, mul_comm]

/-- If signed coefficients share a binary denominator, a power-of-two normalization
makes their exact test weights integer counts of the random indices. -/
theorem sampledLocalEffect_signedPauli {ι : Type*} [DecidableEq ι] (z : List ℤ)
    (p bits : ℕ) (hTotal : (z.map Int.natAbs).sum ≤ 2^bits)
    (A : Fin z.length → Matrix ι ι ℂ) :
    let c (i : Fin z.length) : ℝ := (z[i.val] : ℝ) / (2 : ℝ)^p
    let L : ℝ := (2 : ℝ)^bits / (2 : ℝ)^p
    let w := z.map Int.natAbs
    let e : Fin w.length ≃ Fin z.length := finCongr (List.length_map Int.natAbs)
    let F : Matrix ι ι ℂ := ((1/2 : ℝ) : ℂ) • 1
    sampledLocalEffect w (2^bits)
      (fun i => signedPauliTest (if z[(e i).val] < 0 then -1 else 1) (A (e i))) F =
        localEnergyTestEffect (∑ i, (c i : ℂ) • A i) L := by
  intro c L w e F
  have hD : 0 < (2 : ℕ)^bits := by positivity
  rw [sampledLocalEffect_eq w (2^bits) hD hTotal]
  have hW (i : Fin w.length) : (w[i.val] : ℂ) = |(z[(e i).val] : ℝ)| := by
    simp only [w, List.getElem_map, e, finCongr_apply, Fin.val_cast]
    rw [← Complex.ofReal_natCast, Nat.cast_natAbs, Int.cast_abs]
  have hEach (i : Fin w.length) :
      ((w[i.val] : ℂ) / ((2^bits : ℕ) : ℂ)) •
          (signedPauliTest (if z[(e i).val] < 0 then -1 else 1) (A (e i)) - F) =
        - ((c (e i) / (2 * L) : ℝ) : ℂ) • A (e i) := by
    let t : ℝ := z[(e i).val]
    let s : ℝ := if z[(e i).val] < 0 then -1 else 1
    have hSign : |t| * s = t := by
      dsimp only [s, t]
      by_cases hl : z[(e i).val] < 0
      · rw [ite_eq_left hl, abs_of_neg (by exact_mod_cast hl)]
        ring
      · rw [ite_eq_right hl, abs_of_nonneg (by exact_mod_cast le_of_not_gt hl), mul_one]
    have hReal : |t| / (2 : ℝ)^bits * (s / 2) =
        (t / (2 : ℝ)^p) / (2 * ((2 : ℝ)^bits / (2 : ℝ)^p)) := by
      rw [div_mul_div_comm, hSign]
      field_simp
    have hCoef : ((w[i.val] : ℂ) / ((2^bits : ℕ) : ℂ)) * ((s/2 : ℝ) : ℂ) =
        ((c (e i) / (2*L) : ℝ) : ℂ) := by
      calc
        _ = (((|t| / (2 : ℝ)^bits) * (s / 2) : ℝ) : ℂ) := by
          simp only [hW, t, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
            Complex.ofReal_ofNat, Nat.cast_pow, Nat.cast_ofNat]
        _ = _ := congrArg Complex.ofReal hReal
    change _ • (signedPauliTest s (A (e i)) - F) = _
    rw [signedPauliTest, show F = ((1/2 : ℝ) : ℂ) • 1 from rfl, sub_sub_cancel_left,
      smul_neg, smul_smul, hCoef, neg_smul]
  have hSum :
      (∑ i : Fin w.length, - ((c (e i) / (2*L) : ℝ) : ℂ) • A (e i)) =
        ∑ i : Fin z.length, - ((c i / (2*L) : ℝ) : ℂ) • A i :=
    e.sum_comp (fun i => - ((c i / (2*L) : ℝ) : ℂ) • A i)
  simp_rw [hEach]
  rw [hSum]
  unfold localEnergyTestEffect
  have hScaled :
      (∑ i, - ((c i / (2*L) : ℝ) : ℂ) • A i) =
        - (((1/(2*L) : ℝ) : ℂ) • ∑ i, (c i : ℂ) • A i) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, ← Complex.ofReal_mul, ← neg_smul]
    congr 2
    ring
  rw [hScaled, add_comm]
  rfl

end
end QMA1D
