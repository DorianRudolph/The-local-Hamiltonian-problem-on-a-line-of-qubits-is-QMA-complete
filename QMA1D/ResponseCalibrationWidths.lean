import QMA1D.ResponseIterationBits
import QMA1D.ResponseSparseOperandBits
import QMA1D.RationalTotalBits

/-! Operand widths for one rounded calibration update and its resulting coordinates. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem finSum_bits {n : ℕ} (f : Fin n → ℚ) (w : ℕ) (h : ∀ i, RatFitsBits w (f i)) :
    RatFitsBits (1+n*(w+1)) (∑ i, f i) := by
  simpa only [Finset.card_univ,Fintype.card_fin] using ratFitsBits_finset_sum Finset.univ f w (fun i _ => h i)

theorem responseRationalChartPoint_bits : ∃ c : ℕ, ∀ (x : Fin 9 → ℚ) (w : ℕ),
    (∀ i, RatFitsBits w (x i)) → ∀ j, RatFitsBits (c+9*(w+1)) (responseRationalChartPoint x j) := by
  obtain ⟨c,hc⟩ := finiteRatEntryBits (fun j : Fin 12 => (responseCenterNumerator j : ℚ)/2^24)
  refine ⟨c+2,fun x w hx j => ?_⟩
  have w₁ := ratFitsBits_pos (hx 0)
  have hZero : RatFitsBits w (0 : ℚ) := ratFitsBits_mono w₁ (by unfold RatFitsBits; decide : RatFitsBits 1 0)
  have hSum := finSum_bits (fun k : Fin 9 => if responseFree k=j then x k else 0) w (fun k => by split <;> first | exact hx k | exact hZero)
  exact ratFitsBits_mono (by omega) (ratFitsBits_add (hc j) hSum)

theorem responseRationalForms_bits : ∃ c : ℕ, ∀ (G : Matrix (Fin 24) (Fin 24) GaussianRat) (w : ℕ),
    (∀ i j, GaussianRatFitsBits w (G i j)) → ∀ a i j, RatFitsBits (c+8*w) (responseRationalForms G a i j) := by
  let co (t : Fin 9 × Fin 4) := gaussianIntRat (responsePauliTraceCoefficient t.1 t.2)
  obtain ⟨c₁,h₁⟩ := finiteRatEntryBits (fun t => (co t).re)
  obtain ⟨c₂,h₂⟩ := finiteRatEntryBits (fun t => (co t).im)
  let c := max c₁ c₂
  refine ⟨4+4*(2*c+2),fun G w hG a i j => ?_⟩
  have hC (a : Fin 9) (j : Fin 4) : GaussianRatFitsBits c (gaussianIntRat (responsePauliTraceCoefficient a j)) :=
    ⟨ratFitsBits_mono (le_max_left _ _) (h₁ (a,j)),ratFitsBits_mono (le_max_right _ _) (h₂ (a,j))⟩
  have hForm (i j : Fin 6) : GaussianRatFitsBits (4+4*(2*c+2)+8*w) (responseRationalPauliForm G a i j) := by
    unfold responseRationalPauliForm
    have h := GaussianRatFitsBits.sum Finset.univ _ _ (fun u _ =>
      (hC a u).mul (hG (responseGramIndex i (responsePauliTraceColumn a u)) (responseGramIndex j u)))
    have hQuarter : RatFitsBits 3 (1/4:ℚ) := by
      have h := ratFitsBits_inv (by unfold RatFitsBits; decide : RatFitsBits 3 (4:ℚ)) (by decide : (4:ℚ)≠0)
      rw [one_div]
      exact h
    have he := h.scale hQuarter
    refine he.mono ?_
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  unfold responseRationalForms
  dsimp only
  split_ifs <;> first | exact (hForm _ _).1 | exact (hForm _ _).2 | exact ratFitsBits_neg (hForm _ _).2

def responseCalibrationMapBitBound (c d e p wx wt : ℕ) : ℕ :=
  let z := c+9*(wx+1)
  let g := d+8*p
  let q := 1+12*(1+12*(g+2*z+1)+1)
  let r := wt+q+1
  wx+1+9*(e+r+1)+1

theorem responseRationalCalibrationMap_bits : ∃ c d e C D : ℕ, ∀ p
    (t x : Fin 9 → ℚ) (wt wx : ℕ), (∀ i, RatFitsBits wt (t i)) → (∀ i, RatFitsBits wx (x i)) →
    ∀ i, RatFitsBits (responseCalibrationMapBitBound c d e (responseSparseGramBitBound responseInverseScale C D p) wx wt)
      (responseRationalCalibrationMap p t x i) := by
  obtain ⟨c,hC⟩ := responseRationalChartPoint_bits
  obtain ⟨d,hD⟩ := responseRationalForms_bits
  obtain ⟨e,hE⟩ := finiteRatEntryBits (fun ij : Fin 9 × Fin 9 => responseRationalChartInverse ij.1 ij.2)
  obtain ⟨C,D,hG⟩ := responseSparseRationalGram_bits responseInverseScale (by decide)
  refine ⟨c,d,e,C,D,fun p t x wt wx ht hx i => ?_⟩
  let z := eagerFiniteVector (responseRationalChartPoint x)
  let G := responseSparseRationalGram responseInverseScale p
  let g := d+8*responseSparseGramBitBound responseInverseScale C D p
  let Z := c+9*(wx+1)
  let q := 1+12*(1+12*(g+2*Z+1)+1)
  let r := wt+q+1
  have hz (j : Fin 12) : RatFitsBits Z (z j) := by
    simp only [z,eagerFiniteVector_eq]
    exact hC x wx hx j
  have hd (a : Fin 9) : RatFitsBits r (t a-∑ j : Fin 12, ∑ k : Fin 12,
      responseRationalForms G a j k*(z j*z k)) := by
    apply ratFitsBits_sub (ht a)
    have he (j k : Fin 12) : RatFitsBits (g+2*Z) (responseRationalForms G a j k*(z j*z k)) :=
      ratFitsBits_mono (by omega) (ratFitsBits_mul (hD G _ (hG p) a j k) (ratFitsBits_mul (hz j) (hz k)))
    exact finSum_bits _ _ (fun j => finSum_bits _ _ (fun k => he j k))
  have he := finSum_bits (fun a : Fin 9 => responseRationalChartInverse i a*(t a-∑ j : Fin 12, ∑ k : Fin 12,
    responseRationalForms G a j k*(z j*z k))) (e+r) (fun a => ratFitsBits_mul (hE (i,a)) (hd a))
  simp only [responseRationalCalibrationMap,eagerFiniteVector_eq] at ⊢
  have hh := ratFitsBits_add (hx i) he
  simp only [z,eagerFiniteVector_eq] at hh
  exact ratFitsBits_mono (by change wx+(1+9*(e+r+1))+1≤wx+1+9*(e+r+1)+1; omega) hh

theorem responseRationalCalibration_bits : ∃ c : ℕ, ∀ p (t : Fin 9 → ℚ) i,
    RatFitsBits (c+9*(max (p+3) 20+2)) (responseRationalCalibration p t i) := by
  obtain ⟨c,hc⟩ := responseRationalChartPoint_bits
  refine ⟨c,fun p t i => ?_⟩
  unfold responseRationalCalibration
  exact hc _ _ (fun j => responseRationalCalibrationIterate_bits _ _ _ j) i

end QMA1D
