import QMA1D.RationalCoreSiteFields
import QMA1D.RationalFieldTrace
import QMA1D.GaussianRationalBits
import QMA1D.RationalTotalBits

/-! Reduced numerator and denominator widths for the three-axis counterfield solve. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem finiteGaussianEntryBits {ι : Type*} [Fintype ι] (f : ι → GaussianRat) :
    ∃ c : ℕ, ∀ i, GaussianRatFitsBits c (f i) := by
  obtain ⟨a,ha⟩ := finiteRatEntryBits (fun i => (f i).re)
  obtain ⟨b,hb⟩ := finiteRatEntryBits (fun i => (f i).im)
  exact ⟨max a b,fun i => ⟨ratFitsBits_mono (le_max_left _ _) (ha i),ratFitsBits_mono (le_max_right _ _) (hb i)⟩⟩

theorem GaussianRatFitsBits.trace {ι : Type*} [Fintype ι] {A : Matrix ι ι GaussianRat} {p : ℕ}
    (h : ∀ i, GaussianRatFitsBits p (A i i)) : GaussianRatFitsBits (1+Fintype.card ι*(p+1)) A.trace := by
  simpa only [Matrix.trace,Matrix.diag,Finset.card_univ] using
    GaussianRatFitsBits.sum Finset.univ (fun i => A i i) p (fun i _ => h i)

theorem coreControlOperandBits : ∃ c : ℕ,
    (∀ a i j, GaussianRatFitsBits c (referenceRationalCoreControl a i j)) ∧
      (∀ a i j, GaussianRatFitsBits c (gaussianRatPauli a i j)) := by
  obtain ⟨r,hr⟩ := finiteGaussianEntryBits (fun ij : PauliAxis × Fin 8 × Fin 8 => referenceRationalCoreControl ij.1 ij.2.1 ij.2.2)
  obtain ⟨s,hs⟩ := finiteGaussianEntryBits (fun ij : PauliAxis × Fin 2 × Fin 2 => gaussianRatPauli ij.1 ij.2.1 ij.2.2)
  exact ⟨max r s,fun a i j => (hr (a,i,j)).mono (le_max_left _ _),fun a i j => (hs (a,i,j)).mono (le_max_right _ _)⟩

def referenceControlCompressionBitBound (c p : ℕ) : ℕ := 1+8*(2*((1+8*(2*(p+c)+2))+p)+2)

theorem referenceControlCompression_bits (W : Matrix (Fin 8) (Fin 2) GaussianRat) (c p : ℕ)
    (hW : ∀ i j, GaussianRatFitsBits p (W i j)) (hC : ∀ a i j, GaussianRatFitsBits c (referenceRationalCoreControl a i j))
    (a : PauliAxis) (i j : Fin 2) :
    GaussianRatFitsBits (referenceControlCompressionBitBound c p) (referenceRationalControlCompression W a i j) := by
  have hL := GaussianRatFitsBits.matrix_mul (A := Wᴴ) (fun i j => (hW j i).star) (hC a)
  have he := GaussianRatFitsBits.matrix_mul hL hW i j
  simpa only [referenceControlCompressionBitBound,referenceRationalControlCompression,Fintype.card_fin] using he

def referenceFieldMatrixBitBound (c p : ℕ) : ℕ :=
  1+2*((1+2*(2*(c+referenceControlCompressionBitBound c p)+2))+1)+2

private theorem referenceRationalFieldMatrix_bits (W : Matrix (Fin 8) (Fin 2) GaussianRat) (c p : ℕ)
    (hW : ∀ i j, GaussianRatFitsBits p (W i j))
    (hC : ∀ a i j, GaussianRatFitsBits c (referenceRationalCoreControl a i j))
    (hP : ∀ a i j, GaussianRatFitsBits c (gaussianRatPauli a i j)) (a b : PauliAxis) :
    RatFitsBits (referenceFieldMatrixBitBound c p) (referenceRationalFieldMatrix W a b) := by
  have h := GaussianRatFitsBits.matrix_mul (hP a) (referenceControlCompression_bits W c p hW hC b)
  have ht := GaussianRatFitsBits.trace (fun i => h i i)
  have hs := ratFitsBits_div_total ht.1 (by unfold RatFitsBits; decide : RatFitsBits 2 (2:ℚ))
  simpa only [referenceRationalFieldMatrix,Matrix.of_apply,referenceFieldMatrixBitBound,Fintype.card_fin] using hs

theorem referenceRationalFieldSolve_bits : ∃ c : ℕ, ∀ (W : Matrix (Fin 8) (Fin 2) GaussianRat) (k : PauliAxis → ℚ)
    (p q : ℕ), (∀ i j, GaussianRatFitsBits p (W i j)) → (∀ a, RatFitsBits q (k a)) → ∀ a,
      RatFitsBits (2*rationalDeterminantBits 3 (max q (referenceFieldMatrixBitBound c p)))
        (referenceRationalFieldSolve W k a) := by
  obtain ⟨c,hC,hP⟩ := coreControlOperandBits
  refine ⟨c,fun W k p q hW hk a => ?_⟩
  let M := referenceRationalFieldMatrix W
  let w := max q (referenceFieldMatrixBitBound c p)
  have hM (i j) : RatFitsBits w (M i j) := ratFitsBits_mono (le_max_right _ _)
    (referenceRationalFieldMatrix_bits W c p hW hC hP i j)
  have hC (i j) : RatFitsBits w (M.updateCol a k i j) := by
    by_cases h : j=a
    · subst j
      rw [Matrix.updateCol_self]
      exact ratFitsBits_mono (le_max_left _ _) (hk i)
    · rw [Matrix.updateCol_ne h]
      exact hM i j
  have hDet := ratFitsBits_div_total (ratFitsBits_det _ w hC) (ratFitsBits_det _ w hM)
  have hCard : Fintype.card PauliAxis=3 := by decide
  simp only [referenceRationalFieldSolve,corePauliDeterminant_exact]
  rw [two_mul]
  simpa only [hCard] using hDet

theorem referenceRationalFieldTrace_bits : ∃ c : ℕ, ∀ (W : Matrix (Fin 8) (Fin 2) GaussianRat) (f : PauliAxis → ℚ)
    (p q : ℕ), (∀ i j, GaussianRatFitsBits p (W i j)) → (∀ a, RatFitsBits q (f a)) →
      RatFitsBits (1+3*(q+(1+2*(referenceControlCompressionBitBound c p+1))+3))
        (referenceRationalFieldTrace W f) := by
  obtain ⟨c,hC,_⟩ := coreControlOperandBits
  refine ⟨c,fun W f p q hW hf => ?_⟩
  have h (a : PauliAxis) := GaussianRatFitsBits.trace (fun i => referenceControlCompression_bits W c p hW hC a i i)
  have hTwo : RatFitsBits 2 (2 : ℚ) := by unfold RatFitsBits; decide
  have hT (a : PauliAxis) : RatFitsBits (q+(1+2*(referenceControlCompressionBitBound c p+1))+2)
      (f a*(referenceRationalControlCompression W a).trace.re/2) := by
    simpa only [Fintype.card_fin] using ratFitsBits_div_total (ratFitsBits_mul (hf a) (h a).1) hTwo
  have hCard : Fintype.card PauliAxis=3 := by decide
  simpa only [referenceRationalFieldTrace,Finset.card_univ,hCard] using ratFitsBits_finset_sum Finset.univ _ _
    (fun a _ => hT a)

end QMA1D
