import QMA1D.BinaryPartIIPolynomial
import QMA1D.BinaryPartIIThresholds

/-! Read the scalarless XYZ input directly from its binary coefficient arrays. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def BinaryXYZChain.coefficientsFit {n : ℕ} (H : BinaryXYZChain n) (w : ℕ) : Prop :=
  (∀ e a, (H.exchange e a).Canonical ∧ RatFitsBits w (H.exchange e a).value) ∧
  ∀ i a, (H.field i a).Canonical ∧ RatFitsBits w (H.field i a).value

def binaryReferenceXYZInteractions {m : ℕ} (H : BinaryXYZChain (m+1)) (e : Fin m) (r : Fin 9) : BinaryRational :=
  let (a,b) := responseAxisPairEquiv.symm r
  if a=b then H.exchange e a else binaryEncodeRational 0

theorem binaryReferenceXYZInteractions_spec {m w : ℕ} (H : BinaryXYZChain (m+1)) (hw : 0<w)
    (hH : H.coefficientsFit w) (e : Fin m) (r : Fin 9) :
    let R := binaryReferenceXYZInteractions H e r
    (R.Canonical ∧ RatFitsBits w R.value) ∧ R.value=referenceXYZInteractionsRat H.value e r := by
  intro R
  rcases h : responseAxisPairEquiv.symm r with ⟨a,b⟩
  simp only [R,binaryReferenceXYZInteractions,referenceXYZInteractionsRat,h]
  split
  · exact ⟨hH.1 e a,rfl⟩
  · have h₀ : RatFitsBits w (0:ℚ) := ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ))
    exact ⟨⟨binaryEncodeRational_canonical _,(binaryEncodeRational_exact _).symm ▸ h₀⟩,binaryEncodeRational_exact _⟩

def binaryReferenceXYZLocalTerms {m : ℕ} (H : BinaryXYZChain (m+1)) (i : Fin (m+1)) :
    Matrix (Fin 2) (Fin 2) BinaryGaussianRat :=
  let x := H.field i .X
  let y := H.field i .Y
  let z := H.field i .Z
  let zero := binaryEncodeRational 0
  !![⟨z,zero⟩,⟨x,y.negate⟩; ⟨x,y⟩,⟨z.negate,zero⟩]

theorem binaryReferenceXYZLocalTerms_spec {m w : ℕ} (H : BinaryXYZChain (m+1)) (hw : 0<w)
    (hH : H.coefficientsFit w) (i : Fin (m+1)) :
    let R := binaryReferenceXYZLocalTerms H i
    (∀ a b, (R a b).fits w) ∧ R.map BinaryGaussianRat.value=referenceXYZLocalTermsRat H.value i := by
  intro R
  let x := H.field i .X
  let y := H.field i .Y
  let z := H.field i .Z
  let zero := binaryEncodeRational 0
  have h₀ : zero.Canonical ∧ RatFitsBits w zero.value :=
    ⟨binaryEncodeRational_canonical _,(binaryEncodeRational_exact _).symm ▸
      ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ))⟩
  have hNeg {t : BinaryRational} (ht : t.Canonical ∧ RatFitsBits w t.value) :
      t.negate.Canonical ∧ RatFitsBits w t.negate.value :=
    ⟨BinaryRational.negate_canonical ht.1,t.negate_exact.symm ▸ ratFitsBits_neg ht.2⟩
  constructor
  · intro a b
    fin_cases a <;> fin_cases b
    · exact ⟨hH.2 i .Z,h₀⟩
    · exact ⟨hH.2 i .X,hNeg (hH.2 i .Y)⟩
    · exact ⟨hH.2 i .X,hH.2 i .Y⟩
    · exact ⟨hNeg (hH.2 i .Z),h₀⟩
  · let f (a : PauliAxis) := gaussianRatScale (H.value.field i a) 1 • gaussianRatPauli a
    have hSum : (∑ a, f a)=f .X+f .Y+f .Z := by
      rw [← Fintype.sum_equiv responseAxisEquiv.symm (fun j => f (responseAxisEquiv.symm j)) f (by simp)]
      simp only [Fin.sum_univ_three]
      change f .X+f .Y+f .Z=_
      rfl
    change R.map BinaryGaussianRat.value=∑ a, f a
    rw [hSum]
    ext a b : 1
    fin_cases a <;> fin_cases b <;> apply QuadraticAlgebra.ext <;>
      simp [R,binaryReferenceXYZLocalTerms,f,gaussianRatPauli,BinaryXYZChain.value,BinaryGaussianRat.value,
        gaussianRatScale,BinaryRational.negate_exact,binaryEncodeRational_exact,smul_eq_mul,
        QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

def binaryPartIICompileXYZ {m : ℕ} (C p₀ : ℕ) (c g : BinaryRational) (H : BinaryXYZChain (m+1)) :
    (BinaryXYZChain (referenceChainLength m) × BinaryRational) × ℕ :=
  let J := eagerFiniteMatrix (Matrix.of (binaryReferenceXYZInteractions H))
  let K := eagerFiniteVector (binaryReferenceXYZLocalTerms H)
  let R := binaryPartIICompute C p₀ c g J K
  (R.1,R.2+20*(m+1))

theorem binaryPartIICompileXYZ_spec :
    ∃ a d : ℕ, ∀ {m : ℕ} (C p₀ w : ℕ) (c g : BinaryRational) (H : BinaryXYZChain (m+1)),
    0<w → (c.Canonical ∧ RatFitsBits w c.value) → (g.Canonical ∧ RatFitsBits w g.value) → H.coefficientsFit w →
    let R := binaryPartIICompileXYZ C p₀ c g H
    let P := partIICompileXYZ c.value g.value C p₀ H.value
    R.1.1.value=P.1 ∧ R.1.2.value=P.2 ∧ R.1.2.Canonical ∧ R.1.1.scalar.Canonical ∧
    (∀ e a, (R.1.1.exchange e a).Canonical) ∧ (∀ q a, (R.1.1.field q a).Canonical) ∧
    R.2≤a*(m+w+C+p₀+1)^d ∧ RatFitsBits (a*(m+w+C+p₀+1)^d) R.1.2.value := by
  obtain ⟨B,G,L,S,E,_,h⟩ := binaryPartIICompute_spec
  obtain ⟨c₁,d₁,hCost⟩ := binaryPartIICompute_polynomial_work
  obtain ⟨c₂,d₂,hWidth⟩ := binaryPartIICompute_shiftPolynomialWidth
  refine ⟨c₁+20+c₂,max (max d₁ 1) d₂,?_⟩
  intro m C p₀ w c g H hw hc hg hH Out P
  let J := eagerFiniteMatrix (Matrix.of (binaryReferenceXYZInteractions H))
  let K := eagerFiniteVector (binaryReferenceXYZLocalTerms H)
  let R := binaryPartIICompute C p₀ c g J K
  have hJ (i j) := binaryReferenceXYZInteractions_spec H hw hH i j
  have hK (i) := binaryReferenceXYZLocalTerms_spec H hw hH i
  have hJf (i j) : (J i j).Canonical ∧ RatFitsBits w (J i j).value := by
    simpa only [J,eagerFiniteMatrix_apply,Matrix.of_apply] using (hJ i j).1
  have hKf (i a b) : (K i a b).fits w := by simpa only [K,eagerFiniteVector_eq] using (hK i).1 a b
  have hJe : (fun i j => (J i j).value)=referenceXYZInteractionsRat H.value := by
    funext i j
    simpa only [J,eagerFiniteMatrix_apply,Matrix.of_apply] using (hJ i j).2
  have hKe : (fun i => (K i).map BinaryGaussianRat.value)=referenceXYZLocalTermsRat H.value := by
    funext i
    simpa only [K,eagerFiniteVector_eq] using (hK i).2
  obtain ⟨hRe,hRc,hEx,hF,hSc,hSe,_,_,_,_⟩ := h C p₀ w c g J K hc hg hJf hKf
  have hR : R.2≤c₁*(m+w+C+p₀+1)^d₁ := hCost C p₀ w c g J K hc hg hJf hKf
  refine ⟨?_,?_,hSc,hRc,hEx,hF,?_,?_⟩
  · change R.1.1.value=P.1
    exact hRe.trans (by simp only [hJe,hKe,P,partIICompileXYZ])
  · change R.1.2.value=P.2
    exact hSe.trans (by simp only [hJe,hKe,P,partIICompileXYZ])
  · let n := m+w+C+p₀+1
    have hn : 0<n := by dsimp only [n]; omega
    have h₀ := Nat.pow_le_pow_right hn (le_max_left d₁ 1)
    have h₁ := Nat.pow_le_pow_right hn (le_max_right d₁ 1)
    have hK : R.2+20*(m+1)≤(c₁+20)*n^max d₁ 1 := by
      rw [Nat.add_mul]
      exact Nat.add_le_add (hR.trans (Nat.mul_le_mul_left _ h₀))
        (Nat.mul_le_mul_left _ (show m+1≤n^max d₁ 1 from (by dsimp only [n]; omega : m+1≤n).trans (by simpa only [pow_one] using h₁)))
    exact hK.trans (Nat.mul_le_mul (Nat.le_add_right ..) (Nat.pow_le_pow_right hn (le_max_left ..)))
  · have hS := hWidth C p₀ w c g J K hc hg hJf hKf
    exact ratFitsBits_mono (Nat.mul_le_mul (Nat.le_add_left ..) (Nat.pow_le_pow_right (by omega) (le_max_right ..))) hS

end QMA1D
