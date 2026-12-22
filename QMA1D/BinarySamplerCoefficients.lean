import QMA1D.BinarySamplerNormalization
import QMA1D.RationalXYZVerifier
import QMA1D.BinaryPartIIXYZ

/-! Read the sampler's integer coefficients from the binary dyadic output. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000

def binaryMeshNumerator (p : ℕ) (x : BinaryRational) : BinaryInteger × ℕ :=
  let R := (.floor ((word (binaryTwoPower p)).mul (word x)) : BinaryRationalExpression).run
  (R.1.numerator,R.2+p+2)

theorem binaryMeshNumerator_spec (p w : ℕ) (x : BinaryRational)
    (hx : x.Canonical ∧ RatFitsBits w x.value) :
    let R := binaryMeshNumerator p x
    R.1.value=rationalMeshNumerator p x.value ∧ R.1.magnitude.length≤4*(w+p+2) ∧
      R.2≤4*stepBudget (4*(w+p+2))+p+2 := by
  let W := w+p+1
  let e := (.floor ((word (binaryTwoPower p)).mul (word x)) : BinaryRationalExpression)
  have hP : (binaryTwoPower p).Canonical ∧ RatFitsBits W (binaryTwoPower p).value :=
    ⟨binaryTwoPower_canonical p,by rw [binaryTwoPower_exact]; exact ratFitsBits_mono (by dsimp only [W]; omega) (ratFitsBits_two_pow _)⟩
  have hl : e.literalsBounded W := ⟨hP,hx.1,ratFitsBits_mono (by dsimp only [W]; omega) hx.2⟩
  obtain ⟨hc,he,hB,hC⟩ := e.run_spec W 4 hl le_rfl
  have hValue : e.run.1.value=(rationalMeshNumerator p x.value : ℚ) := by
    exact he.trans (by simp [e,rationalMeshNumerator,BinaryRationalExpression.value,binaryTwoPower_exact])
  refine ⟨BinaryRational.numerator_value_of_intCast hc _ hValue,
    (BinaryRational.fits_of_canonical hc hB).1,Nat.add_le_add_right (Nat.add_le_add_right hC p) 2⟩

def BinaryXYZChain.binaryCoefficient {n : ℕ} (H : BinaryXYZChain n) : XYZPauliTerm n → BinaryRational
  | .inl _ => H.scalar
  | .inr (.inl (e,a)) => H.exchange e a
  | .inr (.inr (q,a)) => H.field q a

def binarySamplerCoefficients {n : ℕ} (H : BinaryXYZChain n) (p : ℕ) : List BinaryInteger × ℕ :=
  let zs := List.ofFn fun i : Fin (xyzPauliTermCount n) =>
    binaryMeshNumerator p (H.binaryCoefficient ((xyzPauliTermIndex n).symm i))
  (zs.map Prod.fst,(zs.map Prod.snd).sum+zs.length+1)

def binarySamplerCoefficientsBudget (n p w : ℕ) : ℕ :=
  xyzPauliTermCount n*(4*stepBudget (4*(w+p+2))+p+2)+xyzPauliTermCount n+1

theorem binarySamplerCoefficients_spec {n : ℕ} (H : BinaryXYZChain n) (p w : ℕ)
    (hS : H.scalar.Canonical ∧ RatFitsBits w H.scalar.value) (hH : H.coefficientsFit w) :
    let R := binarySamplerCoefficients H p
    R.1.map BinaryInteger.value=(H.value.onMesh p).coefficientList ∧
      R.1.length=xyzPauliTermCount n ∧
      (∀ x∈R.1, x.magnitude.length≤4*(w+p+2)) ∧ R.2≤binarySamplerCoefficientsBudget n p w := by
  let xs (i : Fin (xyzPauliTermCount n)) := H.binaryCoefficient ((xyzPauliTermIndex n).symm i)
  let Z (i : Fin (xyzPauliTermCount n)) := binaryMeshNumerator p (xs i)
  let zs := List.ofFn Z
  have hFit (t : XYZPauliTerm n) : (H.binaryCoefficient t).Canonical ∧ RatFitsBits w (H.binaryCoefficient t).value := by
    rcases t with _ | ⟨e,a⟩ | ⟨i,a⟩
    · exact hS
    · exact hH.1 e a
    · exact hH.2 i a
  have h (i) := binaryMeshNumerator_spec p w (xs i) (hFit ((xyzPauliTermIndex n).symm i))
  have hValue (t : XYZPauliTerm n) :
      rationalMeshNumerator p (H.binaryCoefficient t).value=(H.value.onMesh p).coefficient t := by
    rcases t with _ | ⟨e,a⟩ | ⟨i,a⟩ <;> rfl
  refine ⟨?_,by simp [binarySamplerCoefficients],?_,?_⟩
  · simp only [binarySamplerCoefficients,List.map_ofFn,Function.comp_def,DyadicXYZChain.coefficientList]
    congr 1
    exact funext (fun i => (h i).1.trans (hValue _))
  · intro x hx
    change x∈zs.map Prod.fst at hx
    obtain ⟨⟨z,k⟩,hz,rfl⟩ := List.mem_map.mp hx
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hz
    exact (congrArg Prod.fst hi) ▸ (h i).2.1
  · have hSum : (∑ i, (Z i).2)≤xyzPauliTermCount n*(4*stepBudget (4*(w+p+2))+p+2) := by
      calc
        _ ≤ ∑ _ : Fin (xyzPauliTermCount n), (4*stepBudget (4*(w+p+2))+p+2) :=
          Finset.sum_le_sum (fun i _ => (h i).2.2)
        _ = _ := by simp
    change (zs.map Prod.snd).sum+zs.length+1≤_
    simp only [zs,List.map_ofFn,List.sum_ofFn,Function.comp_def,List.length_ofFn,binarySamplerCoefficientsBudget]
    exact Nat.add_le_add_right (Nat.add_le_add_right hSum _) 1

end QMA1D
