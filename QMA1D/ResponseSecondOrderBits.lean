import QMA1D.ResponseCalibrationWidths
import QMA1D.ResponseByproductPrecision
import QMA1D.FieldSolveBits

/-! Bounds on the rational second-order response and Pauli readout. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem responseRationalSecondOrder_bits (G : Matrix (Fin 24) (Fin 24) GaussianRat)
    (x : Fin 6 → GaussianRat) (p q : ℕ) (hG : ∀ i j, GaussianRatFitsBits p (G i j))
    (hx : ∀ i, GaussianRatFitsBits q (x i)) (i j : Fin 4) :
    GaussianRatFitsBits (1+6*(1+6*(6*q+4*p+4)+1)) (responseRationalSecondOrder G x i j) := by
  have h (u v : Fin 6) : GaussianRatFitsBits (6*q+4*p+3)
      (star (x u)*G (responseGramIndex u i) (responseGramIndex v j)*x v) := by
    have he := ((hx u).star.mul (hG (responseGramIndex u i) (responseGramIndex v j))).mul (hx v)
    exact he.mono (by omega)
  have he := GaussianRatFitsBits.sum Finset.univ _ _ (fun u _ =>
    GaussianRatFitsBits.sum Finset.univ _ _ (fun v _ => h u v))
  refine he.neg.mono ?_
  simp only [Finset.card_univ,Fintype.card_fin]
  omega

theorem responseComputedSecondOrder_bits : ∃ c C D : ℕ, ∀ p t i j,
    let q := c+9*(max (p+3) 20+2)
    let g := responseSparseGramBitBound responseInverseScale C D p
    GaussianRatFitsBits (1+6*(1+6*(6*q+4*g+4)+1)) (responseComputedSecondOrder p t i j) := by
  obtain ⟨c,hC⟩ := responseRationalCalibration_bits
  obtain ⟨C,D,hG⟩ := responseSparseRationalGram_bits responseInverseScale (by decide)
  refine ⟨c,C,D,?_⟩
  intro p t i j q g
  have hX (i : Fin 6) : GaussianRatFitsBits q (responseRationalComplexCoordinates (responseRationalCalibration p t) i) :=
    ⟨hC p t (Fin.castAdd 6 i),hC p t (Fin.natAdd 6 i)⟩
  exact responseRationalSecondOrder_bits _ _ g q (hG p) hX i j

theorem responseRationalPauliCoordinate_bits : ∃ c : ℕ, ∀ (A : Matrix (Fin 4) (Fin 4) GaussianRat) (w : ℕ)
    (hA : ∀ i j, GaussianRatFitsBits w (A i j)) (a : ResponsePauliPair),
      RatFitsBits (c+32*w) (responseRationalPauliCoordinate A a) := by
  let Q (a p : ResponsePauliPair) := gaussianIntRat (responseByproductPauliProductInteger a p.1 p.2)
  obtain ⟨c,hc⟩ := finiteGaussianEntryBits (fun ij : ResponsePauliPair × ResponsePauliPair => Q ij.1 ij.2)
  refine ⟨4+16*(2*c+2),fun A w hA a => ?_⟩
  unfold responseRationalPauliCoordinate
  have h := GaussianRatFitsBits.sum Finset.univ _ _ (fun p _ => (hc (a,p)).mul (hA p.2 p.1))
  have hD := ratFitsBits_div_total h.1 (by unfold RatFitsBits; decide : RatFitsBits 3 (4:ℚ))
  refine ratFitsBits_mono ?_ hD
  simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
  omega

end QMA1D
