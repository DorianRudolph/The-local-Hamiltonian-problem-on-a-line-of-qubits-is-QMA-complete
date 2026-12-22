import QMA1D.SiteRationalLookupPrecision
import QMA1D.RationalCorePackedBits
import QMA1D.RationalLeastSquaresPacked
import QMA1D.RationalTotalBits
import QMA1D.PolynomialResourceBounds

/-! Polynomial-width local operands for the Part I occupation lookup. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem dataRationalContact_bits : ∃ c : ℕ, ∀ p i j, GaussianRatFitsBits (c+3*p) (dataRationalContact p i j) := by
  obtain ⟨a,ha⟩ := finiteRatEntryBits (fun ij : Fin 8 × Fin 8 => dataContactOffDiagonalCoefficient ij.1 ij.2)
  obtain ⟨b,hb⟩ := finiteRatEntryBits (fun ij : Fin 8 × Fin 8 => dataContactDickeRatio ij.1 ij.2)
  refine ⟨a+b+5,fun p i j => ?_⟩
  have hS := rationalSqrtDyadic_bits (hb (i,j)) p
  have h₁ : RatFitsBits 2 (if i=j then 2 else 0 : ℚ) := by split <;> unfold RatFitsBits <;> decide
  have h₂ : RatFitsBits 1 (if i=j then 1 else 0 : ℚ) := by split <;> unfold RatFitsBits <;> decide
  have h := ratFitsBits_add h₁ (ratFitsBits_mul (ha (i,j)) hS)
  exact ⟨ratFitsBits_mono (by omega) h,ratFitsBits_mono (by omega) h₂⟩

private theorem gaussianScaleOne_apply (a : ℚ) (z : GaussianRat) : gaussianRatScale a 1*z=gaussianRatScale a z := by
  apply QuadraticAlgebra.ext <;> simp [gaussianRatScale,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,
    QuadraticAlgebra.re_one,QuadraticAlgebra.im_one]

private theorem gaussianMatrix_identity_bits {n : ℕ} (i j : Fin n) :
    GaussianRatFitsBits 1 ((1 : Matrix (Fin n) (Fin n) GaussianRat) i j) := by
  rw [Matrix.one_apply]
  split
  · exact GaussianRatFitsBits.one
  · exact GaussianRatFitsBits.zero

private theorem gaussianMatrixPower_bits {n : ℕ} (A : Matrix (Fin n) (Fin n) GaussianRat) (p : ℕ)
    (hA : ∀ i j, GaussianRatFitsBits p (A i j)) (k : ℕ) (i j : Fin n) :
    GaussianRatFitsBits ((4*n+2)^k*(p+2)) ((A^k) i j) := by
  induction k generalizing i j with
  | zero =>
    simp only [pow_zero,one_mul]
    exact (gaussianMatrix_identity_bits i j).mono (by omega)
  | succ k ih =>
    rw [pow_succ A]
    have h := GaussianRatFitsBits.matrix_mul ih hA i j
    let b := (4*n+2)^k*(p+2)
    have hge : p+2≤b := Nat.le_mul_of_pos_left _ (by positivity)
    have hLen := Nat.mul_le_mul_left n (show 2*(b+p)+2≤4*b by omega)
    simp only [Fintype.card_fin] at h
    apply h.mono
    have hRight : (4*n+2)^(k+1)*(p+2)=(4*n+2)*b := by rw [pow_succ']; exact Nat.mul_assoc ..
    rw [hRight]
    change 1+n*(2*(b+p)+2)≤(4*n+2)*b
    calc
      _ ≤ 1+n*(4*b) := Nat.add_le_add_left hLen 1
      _ ≤ _ := by
        rw [show (4*n+2)*b=n*(4*b)+2*b by ring]
        omega

private theorem siteMomentWeight_width (t : ℚ) (w d : ℕ) (ht : RatFitsBits w t)
    (hProd : ∀ k, RatFitsBits d (auxSiteProductRat k)) (k : Fin 64) :
    RatFitsBits (1+63*(1+2*w)+d) (auxSiteOccupationWeightRat t k) := by
  unfold auxSiteOccupationWeightRat
  have h := ratFitsBits_div_total (ratFitsBits_pow (ratFitsBits_pow ht 2) k.val) (hProd k)
  refine ratFitsBits_mono ?_ h
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul (by have := k.isLt; omega) (by omega)) _) _

private def siteOneMomentWidth (p : ℕ) : ℕ := 1+8*(4*(34^126*(p+2))+2)

private theorem siteOneMoment_bits (A : Matrix (Fin 8) (Fin 8) GaussianRat) (p : ℕ)
    (hA : ∀ i j, GaussianRatFitsBits p (A i j)) {k : ℕ} (hk : k≤126) (i j : Fin 8) :
    GaussianRatFitsBits (siteOneMomentWidth p) (siteRationalOneMoment A k i j) := by
  unfold siteRationalOneMoment
  rw [eagerMatrixPowerAction_exact,Matrix.mul_one]
  have hP (i j) : GaussianRatFitsBits (34^126*(p+2)) ((A^k) i j) :=
    (gaussianMatrixPower_bits A p hA k i j).mono
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hk))
  have h := GaussianRatFitsBits.matrix_mul (A := (A^k)ᴴ) (B := A^k)
    (fun i j => (hP j i).star) hP i j
  refine h.mono ?_
  simp only [Fintype.card_fin,siteOneMomentWidth]
  ring_nf
  omega

private def sitePortMomentWidth (p q : ℕ) : ℕ := 1+64*(q+siteOneMomentWidth p+1)

private theorem sitePortMoment_bits (port : SitePort) (A : Matrix (Fin 8) (Fin 8) GaussianRat) (t : ℚ)
    (p q : ℕ) (hA : ∀ i j, GaussianRatFitsBits p (A i j))
    (ht : ∀ k, RatFitsBits q (auxSiteOccupationWeightRat t k)) (k : Fin 64) (i j : Fin 8) :
    GaussianRatFitsBits (sitePortMomentWidth p q)
      ((match port with
        | .single => siteRationalOneMoment A k.val
        | .first | .second => siteRationalTwoMoment A t k) i j) := by
  have hTwo : GaussianRatFitsBits (sitePortMomentWidth p q) (siteRationalTwoMoment A t k i j) := by
    simp only [siteRationalTwoMoment,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,gaussianScaleOne_apply]
    simpa only [sitePortMomentWidth,Finset.card_univ,Fintype.card_fin,Nat.add_assoc] using
      GaussianRatFitsBits.sum Finset.univ _ _ (fun r _ =>
        (siteOneMoment_bits A p hA (show k.val+r.val≤126 by have := k.isLt; have := r.isLt; omega) i j).scale (ht r))
  cases port
  · apply (siteOneMoment_bits A p hA (by have := k.isLt; omega) i j).mono
    unfold sitePortMomentWidth
    omega
  · exact hTwo
  · exact hTwo

private theorem siteGram_bits (port : SitePort) (A : Matrix (Fin 8) (Fin 8) GaussianRat) (t : ℚ)
    (p q : ℕ) (hA : ∀ i j, GaussianRatFitsBits p (A i j))
    (ht : ∀ k, RatFitsBits q (auxSiteOccupationWeightRat t k)) (i j : Fin 8) :
    GaussianRatFitsBits (1+64*(q+sitePortMomentWidth p q+1)) (siteRationalGram port A t i j) := by
  simp only [siteRationalGram,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,gaussianScaleOne_apply]
  have h := GaussianRatFitsBits.sum Finset.univ _ _
    (fun k _ => (sitePortMoment_bits port A t p q hA ht k i j).scale (ht k))
  cases port <;> simpa only [Finset.card_univ,Fintype.card_fin,Nat.add_assoc] using h

private def siteEffectWidth (p q h : ℕ) : ℕ :=
  let m := sitePortMomentWidth p q
  let g := 1+64*(q+m+1)
  let b := max ((8 : ℕ).log2+1) ((2*8*8+1)*g+1)
  let a := (4*b+4)*4
  let r := 2*(a*h^2+a)+2
  let t := 1+8*(2*(r+m)+2)
  1+8*(2*(t+r)+2)

private theorem siteScaledEffect_bits (port : SitePort) (A : Matrix (Fin 8) (Fin 8) GaussianRat) (t : ℚ)
    (p q h : ℕ) (hA : ∀ i j, GaussianRatFitsBits p (A i j))
    (ht : ∀ k, RatFitsBits q (auxSiteOccupationWeightRat t k)) (k : Fin 64) (i j : Fin 8) :
    GaussianRatFitsBits (siteEffectWidth p q h) (siteRationalScaledEffect port A t (h.log2+1) k i j) := by
  unfold siteRationalScaledEffect
  let G := eagerFiniteMatrix (siteRationalGram port A t)
  have hG (i j) : GaussianRatFitsBits (1+64*(q+sitePortMomentWidth p q+1)) (G i j) := by
    simp only [G,eagerFiniteMatrix_apply]
    exact siteGram_bits port A t p q hA ht i j
  have hR := eagerGramInverseSqrtNewton_bits G _ h 1 hG
  have hM := sitePortMoment_bits port A t p q hA ht k
  have hL := GaussianRatFitsBits.matrix_mul (A := (eagerGramInverseSqrtNewton G (h.log2+1))ᴴ)
    (fun i j => (hR j i).star) hM
  have he := GaussianRatFitsBits.matrix_mul hL hR i j
  cases port <;> simpa only [Fintype.card_fin,siteEffectWidth,pow_one] using he

def siteLeastSquaresWidth (n p w k : ℕ) : ℕ :=
  let t := 3+n*(2*(p+w+p)+2)+p+w
  let r := max (n.log2+1) ((2*n*n+1)*t+1)
  (3*r+4)+(3*r+2)*k

theorem finiteLeastSquaresInverse_bits {n : ℕ} (A : Matrix (Fin n) (Fin n) GaussianRat)
    (μ : ℚ) (p w k : ℕ) (hA : ∀ i j, GaussianRatFitsBits p (A i j)) (hμ : RatFitsBits w μ)
    (i j : Fin n) : GaussianRatFitsBits (siteLeastSquaresWidth n p w k) (finiteLeastSquaresInverse A μ k i j) := by
  let B := gaussianRatScale μ 1 • Aᴴ
  let T := 1-B*A
  let W := 3+n*(2*(p+w+p)+2)+p+w
  have hB (i j) : GaussianRatFitsBits (w+p) (B i j) := by
    simp only [B,Matrix.smul_apply,smul_eq_mul,gaussianScaleOne_apply,Matrix.conjTranspose_apply]
    exact (hA j i).star.scale hμ
  have hT (i j) : GaussianRatFitsBits W (T i j) := by
    have hProd := GaussianRatFitsBits.matrix_mul hB hA i j
    have h := (gaussianMatrix_identity_bits i j).add hProd.neg
    simp only [Fintype.card_fin] at h
    change GaussianRatFitsBits W (((1 : Matrix (Fin n) (Fin n) GaussianRat) i j)-(B*A) i j)
    rw [sub_eq_add_neg]
    exact h.mono (by unfold W; rw [Nat.add_comm w p]; omega)
  change GaussianRatFitsBits _ (finiteLeastSquaresIterate T B k i j)
  exact finiteLeastSquaresIterate_bits T B W k hT (fun i j => (hB i j).mono (by unfold W; omega)) i j

def siteLookupTableBitBound (c d w p contact steps : ℕ) : ℕ :=
  let k := 1+63*(1+2*w)+d
  let r := siteEffectWidth (c+3*contact) k (p+1)
  let a := siteLeastSquaresWidth 64 r w steps
  let y := 1+64*(2*(a+w)+2)
  (1+64*(2*(y+a)+2))+2*k

theorem siteRationalBondTable_bits : ∃ c d : ℕ, ∀ (u v : SitePort) (t s μ : ℚ)
    (w p contact steps : ℕ) (H : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) GaussianRat),
    RatFitsBits w t → RatFitsBits w s → RatFitsBits w μ → (∀ i j, GaussianRatFitsBits w (H i j)) →
    ∀ k, RatFitsBits (siteLookupTableBitBound c d w p contact steps) (siteRationalBondTable u v t s μ p contact steps H k) := by
  obtain ⟨c,hC⟩ := dataRationalContact_bits
  obtain ⟨d,hD⟩ := finiteRatEntryBits auxSiteProductRat
  refine ⟨c,d,fun u v t s μ w p contact steps H ht hs hμ hH k => ?_⟩
  let K := 1+63*(1+2*w)+d
  let r := siteEffectWidth (c+3*contact) K (p+1)
  let A := dataRationalContact contact
  let L := siteMomentBasisMatrix (siteRationalMoments u t p contact)
  let R := siteMomentBasisMatrix (siteRationalMoments v s p contact)
  have hwt := siteMomentWeight_width t w d ht hD
  have hws := siteMomentWeight_width s w d hs hD
  have hL (i j) : GaussianRatFitsBits r (L i j) :=
    siteScaledEffect_bits u A t _ K (p+1) (hC contact) hwt j (siteMatrixEntryIndex.symm i).1 (siteMatrixEntryIndex.symm i).2
  have hR (i j) : GaussianRatFitsBits r (R i j) :=
    siteScaledEffect_bits v A s _ K (p+1) (hC contact) hws j (siteMatrixEntryIndex.symm i).1 (siteMatrixEntryIndex.symm i).2
  have hA := finiteLeastSquaresInverse_bits L μ r w steps hL hμ
  have hB := finiteLeastSquaresInverse_bits R μ r w steps hR hμ
  have hT (i j) : GaussianRatFitsBits w (siteBondEntryReshape H i j) := hH ..
  have hY := GaussianRatFitsBits.matrix_mul hA hT
  have hZ := GaussianRatFitsBits.matrix_mul (B := (finiteLeastSquaresInverse R μ steps)ᵀ) hY
    (fun i j => hB j i) k.1 k.2
  have hU := ratFitsBits_mul (ratFitsBits_mul hZ.1 (ratFitsBits_inv_total (hwt k.1))) (ratFitsBits_inv_total (hws k.2))
  refine ratFitsBits_mono ?_ hU
  let a := siteLeastSquaresWidth 64 r w steps
  let y := 1+64*(2*(a+w)+2)
  change ((1+64*(2*(y+a)+2))+K)+K ≤ (1+64*(2*(y+a)+2))+2*K
  omega

theorem siteLookupTableBitBound_polynomial {ι : Type*} (input : ι → ℕ) (c d : ℕ) (w p contact steps : ι → ℕ)
    (hw : PolynomialResourceBound input w) (hp : PolynomialResourceBound input p)
    (hC : PolynomialResourceBound input contact) (hS : PolynomialResourceBound input steps) :
    PolynomialResourceBound input (fun i => siteLookupTableBitBound c d (w i) (p i) (contact i) (steps i)) := by
  simp only [siteLookupTableBitBound,siteEffectWidth,siteLeastSquaresWidth,sitePortMomentWidth,siteOneMomentWidth]
  solve_polynomial_resource

end QMA1D
