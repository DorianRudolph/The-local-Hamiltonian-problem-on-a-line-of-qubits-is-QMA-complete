import QMA1D.RationalCorePackedFilter
import QMA1D.GaussianRationalBits

/-! Polynomial operand widths for the projected calibration seed and its polar normalization. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

theorem gaussianIntegerMagnitude_le_two_pow {n m : ℕ} (X : Matrix (Fin n) (Fin m) GaussianInt) :
    ∃ c : ℕ, ∀ i j, gaussianIntegerMagnitude (X i j)≤2^c := by
  let S := ∑ ij : Fin n × Fin m, gaussianIntegerMagnitude (X ij.1 ij.2)
  exact ⟨S.log2+1,fun i j => (Finset.single_le_sum (f := fun ij : Fin n × Fin m =>
    gaussianIntegerMagnitude (X ij.1 ij.2)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (i,j))).trans
      Nat.lt_log2_self.le⟩

private theorem gaussianIntegerMagnitude_sub_le (x y : GaussianInt) :
    gaussianIntegerMagnitude (x-y)≤gaussianIntegerMagnitude x+gaussianIntegerMagnitude y := by
  rw [sub_eq_add_neg]
  exact (gaussianIntegerMagnitude_add_le _ _).trans_eq (by simp [gaussianIntegerMagnitude])

private theorem gaussianIntegerMagnitude_intCast (k : ℤ) :
    gaussianIntegerMagnitude (k : GaussianInt)=k.natAbs := by simp [gaussianIntegerMagnitude]

private theorem gaussianIntegerMagnitude_identity {n : ℕ} (i j : Fin n) :
    gaussianIntegerMagnitude ((1 : Matrix (Fin n) (Fin n) GaussianInt) i j)≤1 := by
  rw [Matrix.one_apply]
  split <;> decide

theorem responseCoreDyadicFilterNumerator_bits : ∃ c : ℕ, 9≤c ∧ ∀ b i j,
    gaussianIntegerMagnitude (responseCoreDyadicFilterNumerator b i j)≤2^(b+c) := by
  obtain ⟨c,hc⟩ := gaussianIntegerMagnitude_le_two_pow responseCoreMatrixNum
  let f := max c 9
  refine ⟨f+2,by unfold f; omega,fun b i j => ?_⟩
  simp only [responseCoreDyadicFilterNumerator,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  have hI := gaussianIntegerMagnitude_identity i j
  have h₁ := (gaussianIntegerMagnitude_mul_le _ _).trans (Nat.mul_le_mul (Nat.le_refl _) hI :
    gaussianIntegerMagnitude ((responseCoreDyadicFilterDenominator b : ℕ) : GaussianInt)*
      gaussianIntegerMagnitude ((1 : Matrix (Fin 8) (Fin 8) GaussianInt) i j)≤_)
  rw [gaussianIntegerMagnitude_natCast,mul_one,responseCoreDyadicFilterDenominator] at h₁
  have h₂ := (gaussianIntegerMagnitude_mul_le _ _).trans (Nat.mul_le_mul (Nat.le_refl _) (hc i j) :
    gaussianIntegerMagnitude ((2^b : ℕ) : GaussianInt)*gaussianIntegerMagnitude (responseCoreMatrixNum i j)≤_)
  rw [gaussianIntegerMagnitude_natCast,← pow_add] at h₂
  have h₃ := (gaussianIntegerMagnitude_mul_le _ _).trans (Nat.mul_le_mul (Nat.le_refl _) hI :
    gaussianIntegerMagnitude (coreBisectionIndex b : GaussianInt)*
      gaussianIntegerMagnitude ((1 : Matrix (Fin 8) (Fin 8) GaussianInt) i j)≤_)
  rw [gaussianIntegerMagnitude_intCast,mul_one] at h₃
  have h₃' := h₃.trans (coreBisectionIndex_magnitude b).le
  have h₄ : ∀ x ≤ f, (2 : ℕ)^(b+x)≤2^(b+f) := fun x hx =>
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hx _)
  have hSum := Nat.add_le_add (Nat.add_le_add (h₁.trans (h₄ 9 (le_max_right _ _)))
    (h₂.trans (h₄ c (le_max_left _ _)))) (h₃'.trans (h₄ 3 (by unfold f; omega)))
  refine (gaussianIntegerMagnitude_add_le _ _).trans ((Nat.add_le_add_right (gaussianIntegerMagnitude_sub_le _ _) _).trans
    (hSum.trans ?_))
  rw [← Nat.add_assoc b, pow_add _ (b+f)]
  change 2^(b+f)+2^(b+f)+2^(b+f)≤2^(b+f)*4
  omega

theorem gaussianRationalOfPacked_bits {n m : ℕ} (X : Matrix (Fin n) (Fin m) GaussianInt)
    {d p q : ℕ} (hd : 0<d) (hD : d≤2^q) (hM : ∀ i j, gaussianIntegerMagnitude (X i j)≤2^p) (i : Fin n) (j : Fin m) :
    GaussianRatFitsBits (p+q+2) (gaussianRationalOfPacked X d i j) := by
  have hN := hM i j
  unfold gaussianIntegerMagnitude at hN
  have h₁ : ∀ {k : ℤ}, k.natAbs≤2^p → RatFitsBits (p+1) (k : ℚ) := fun h =>
    ratFitsBits_intCast _ (h.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))) (by omega)
  have h₂ : RatFitsBits (q+1) (1/(d : ℚ)) := by
    rw [one_div]
    exact ratFitsBits_inv (ratFitsBits_natCast _ (hD.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
      (by omega)) (by positivity)
  change RatFitsBits (p+q+2) ((1/(d : ℚ))*((X i j).re : ℚ)) ∧
    RatFitsBits (p+q+2) ((1/(d : ℚ))*((X i j).im : ℚ))
  exact ⟨ratFitsBits_mono (by omega) (ratFitsBits_mul h₂ (h₁ (by omega))),
    ratFitsBits_mono (by omega) (ratFitsBits_mul h₂ (h₁ (by omega)))⟩

theorem responseProjectedCalibrationDyadic_bits : ∃ c : ℕ, ∀ b k i j,
    GaussianRatFitsBits (c+3*(b+c)*k) (responseProjectedCalibrationDyadic b k i j) := by
  obtain ⟨c,hc,hX⟩ := responseCoreDyadicFilterNumerator_bits
  obtain ⟨s,hS⟩ := gaussianIntegerMagnitude_le_two_pow responseCalibrationBasisNum
  let C := c+s+258
  refine ⟨C,fun b k i j => ?_⟩
  have hN : 8≤(2 : ℕ)^(b+c) := by
    change (2 : ℕ)^3≤_
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hAction := gaussianPowerAction_operand_bits (responseCoreDyadicFilterNumerator b) responseCalibrationBasisNum
    (b+c) s hN (hX b) hS k
  have hDen : responseCoreDyadicFilterDenominator b ^ k*2^256≤(2 : ℕ)^((b+c)*k+256) := by
    unfold responseCoreDyadicFilterDenominator
    rw [← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
  have hPos : 0<responseCoreDyadicFilterDenominator b^k*2^256 := by unfold responseCoreDyadicFilterDenominator; positivity
  rw [← responseProjectedCalibrationDyadicPacked_eq]
  exact (gaussianRationalOfPacked_bits _ hPos hDen hAction i j).mono (by
    unfold C
    ring_nf
    omega)

theorem eagerGramInverseSqrtNewton_bits {n : ℕ} (G : Matrix (Fin n) (Fin n) GaussianRat)
    (p h offset : ℕ) (hG : ∀ i j, GaussianRatFitsBits p (G i j)) (i j : Fin n) :
    let b := max (n.log2+1) ((2*n*n+1)*p+1)
    let A := (4*b+4)*4^offset
    GaussianRatFitsBits (2*(A*h^2+A)+2) (eagerGramInverseSqrtNewton G (h.log2+offset) i j) := by
  intro b A
  let k := h.log2+offset
  let C := gaussianMatrixNumerator G
  let d := gaussianMatrixDenominator G
  let S := gaussianNewtonPacked C d k
  obtain ⟨hd,hC⟩ := gaussianMatrixPacking_bits G p hG
  have hN : n≤2^b := Nat.lt_log2_self.le.trans (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hMax : 2^((2*n*n+1)*p+1)≤(2 : ℕ)^b := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
  obtain ⟨hD,hM⟩ := gaussianNewtonPacked_operand_bits C d b k hN (hd.trans hMax) (fun i j => (hC i j).trans hMax)
  have hBound := gaussianNewtonPacked_polynomial_bits b h offset
  have hPos : 0<S.2 := gaussianNewtonPacked_den_pos C d k (gaussianMatrixDenominator_pos G)
  have hEntry := gaussianRationalOfPacked_bits S.1 hPos hD hM i j
  have hExact : gaussianRationalOfPacked S.1 S.2 i j=eagerGramInverseSqrtNewton G k i j := by
    rw [← gaussianNewtonRational_packed_eq]
    change (gaussianRatScale (1/(S.2 : ℚ)) (gaussianIntRat (S.1 i j)))=
      gaussianRatScale (S.2 : ℚ)⁻¹ (gaussianIntRat (S.1 i j))
    rw [one_div]
  rw [hExact] at hEntry
  change (4*b+4)*4^k≤A*h^2+A at hBound
  exact hEntry.mono (by change (4*b+4)*4^k+((4*b+4)*4^k)+2≤2*(A*h^2+A)+2; omega)

def responseCoreBasisBitBound (c p : ℕ) : ℕ :=
  let precision := 5*p+30
  let steps := 256*(precision+1)
  let seed := c+3*(precision+steps+2+c)*steps
  let gram := 9*(1+8*(4*seed+2))+3
  let polar := (4*gram+4)*4
  let w := 2*(polar*(p+4)^2+polar)+2
  1+2*(2*(seed+w)+2)

theorem responseRationalCoreBasis_bits : ∃ c : ℕ, ∀ p i j,
    GaussianRatFitsBits (responseCoreBasisBitBound c p) (responseRationalCoreBasis p i j) := by
  obtain ⟨c,hc⟩ := responseProjectedCalibrationDyadic_bits
  refine ⟨c,fun p i j => ?_⟩
  let k := (p+4).log2+1
  let y := p+4*k+10
  let steps := 256*(y+1)
  let Y := 5*p+30
  let S := 256*(Y+1)
  let B := c+3*(Y+S+2+c)*S
  let V := eagerFiniteMatrix (responseProjectedCalibrationApprox y)
  let G := eagerFiniteMatrix (Vᴴ*V)
  have hk : k≤p+5 := by dsimp only [k]; exact Nat.succ_le_succ (Nat.log2_le_self _)
  have hy : y≤Y := by dsimp only [y,Y]; omega
  have hsteps : steps≤S := Nat.mul_le_mul_left _ (Nat.succ_le_succ hy)
  have hV : ∀ i j, GaussianRatFitsBits B (V i j) := by
    intro i j
    have hb : c+3*(y+steps+2+c)*steps≤B := by dsimp only [B]; gcongr
    change GaussianRatFitsBits B (eagerFiniteMatrix (responseProjectedCalibrationApprox y) i j)
    rw [eagerFiniteMatrix_apply]
    exact (hc (y+steps+2) steps i j).mono hb
  have hG : ∀ i j, GaussianRatFitsBits (1+8*(4*B+2)) (G i j) := by
    intro i j
    change GaussianRatFitsBits (1+8*(4*B+2)) (eagerFiniteMatrix (Vᴴ*V) i j)
    rw [eagerFiniteMatrix_apply]
    have h := GaussianRatFitsBits.matrix_mul (A := Vᴴ) (B := V) (fun i j => (hV j i).star) hV i j
    exact h.mono (by simp only [Fintype.card_fin]; ring_nf; omega)
  let J := 9*(1+8*(4*B+2))+3
  let A := (4*J+4)*4
  let W := 2*(A*(p+4)^2+A)+2
  have hPolar (i j : Fin 2) : GaussianRatFitsBits W (eagerGramInverseSqrtNewton G k i j) := by
    have h := eagerGramInverseSqrtNewton_bits G _ (p+4) 1 hG i j
    dsimp only at h
    have hJ : max ((2 : ℕ).log2+1) ((2*2*2+1)*(1+8*(4*B+2))+1)≤J := by
      rw [max_le_iff]
      change 2≤J ∧ 9*(1+8*(4*B+2))+1≤J
      unfold J
      omega
    apply h.mono
    unfold W A
    gcongr <;> decide
  have h := GaussianRatFitsBits.matrix_mul hV hPolar i j
  change GaussianRatFitsBits (1+2*(2*(B+W)+2)) ((V*eagerGramInverseSqrtNewton G k) i j)
  simpa only [Fintype.card_fin] using h

end QMA1D
