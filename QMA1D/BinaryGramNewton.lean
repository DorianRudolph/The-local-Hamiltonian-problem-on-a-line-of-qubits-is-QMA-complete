import QMA1D.BinaryGaussianPacking
import QMA1D.BinaryNewtonLoop
import QMA1D.BinaryGaussianRatEntries
import QMA1D.RationalCorePackedBits

/-! Charged Gram normalization with the exact Newton iteration used by the compilers. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def binaryGramInverseSqrt {n : ℕ} (G : Matrix (Fin n) (Fin n) BinaryGaussianRat) (k : ℕ) :
    Matrix (Fin n) (Fin n) BinaryGaussianRat × ℕ :=
  let C := binaryPackGaussianMatrix G
  let N := binaryNewtonLoop C.1.num C.1.den k
  let R := binaryPackedMatrixRational (binaryEncodeRational 1) N.1
  (R.1,C.2+N.2+R.2+1)

theorem binaryGramInverseSqrt_exact {n : ℕ} (G : Matrix (Fin n) (Fin n) BinaryGaussianRat) (k : ℕ)
    (h : ∀ i j, (G i j).re.Canonical ∧ (G i j).im.Canonical) :
    let R := (binaryGramInverseSqrt G k).1
    (∀ i j, (R i j).re.Canonical ∧ (R i j).im.Canonical) ∧
      R.map BinaryGaussianRat.value=eagerGramInverseSqrtNewton (G.map BinaryGaussianRat.value) k := by
  intro R
  let C := (binaryPackGaussianMatrix G).1
  let N := (binaryNewtonLoop C.num C.den k).1
  obtain ⟨hc,hd⟩ := binaryPackGaussianMatrix_exact G h
  have hN := binaryNewtonLoop_exact C.num C.den k
  change C.num.map BinaryGaussianInteger.value=_ at hc
  change binaryValueLE C.den=_ at hd
  rw [hc,hd] at hN
  obtain ⟨hCan,hExact⟩ := binaryPackedMatrixRational_exact (binaryEncodeRational 1) N (binaryEncodeRational_canonical _)
  refine ⟨hCan,?_⟩
  change (binaryPackedMatrixRational (binaryEncodeRational 1) N).1.map BinaryGaussianRat.value=_
  rw [hExact,← gaussianNewtonRational_packed_eq,gaussianNewtonRational]
  simp only [binaryEncodeRational_exact,one_div]
  have hNum := congrArg Prod.fst hN
  have hDen := congrArg Prod.snd hN
  change N.num.map BinaryGaussianInteger.value=_ at hNum
  change binaryValueLE N.den=_ at hDen
  rw [hNum,hDen]

def binaryGramInverseSqrtBudget (n w h offset : ℕ) : ℕ :=
  let p := 3*binaryPackGaussianWidth n w+n+1
  let B := (4*p+4)*4^offset
  let W := B*h^2+B+1
  binaryPackGaussianBudget n w+(n*n+1+(h+offset)*(binaryNewtonStepBudget n W+1))+
    binaryPackedMatrixRationalBudget n n W 1+1

theorem binaryGramInverseSqrt_cost {n : ℕ} (G : Matrix (Fin n) (Fin n) BinaryGaussianRat) (w h offset : ℕ)
    (hG : ∀ i j, (G i j).fits w) :
    (binaryGramInverseSqrt G (h.log2+offset)).2≤binaryGramInverseSqrtBudget n w h offset := by
  let C := binaryPackGaussianMatrix G
  let p := 3*binaryPackGaussianWidth n w+n+1
  let B := (4*p+4)*4^offset
  let W := B*h^2+B+1
  let N := binaryNewtonLoop C.1.num C.1.den (h.log2+offset)
  obtain ⟨hD,hC,hPack⟩ := binaryPackGaussianMatrix_resources G w hG
  have hDp : C.1.den.length≤p := hD.trans (by dsimp only [p]; omega)
  have hd : binaryValueLE C.1.den≤2^p := (binaryValueLE_lt_radix _).le.trans (Nat.pow_le_pow_right (by decide) hDp)
  have hn : n≤2^p := (Nat.lt_two_pow_self (n := n)).le.trans (Nat.pow_le_pow_right (by decide) (by dsimp only [p]; omega))
  have hCp (i j : Fin n) : (C.1.num i j).fits p ∧ gaussianIntegerMagnitude (C.1.num i j).value≤2^p := by
    obtain ⟨hr,hi⟩ := hC i j
    have hW : 3*binaryPackGaussianWidth n w+1≤p := by dsimp only [p]; omega
    exact ⟨⟨hr.trans (by omega),hi.trans (by omega)⟩,
      ((C.1.num i j).magnitude_le_of_fits _ (hC i j)).trans (Nat.pow_le_pow_right (by decide) hW)⟩
  have hNC := binaryNewtonLoop_polynomial_cost C.1.num C.1.den p h offset hDp hd hn hCp
  obtain ⟨hDen,hNum⟩ := binaryNewtonLoop_fits_of_magnitude C.1.num C.1.den p (h.log2+offset) hd hn (fun i j => (hCp i j).2)
  have hNP := Nat.add_le_add_right (gaussianNewtonPacked_polynomial_bits p h offset) 1
  have hScale : (binaryEncodeRational 1).Canonical ∧ RatFitsBits 1 (binaryEncodeRational 1).value := by
    exact ⟨binaryEncodeRational_canonical 1,by rw [binaryEncodeRational_exact]; unfold RatFitsBits; decide⟩
  have hR := binaryPackedMatrixRational_cost (binaryEncodeRational 1) N.1 W 1 hScale (hDen.trans hNP) (fun i j =>
    ⟨(hNum i j).1.trans hNP,(hNum i j).2.trans hNP⟩)
  change C.2+N.2+(binaryPackedMatrixRational (binaryEncodeRational 1) N.1).2+1≤_
  change N.2≤n*n+1+(h+offset)*(binaryNewtonStepBudget n W+1) at hNC
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hPack hNC) hR) _

def binaryGramInverseSqrtWidth (n w h offset : ℕ) : ℕ :=
  let b := max (n.log2+1) ((2*n*n+1)*w+1)
  let A := (4*b+4)*4^offset
  2*(A*h^2+A)+2

theorem binaryGramInverseSqrt_bits {n : ℕ} (G : Matrix (Fin n) (Fin n) BinaryGaussianRat) (w h offset : ℕ)
    (hG : ∀ i j, (G i j).fits w) (i j : Fin n) :
    ((binaryGramInverseSqrt G (h.log2+offset)).1 i j).fits (binaryGramInverseSqrtWidth n w h offset) := by
  obtain ⟨hc,he⟩ := binaryGramInverseSqrt_exact G (h.log2+offset) (fun i j => ⟨(hG i j).1.1,(hG i j).2.1⟩)
  have hWidth := eagerGramInverseSqrtNewton_bits (G.map BinaryGaussianRat.value) w h offset
    (fun i j => BinaryGaussianRat.value_fits (hG i j)) i j
  have hEntry := congrArg (fun M : Matrix (Fin n) (Fin n) GaussianRat => M i j) he
  change ((binaryGramInverseSqrt G (h.log2+offset)).1 i j).value=_ at hEntry
  rw [← hEntry] at hWidth
  exact BinaryGaussianRat.fits_of_value (hc i j) hWidth

end QMA1D
