import QMA1D.BinaryExpressionSums
import QMA1D.BinaryVandermondeSolve
import QMA1D.RationalReadoutBits
import QMA1D.EagerFiniteTable

/-! Charged computation of the two interpolation vectors and rank-one correction. -/

namespace QMA1D

open BinaryRationalExpression

set_option maxHeartbeats 1500000

def binaryReadoutFunctional {n : ℕ} (c x : Fin n → BinaryRational) (h : BinaryRational) : BinaryRationalExpression :=
  sumFin fun i => ((word (c i)).mul ((word h).pow (n-i.val))).mul (word (x i))

def binaryReadoutCorrectionExpression {n : ℕ} (c v w : Fin n → BinaryRational) (h : BinaryRational)
    (i : Fin n) : BinaryRationalExpression :=
  let θ := (binaryReadoutFunctional c v h).div ((inputConstant 1).sub (binaryReadoutFunctional c w h))
  (word (v i)).add (θ.mul (word (w i)))

theorem binaryReadoutFunctional_value {n : ℕ} (c x : Fin n → BinaryRational) (h : BinaryRational) :
    (binaryReadoutFunctional c x h).value=∑ i, (c i).value*h.value^(n-i.val)*(x i).value := by
  simp [binaryReadoutFunctional]

theorem binaryReadoutCorrectionExpression_value {n : ℕ} (c v w : Fin n → BinaryRational) (h : BinaryRational) (i : Fin n) :
    let ell (x : Fin n → BinaryRational) := ∑ i, (c i).value*h.value^(n-i.val)*(x i).value
    (binaryReadoutCorrectionExpression c v w h i).value=(v i).value+(ell v/(1-ell w))*(w i).value := by
  simp [binaryReadoutCorrectionExpression,binaryReadoutFunctional_value]

theorem binaryReadoutCorrectionExpression_size {n : ℕ} (c v w : Fin n → BinaryRational) (h : BinaryRational) (i : Fin n) :
    (binaryReadoutCorrectionExpression c v w h i).size≤11+2*(n*(6+2*n)) := by
  have hL (x : Fin n → BinaryRational) : (binaryReadoutFunctional c x h).size≤1+n*(6+2*n) := by
    rw [show 6+2*n=5+2*n+1 by omega]
    apply sumFin_size_le _ (5+2*n)
    intro r
    change 1+((word h).pow (n-r.val)).size+1+1+1≤5+2*n
    rw [pow_size]
    simp only [size]
    have := Nat.sub_le n r.val
    omega
  have hv := hL v
  have hw := hL w
  change 1+(((binaryReadoutFunctional c v h).size+
    (1+((binaryReadoutFunctional c w h).size+1)+1+1)+1)+1+1)+1≤_
  omega

theorem binaryReadoutCorrectionExpression_bounded {n : ℕ} (c v d : Fin n → BinaryRational) (h : BinaryRational)
    (i : Fin n) (w : ℕ) (hw : 0<w)
    (hc : ∀ j, (c j).Canonical ∧ RatFitsBits w (c j).value)
    (hv : ∀ j, (v j).Canonical ∧ RatFitsBits w (v j).value)
    (hd : ∀ j, (d j).Canonical ∧ RatFitsBits w (d j).value)
    (hh : h.Canonical ∧ RatFitsBits w h.value) : (binaryReadoutCorrectionExpression c v d h i).literalsBounded w := by
  have h1 := inputConstant_bound 1 w (ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (1:ℚ)))
  have hL (x : Fin n → BinaryRational) (hx : ∀ j, (x j).Canonical ∧ RatFitsBits w (x j).value) :
      (binaryReadoutFunctional c x h).literalsBounded w :=
    sumFin_bounded _ w hw (fun i => ⟨⟨hc i,pow_bounded (word h) _ w hw hh⟩,hx i⟩)
  exact ⟨hv i,⟨hL v hv,h1,hL d hd⟩,hd i⟩

def binaryReadoutCorrection {n : ℕ} (a c z g : Fin n → BinaryRational) (h : BinaryRational) (i : Fin n) : BinaryRational × ℕ :=
  let vIn := eagerFiniteVector fun j => (z j).multiply (g j)
  let wIn := eagerFiniteVector fun j => ((word (a j)).pow n).run
  let v := eagerFiniteVector (binaryVandermondeSolve a (fun j => (vIn j).1))
  let w := eagerFiniteVector (binaryVandermondeSolve a (fun j => (wIn j).1))
  let R := (binaryReadoutCorrectionExpression c (fun j => (v j).1) (fun j => (w j).1) h i).run
  (R.1,R.2+∑ j, ((vIn j).2+(wIn j).2+(v j).2+(w j).2+5))

theorem binaryReadoutCorrection_exact {n : ℕ} (a c z g : Fin n → BinaryRational) (h : BinaryRational) (i : Fin n)
    (ha : ∀ j, (a j).Canonical) (hc : ∀ j, (c j).Canonical) (hz : ∀ j, (z j).Canonical)
    (hg : ∀ j, (g j).Canonical) (hh : h.Canonical) :
    (binaryReadoutCorrection a c z g h i).1.Canonical ∧
      (binaryReadoutCorrection a c z g h i).1.value=rationalReadoutCorrection
        (fun j => (a j).value) (fun j => (c j).value) (fun j => (z j).value) (fun j => (g j).value) h.value i := by
  let vIn := eagerFiniteVector fun j => (z j).multiply (g j)
  let wIn := eagerFiniteVector fun j => ((word (a j)).pow n).run
  let v := eagerFiniteVector (binaryVandermondeSolve a (fun j => (vIn j).1))
  let d := eagerFiniteVector (binaryVandermondeSolve a (fun j => (wIn j).1))
  obtain ⟨A,hA⟩ := finiteRatEntryBits (fun j => (a j).value)
  have hW (j : Fin n) : (wIn j).1.Canonical ∧ (wIn j).1.value=(a j).value^n := by
    have hv := pow_bounded (word (a j)) n (A+1) (by omega) ⟨ha j,ratFitsBits_mono (Nat.le_succ _) (hA j)⟩
    simpa only [wIn,eagerFiniteVector_eq,pow_value,word_value] using run_exact ((word (a j)).pow n) (A+1) hv
  have hV (j : Fin n) : (vIn j).1.Canonical ∧ (vIn j).1.value=(z j).value*(g j).value := by
    simpa only [vIn,eagerFiniteVector_eq] using And.intro (BinaryRational.multiply_canonical (hz j) (hg j))
      ((z j).multiply_exact (g j) (hz j).2.2.1 (hg j).2.2.1)
  have hv' (j : Fin n) := binaryVandermondeSolve_exact a (fun j => (vIn j).1) j ha (fun i => (hV i).1)
  have hd' (j : Fin n) := binaryVandermondeSolve_exact a (fun j => (wIn j).1) j ha (fun i => (hW i).1)
  obtain ⟨C,hC⟩ := finiteRatEntryBits (fun j => (c j).value)
  obtain ⟨V,hV'⟩ := finiteRatEntryBits (fun j => (v j).1.value)
  obtain ⟨D,hD⟩ := finiteRatEntryBits (fun j => (d j).1.value)
  obtain ⟨H,hH⟩ := finiteRatEntryBits (fun _ : Unit => h.value)
  let W := C+V+D+H+1
  let E := binaryReadoutCorrectionExpression c (fun j => (v j).1) (fun j => (d j).1) h i
  have hBound : E.literalsBounded W := binaryReadoutCorrectionExpression_bounded c _ _ h i W (by dsimp only [W]; omega)
    (fun j => ⟨hc j,ratFitsBits_mono (by dsimp only [W]; omega) (hC j)⟩)
    (fun j => ⟨by simpa only [v,eagerFiniteVector_eq] using (hv' j).1,ratFitsBits_mono (by dsimp only [W]; omega) (hV' j)⟩)
    (fun j => ⟨by simpa only [d,eagerFiniteVector_eq] using (hd' j).1,ratFitsBits_mono (by dsimp only [W]; omega) (hD j)⟩)
    ⟨hh,ratFitsBits_mono (by dsimp only [W]; omega) (hH ())⟩
  obtain ⟨hCan,hExact⟩ := E.run_exact W hBound
  refine ⟨hCan,?_⟩
  change E.run.1.value=_
  have heV : (fun j => (v j).1.value)=rationalVandermondeSolve (fun j => (a j).value) (fun j => (z j).value*(g j).value) := by
    funext j
    calc
      _ = _ := by simpa only [v,eagerFiniteVector_eq] using (hv' j).2
      _ = _ := by rw [show (fun j => (vIn j).1.value)=(fun j => (z j).value*(g j).value) from funext fun j => (hV j).2]
  have heD : (fun j => (d j).1.value)=rationalVandermondeSolve (fun j => (a j).value) (fun j => (a j).value^n) := by
    funext j
    calc
      _ = _ := by simpa only [d,eagerFiniteVector_eq] using (hd' j).2
      _ = _ := by rw [show (fun j => (wIn j).1.value)=(fun j => (a j).value^n) from funext fun j => (hW j).2]
  rw [hExact,show E.value=_ from binaryReadoutCorrectionExpression_value c _ _ h i,rationalReadoutCorrection]
  simp only [← heV,← heD]

def binaryVandermondeSolveBudget (n w : ℕ) : ℕ :=
  let D := binaryLagrangeDenominatorWidth n w
  let W := (2*w+D+1)*3^n
  n*(binaryLagrangePolynomialBudget n w+n^2+n+2)+1+n*(rationalInstructionBudget 0 (1+n*(W+1))+2)+n+2

def binaryReadoutCorrectionBudget (n w : ℕ) : ℕ :=
  let p := 1+(n+2)*w
  let M := 11+2*(n*(6+2*n))
  let v := w+rationalVandermondeBits n p
  M*stepBudget (M*(v+1))+n*(rationalInstructionBudget 0 w+
    (1+2*n)*stepBudget ((1+2*n)*(w+1))+2*binaryVandermondeSolveBudget n p+5)

theorem binaryReadoutCorrection_cost {n : ℕ} (a c z g : Fin n → BinaryRational) (h : BinaryRational) (i : Fin n) (w : ℕ)
    (ha : ∀ j, (a j).Canonical ∧ RatFitsBits w (a j).value) (hc : ∀ j, (c j).Canonical ∧ RatFitsBits w (c j).value)
    (hz : ∀ j, (z j).Canonical ∧ RatFitsBits w (z j).value) (hg : ∀ j, (g j).Canonical ∧ RatFitsBits w (g j).value)
    (hh : h.Canonical ∧ RatFitsBits w h.value) :
    (binaryReadoutCorrection a c z g h i).2≤binaryReadoutCorrectionBudget n w := by
  let p := 1+(n+2)*w
  let W := rationalVandermondeBits n p
  let M := 11+2*(n*(6+2*n))
  let vIn := eagerFiniteVector fun j => (z j).multiply (g j)
  let wIn := eagerFiniteVector fun j => ((word (a j)).pow n).run
  let v := eagerFiniteVector (binaryVandermondeSolve a (fun j => (vIn j).1))
  let d := eagerFiniteVector (binaryVandermondeSolve a (fun j => (wIn j).1))
  have hw := ratFitsBits_pos hh.2
  have hp : 0<p := by dsimp only [p]; omega
  have hFit : w≤p := by dsimp only [p]; rw [Nat.add_mul]; omega
  have hA (j : Fin n) : (a j).Canonical ∧ RatFitsBits p (a j).value := ⟨(ha j).1,ratFitsBits_mono hFit (ha j).2⟩
  have hP (j : Fin n) := pow_bounded (word (a j)) n w hw (ha j)
  have hW (j : Fin n) : (wIn j).1.Canonical ∧ RatFitsBits p (wIn j).1.value := by
    obtain ⟨hd,he⟩ := run_exact ((word (a j)).pow n) w (hP j)
    have hB := ratFitsBits_pow (ha j).2 n
    simp only [pow_value,word_value] at he
    have hBw : RatFitsBits p (((word (a j)).pow n).run.1.value) := by
      rw [he]
      exact ratFitsBits_mono (by dsimp only [p]; rw [Nat.add_mul]; omega) hB
    simpa only [wIn,eagerFiniteVector_eq] using And.intro hd hBw
  have hV (j : Fin n) : (vIn j).1.Canonical ∧ RatFitsBits p (vIn j).1.value := by
    simp only [vIn,eagerFiniteVector_eq]
    refine ⟨BinaryRational.multiply_canonical (hz j).1 (hg j).1,?_⟩
    rw [(z j).multiply_exact (g j) (hz j).1.2.2.1 (hg j).1.2.2.1]
    exact ratFitsBits_mono (by dsimp only [p]; rw [Nat.add_mul]; omega) (ratFitsBits_mul (hz j).2 (hg j).2)
  have hv (j : Fin n) : (v j).1.Canonical ∧ RatFitsBits W (v j).1.value := by
    obtain ⟨hCan,hExact⟩ := binaryVandermondeSolve_exact a (fun k => (vIn k).1) j (fun j => (ha j).1) (fun j => (hV j).1)
    simp only [v,eagerFiniteVector_eq]
    rw [hExact]
    exact ⟨hCan,rationalVandermondeSolve_bits _ _ p hp (fun i => (hA i).2) (fun i => (hV i).2) j⟩
  have hd (j : Fin n) : (d j).1.Canonical ∧ RatFitsBits W (d j).1.value := by
    obtain ⟨hCan,hExact⟩ := binaryVandermondeSolve_exact a (fun k => (wIn k).1) j (fun j => (ha j).1) (fun j => (hW j).1)
    simp only [d,eagerFiniteVector_eq]
    rw [hExact]
    exact ⟨hCan,rationalVandermondeSolve_bits _ _ p hp (fun i => (hA i).2) (fun i => (hW i).2) j⟩
  let E := binaryReadoutCorrectionExpression c (fun j => (v j).1) (fun j => (d j).1) h i
  have hBound : E.literalsBounded (w+W) := binaryReadoutCorrectionExpression_bounded c _ _ h i (w+W) (by omega)
    (fun j => ⟨(hc j).1,ratFitsBits_mono (Nat.le_add_right ..) (hc j).2⟩)
    (fun j => ⟨(hv j).1,ratFitsBits_mono (Nat.le_add_left ..) (hv j).2⟩)
    (fun j => ⟨(hd j).1,ratFitsBits_mono (Nat.le_add_left ..) (hd j).2⟩)
    ⟨hh.1,ratFitsBits_mono (Nat.le_add_right ..) hh.2⟩
  have hLen : E.size≤M := binaryReadoutCorrectionExpression_size c _ _ h i
  have hE := (E.run_cost (w+W) (M*(w+W+1)) hBound (Nat.mul_le_mul_right _ hLen)).trans (Nat.mul_le_mul_right _ hLen)
  have hVIn (j : Fin n) : (vIn j).2≤rationalInstructionBudget 0 w := by
    simp only [vIn,eagerFiniteVector_eq]
    exact BinaryRationalFoldOp.applyBinary_cost .product w
      (BinaryRational.fits_of_canonical (hz j).1 (hz j).2) (BinaryRational.fits_of_canonical (hg j).1 (hg j).2)
  have hWIn (j : Fin n) : (wIn j).2≤(1+2*n)*stepBudget ((1+2*n)*(w+1)) := by
    have hs := pow_size (word (a j)) n
    change ((word (a j)).pow n).size=1+n*(1+1) at hs
    have hs : ((word (a j)).pow n).size=1+2*n := hs.trans (by ring)
    have h := run_cost ((word (a j)).pow n) w ((1+2*n)*(w+1)) (hP j) (by rw [hs])
    simpa only [wIn,eagerFiniteVector_eq,hs] using h
  have hVC (j : Fin n) : (v j).2≤binaryVandermondeSolveBudget n p := by
    simp only [v,eagerFiniteVector_eq]
    exact binaryVandermondeSolve_cost a _ j p hA hV
  have hDC (j : Fin n) : (d j).2≤binaryVandermondeSolveBudget n p := by
    simp only [d,eagerFiniteVector_eq]
    exact binaryVandermondeSolve_cost a _ j p hA hW
  let O := rationalInstructionBudget 0 w+(1+2*n)*stepBudget ((1+2*n)*(w+1))+2*binaryVandermondeSolveBudget n p+5
  have hC : (∑ j, ((vIn j).2+(wIn j).2+(v j).2+(d j).2+5))≤n*O :=
    (Finset.sum_le_sum (g := fun _ => O) (fun j _ => by
      have h₁ := hVIn j; have h₂ := hWIn j; have h₃ := hVC j; have h₄ := hDC j
      dsimp only [O]
      omega)).trans_eq (by simp)
  change E.run.2+(∑ j, ((vIn j).2+(wIn j).2+(v j).2+(d j).2+5))≤M*stepBudget (M*(w+W+1))+n*O
  exact Nat.add_le_add hE hC

end QMA1D
