import QMA1D.BinaryHNNLocalBond

/-! Assemble onsite and bond terms into the binary 64 by 64 HNN coefficients. -/

namespace QMA1D

open Matrix BinaryRationalExpression BinaryGaussianExpression
open scoped Kronecker

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryHNNSiteExpression (length ancillas i : ℕ) (D J : BinaryRational) (y x : HNNBasis) :
    BinaryGaussianExpression :=
  let l := if i=0 then (real (.word D)).mul (projector (decide (y=x) && !hnnLeftAllowed y.label)) else projector false
  let r := if i+1=length then ((real (.word D)).mul (projector (decide (y=x) && !hnnRightAllowed y.label))).add
      (projector (decide (y=x) && (y == .active false))) else projector false
  let a := if i%2=0 ∧ i/2<ancillas then (real (.word J)).mul
      (projector (decide (y=x) && (y == (if i==0 then .active true else .data true)))) else projector false
  (l.add r).add a

theorem binaryHNNSiteExpression_value (length ancillas i : ℕ) (D J : BinaryRational) (y x : HNNBasis) :
    (binaryHNNSiteExpression length ancillas i D J y x).value=hnnRationalPhysicalSite length ancillas i D.value J.value y x := by
  simp only [binaryHNNSiteExpression,hnnRationalPhysicalSite,Matrix.add_apply]
  by_cases hy : y=x <;> split_ifs <;> simp [hy,Matrix.smul_apply,smul_eq_mul,projector,hnnRationalProjector]

theorem binaryHNNSiteExpression_resources (length ancillas i : ℕ) (D J : BinaryRational) (y x : HNNBasis)
    (w : ℕ) (hw : 0<w) (hD : D.Canonical ∧ RatFitsBits w D.value) (hJ : J.Canonical ∧ RatFitsBits w J.value) :
    (binaryHNNSiteExpression length ancillas i D J y x).literalsBounded w ∧
      (binaryHNNSiteExpression length ancillas i D J y x).sizeBounded 28 := by
  let L (f : Bool) := (real (.word D)).mul (projector f)
  let R (f : Bool) := (real (.word J)).mul (projector f)
  have hL (f) : (L f).literalsBounded w := mul_literals (real_literals _ _ hw hD) (projector_literals _ _ hw)
  have hR (f) : (R f).literalsBounded w := mul_literals (real_literals _ _ hw hJ) (projector_literals _ _ hw)
  have hLs (f) : (L f).sizeBounded 8 := mul_size (show (real (.word D)).sizeBounded 1 from ⟨le_rfl,le_rfl⟩) (projector_size _)
  have hRs (f) : (R f).sizeBounded 8 := mul_size (show (real (.word J)).sizeBounded 1 from ⟨le_rfl,le_rfl⟩) (projector_size _)
  have lift {e : BinaryGaussianExpression} {s t : ℕ} (h : e.sizeBounded s) (h' : s≤t) : e.sizeBounded t :=
    ⟨h.1.trans h',h.2.trans h'⟩
  have hGuard (test : Prop) [Decidable test] (E : BinaryGaussianExpression) (s : ℕ) (hs : 1≤s)
      (he : E.literalsBounded w) (hS : E.sizeBounded s) :
      let Z := if test then E else projector false
      Z.literalsBounded w ∧ Z.sizeBounded s := by
    dsimp only
    split
    · exact ⟨he,hS⟩
    · exact ⟨projector_literals _ _ hw,lift (projector_size _) hs⟩
  have hl := hGuard (i=0) (L (decide (y=x) && !hnnLeftAllowed y.label)) 8 (by decide) (hL _) (hLs _)
  have hr := hGuard (i+1=length)
    ((L (decide (y=x) && !hnnRightAllowed y.label)).add (projector (decide (y=x) && (y == .active false))))
    10 (by decide) (add_literals (hL _) (projector_literals _ _ hw)) (add_size (hLs _) (projector_size _))
  have ha := hGuard (i%2=0 ∧ i/2<ancillas)
    (R (decide (y=x) && (y == (if i==0 then .active true else .data true)))) 8 (by decide) (hR _) (hRs _)
  exact ⟨add_literals (add_literals hl.1 hr.1) ha.1,add_size (add_size hl.2 hr.2) ha.2⟩

def binaryHNNGroupedExpression (width ancillas n : ℕ) (D J scale : BinaryRational)
    (gate : Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (e : Fin (n+1)) (y x : Fin 64) :
    BinaryGaussianExpression :=
  let ys := (finProdFinEquiv (m := 8) (n := 8)).symm y
  let xs := (finProdFinEquiv (m := 8) (n := 8)).symm x
  let yb := (hnnBasisOfIndex ys.1,hnnBasisOfIndex ys.2)
  let xb := (hnnBasisOfIndex xs.1,hnnBasisOfIndex xs.2)
  let h := binaryHNNPhysicalBondExpression width e.val D J gate yb xb
  let l := if ys.2=xs.2 then binaryHNNSiteExpression (n+2) ancillas e.val D J yb.1 xb.1 else projector false
  let r := if e=Fin.last n ∧ ys.1=xs.1 then binaryHNNSiteExpression (n+2) ancillas (n+1) D J yb.2 xb.2 else projector false
  (real (.word scale)).mul ((h.add l).add r)

theorem binaryHNNGroupedExpression_value (width ancillas n : ℕ) (D J scale : BinaryRational)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (e : Fin (n+1)) (y x : Fin 64) :
    (binaryHNNGroupedExpression width ancillas n D J scale (gate e) e y x).value=
      (gaussianRatScale scale.value 1 • hnnRationalGroupedBond width ancillas n D.value J.value
        (fun i => (gate i).map BinaryGaussianRat.value) e) y x := by
  simp only [binaryHNNGroupedExpression,hnnRationalGroupedBond,BinaryGaussianExpression.mul_value,real_value,
    BinaryRationalExpression.word_value,BinaryGaussianExpression.add_value,binaryHNNPhysicalBondExpression_value,
    Matrix.smul_apply,smul_eq_mul,Matrix.submatrix_apply,Matrix.add_apply,Matrix.kroneckerMap_apply,
    Equiv.prodCongr_apply,Matrix.one_apply]
  have hEq : hnnBasisIndexEquiv.symm=hnnBasisOfIndex := rfl
  simp only [hEq]
  split_ifs <;> simp_all [binaryHNNSiteExpression_value,projector,Prod.map,Matrix.one_apply]

theorem binaryHNNGroupedExpression_resources (width ancillas n : ℕ) (D J scale : BinaryRational)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (e : Fin (n+1)) (y x : Fin 64)
    (w : ℕ) (hw : 0<w)
    (hD : D.Canonical ∧ RatFitsBits w D.value) (hJ : J.Canonical ∧ RatFitsBits w J.value)
    (ht : scale.Canonical ∧ RatFitsBits w scale.value) (hG : ∀ i j, (gate e i j).fits w) :
    let E := binaryHNNGroupedExpression width ancillas n D J scale (gate e) e y x
    E.literalsBounded w ∧ E.sizeBounded 508 := by
  let E := binaryHNNGroupedExpression width ancillas n D J scale (gate e) e y x
  have hPhys (a b) := binaryHNNPhysicalBondExpression_resources width e.val D J (gate e) a b w hw hD hJ hG
  have hSite (i a b) := binaryHNNSiteExpression_resources (n+2) ancillas i D J a b w hw hD hJ
  have hSiteIf (i a b) (test : Prop) [Decidable test] :
      let S := if test then binaryHNNSiteExpression (n+2) ancillas i D J a b else projector false
      S.literalsBounded w ∧ S.sizeBounded 28 := by
    intro S
    unfold S
    split
    · exact hSite ..
    · exact ⟨projector_literals _ _ hw,⟨(projector_size _).1.trans (by decide),(projector_size _).2.trans (by decide)⟩⟩
  have hLit : E.literalsBounded w :=
    mul_literals (real_literals _ _ hw ht) (add_literals (add_literals (hPhys ..).1 (hSiteIf ..).1) (hSiteIf ..).1)
  have hSize : E.sizeBounded 508 :=
    mul_size (show (real (.word scale)).sizeBounded 1 from ⟨le_rfl,le_rfl⟩)
      (add_size (add_size (hPhys ..).2 (hSiteIf ..).2) (hSiteIf ..).2)
  exact ⟨hLit,hSize⟩

theorem binaryHNNGroupedExpression_spec (width ancillas n : ℕ) (D J scale : BinaryRational)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) BinaryGaussianRat) (e : Fin (n+1)) (y x : Fin 64)
    (w : ℕ) (hw : 0<w)
    (hD : D.Canonical ∧ RatFitsBits w D.value) (hJ : J.Canonical ∧ RatFitsBits w J.value)
    (ht : scale.Canonical ∧ RatFitsBits w scale.value) (hG : ∀ i j, (gate e i j).fits w) :
    let R := (binaryHNNGroupedExpression width ancillas n D J scale (gate e) e y x).run
    R.1.value=(gaussianRatScale scale.value 1 • hnnRationalGroupedBond width ancillas n D.value J.value
        (fun i => (gate i).map BinaryGaussianRat.value) e) y x ∧
      R.1.fits (508*(w+1)) ∧ R.2≤1016*stepBudget (508*(w+1))+2 := by
  let E := binaryHNNGroupedExpression width ancillas n D J scale (gate e) e y x
  obtain ⟨hLit,hSize⟩ := binaryHNNGroupedExpression_resources width ancillas n D J scale gate e y x w hw hD hJ ht hG
  obtain ⟨he,hF,hC⟩ := BinaryGaussianExpression.run_spec E w 508 hLit hSize
  exact ⟨he.trans (binaryHNNGroupedExpression_value width ancillas n D J scale gate e y x),hF,hC⟩

end QMA1D
