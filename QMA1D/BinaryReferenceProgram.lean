import QMA1D.BinaryReferenceAssembly
import QMA1D.BinaryReferenceLocalProgram
import QMA1D.ResponseSparseOperandBits
import QMA1D.BinaryPartIIResourceAlgebra

/-! The charged binary implementation of the complete unscaled reference field program. -/

namespace QMA1D

open Matrix BinaryRationalExpression

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure BinaryReferenceProgram (m : ℕ) where
  drive : Fin (referenceChainLength m) → PauliAxis → BinaryRational
  controls : Fin (referenceChainLength m) → PauliAxis → BinaryRational
  shift : BinaryRational

def binaryReferenceProgram {m : ℕ} (p : ℕ) (J : Fin m → Fin 9 → BinaryRational)
    (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) BinaryGaussianRat) : BinaryReferenceProgram m × ℕ :=
  let W := binaryResponseCoreBasis p
  let G := binaryResponseGram responseInverseScale p
  let S := eagerFiniteVector fun i => binaryReferenceSiteProgram W.1 (K i)
  let E := eagerFiniteVector fun e => binaryReferenceEdgeProgram p W.1 G.1 (J e)
  let D := eagerFiniteMatrix (Matrix.of fun q b =>
    (binaryReferenceDriveExpression (fun e => (E e).1.1.1) q (responseAxisEquiv.symm b)).run)
  let F := eagerFiniteMatrix (Matrix.of fun q b =>
    (binaryReferenceControlsExpression (fun i => (S i).1.1) (fun e => (E e).1.1.2.1)
      (fun e => (E e).1.1.2.2) q (responseAxisEquiv.symm b)).run)
  let T := (binaryReferenceLocalShiftSum (fun i => (S i).1.2) (fun e => (E e).1.2)).run
  (⟨fun q a => (D q (responseAxisEquiv a)).1,fun q a => (F q (responseAxisEquiv a)).1,T.1⟩,
    W.2+G.2+(∑ i, ((S i).2+1))+(∑ e, ((E e).2+1))+
      (∑ q, ∑ b, ((D q b).2+(F q b).2+2))+T.2+1)

def binaryReferenceProgramAssemblyBudget (m w : ℕ) : ℕ :=
  let d := 1+m*38
  let f := 11+24*m
  let t := 5+4*m
  referenceChainLength m*(3*(d*stepBudget (d*(w+1))+f*stepBudget (f*(w+1))+2))+
    t*stepBudget (t*(w+1))+1

def binaryReferenceProgramOutputWidth (m w : ℕ) : ℕ :=
  (1+m*38+ (11+24*m)+(5+4*m))*(w+1)

def referenceProgramInputMeasure (i : ℕ × ℕ) : ℕ := i.1+i.2

def PolynomialReferenceProgramBudget (B G : ℕ → ℕ) (L S E : ℕ → ℕ → ℕ) : Prop :=
  PolynomialResourceBound id B ∧ PolynomialResourceBound id G ∧
    PolynomialResourceBound referenceProgramInputMeasure (fun i => L i.1 i.2) ∧
    PolynomialResourceBound referenceProgramInputMeasure (fun i => S i.1 i.2) ∧
    PolynomialResourceBound referenceProgramInputMeasure (fun i => E i.1 i.2)

attribute [local irreducible] binaryResponseCoreBasis binaryResponseGram binaryReferenceSiteProgram
  binaryReferenceEdgeProgram responseRationalCoreBasis responseComputedSecondOrder

theorem binaryReferenceProgram_spec :
    ∃ (basisBudget gramBudget : ℕ → ℕ) (localWidth siteBudget edgeBudget : ℕ → ℕ → ℕ),
    PolynomialReferenceProgramBudget basisBudget gramBudget localWidth siteBudget edgeBudget ∧
    (∀ p w, 0<localWidth p w) ∧
    ∀ {m : ℕ} (p w : ℕ) (J : Fin m → Fin 9 → BinaryRational)
      (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) BinaryGaussianRat),
    (∀ e i, (J e i).Canonical ∧ RatFitsBits w (J e i).value) →
    (∀ i a b, (K i a b).fits w) →
    let R := binaryReferenceProgram p J K
    let P := referenceRationalProgram p (fun e i => (J e i).value) (fun i => (K i).map BinaryGaussianRat.value)
    let U := binaryReferenceProgramOutputWidth m (localWidth p w)
    (∀ q a, (R.1.drive q a).Canonical ∧ (R.1.drive q a).value=P.drive q a ∧ RatFitsBits U (R.1.drive q a).value) ∧
    (∀ q a, (R.1.controls q a).Canonical ∧ (R.1.controls q a).value=P.controls q a ∧
      RatFitsBits U (R.1.controls q a).value) ∧
    (R.1.shift.Canonical ∧ R.1.shift.value=P.shift ∧ RatFitsBits U R.1.shift.value) ∧
    R.2≤basisBudget p+gramBudget p+(m+1)*(siteBudget p w+1)+m*(edgeBudget p w+1)+
      binaryReferenceProgramAssemblyBudget m (localWidth p w) := by
  have hb : 0<responseInverseScale := by decide
  obtain ⟨ba,bb,bc,hBasis⟩ := binaryResponseCoreBasis_spec
  obtain ⟨ga,gb,gc,gd,ge,gf,hGram⟩ := binaryResponseGram_spec _ hb
  obtain ⟨wa,hWBits⟩ := responseRationalCoreBasis_bits
  obtain ⟨wc,wq,hGBits⟩ := responseSparseRationalGram_bits _ hb
  obtain ⟨a,c,d,e,hSite⟩ := binaryReferenceSiteProgram_spec
  obtain ⟨aa,b₁,c₁,d₁,e₁,f₁,j₁,k₁,l₁,h₁,g₁,C,a₀,c₀,d₀,e₀,z₀,hEdge⟩ := binaryReferenceEdgeProgram_spec
  let v (p w : ℕ) := 91+w+responseCoreBasisBitBound wa p+responseSparseGramBitBound responseInverseScale wc wq p
  let A (p w : ℕ) := binaryReferenceEdgeProgramOperandWidth C p (v p w)
  let sW (p w : ℕ) := binaryCoreCounterfieldWidth c d (v p w+binaryCoreSiteTargetWidth a (v p w))
  let tW (p w : ℕ) := 11*(binaryReferenceSiteProgramWidth a c d e (v p w)+1)
  let xW (p w : ℕ) := binaryReferenceEdgeProgramWidth C p (v p w)
  let fW (p w : ℕ) := binaryCoreCounterfieldWidth c₀ d₀ (A p w+148*(A p w+a₀+1))
  let eW (p w : ℕ) := 5*(binaryReferenceEdgeFinishWidth a₀ c₀ d₀ e₀ z₀ (A p w)+1)
  let L (p w : ℕ) := 1+sW p w+tW p w+xW p w+fW p w+eW p w
  refine ⟨binaryResponseCoreBasisBudget ba bb bc,binaryResponseGramBudget responseInverseScale ga gb gc gd ge gf,L,
    fun p w => binaryReferenceSiteProgramBudget a c d e (v p w),
    fun p w => binaryReferenceEdgeProgramBudget aa b₁ c₁ d₁ e₁ f₁ j₁ k₁ l₁ h₁ g₁ C a₀ c₀ d₀ e₀ z₀ p (v p w),
    ?_,fun p w => by dsimp only [L]; omega,?_⟩
  · let input := referenceProgramInputMeasure
    have hP : PolynomialResourceBound input (fun i => i.1) :=
      PolynomialResourceBound.linear 1 (by intro i; unfold input referenceProgramInputMeasure; omega)
    have hw : PolynomialResourceBound input (fun i => i.2) :=
      PolynomialResourceBound.linear 1 (by intro i; unfold input referenceProgramInputMeasure; omega)
    have hv : PolynomialResourceBound input (fun i => v i.1 i.2) := by
      simp only [v,responseCoreBasisBitBound,responseSparseGramBitBound,responseInverseSteps]
      solve_polynomial_resource
    have hL : PolynomialResourceBound input (fun i => L i.1 i.2) := by
      simp only [L,sW,tW,xW,fW,eW,A,binaryCoreSiteTargetWidth,binaryReferenceSiteProgramWidth,
        binaryReferenceEdgeProgramOperandWidth,binaryReferenceEdgeProgramWidth,binaryReferenceEdgeFinishWidth,
        binaryCoreCounterfieldTraceWidth,binaryCoreCounterfieldWidth,binaryCoreFieldMatrixWidth,binaryGaussianRatPullbackWidth]
      solve_polynomial_resource
    exact ⟨binaryResponseCoreBasisBudget_polynomial ba bb bc (PolynomialResourceBound.input id),
      binaryResponseGramBudget_polynomial responseInverseScale ga gb gc gd ge gf (PolynomialResourceBound.input id),
      hL,binaryReferenceSiteProgramBudget_polynomial a c d e hv,
      binaryReferenceEdgeProgramBudget_polynomial aa b₁ c₁ d₁ e₁ f₁ j₁ k₁ l₁ h₁ g₁ C a₀ c₀ d₀ e₀ z₀ hP hv⟩
  intro m p w J K hJ hK Out P U
  let W := binaryResponseCoreBasis p
  let G := binaryResponseGram responseInverseScale p
  let S := eagerFiniteVector fun i => binaryReferenceSiteProgram W.1 (K i)
  let E := eagerFiniteVector fun i => binaryReferenceEdgeProgram p W.1 G.1 (J i)
  let D (q : Fin (referenceChainLength m)) (b : Fin 3) :=
    (binaryReferenceDriveExpression (fun i => (E i).1.1.1) q (responseAxisEquiv.symm b)).run
  let F (q : Fin (referenceChainLength m)) (b : Fin 3) :=
    (binaryReferenceControlsExpression (fun i => (S i).1.1) (fun i => (E i).1.1.2.1)
      (fun i => (E i).1.1.2.2) q (responseAxisEquiv.symm b)).run
  let T := (binaryReferenceLocalShiftSum (fun i => (S i).1.2) (fun i => (E i).1.2)).run
  obtain ⟨hWe,hWc,hWC⟩ := hBasis p
  obtain ⟨hGe,hGc,hGC⟩ := hGram p
  have hv : 91≤v p w := by dsimp only [v]; omega
  have hvw : w≤v p w := by dsimp only [v]; omega
  have hW (i j) : (W.1 i j).fits (v p w) := by
    have he := congrArg (fun M : Matrix (Fin 8) (Fin 2) GaussianRat => M i j) hWe
    change (W.1 i j).value=_ at he
    exact BinaryGaussianRat.fits_mono (BinaryGaussianRat.fits_of_value (hWc i j) (he ▸ hWBits p i j))
      (by dsimp only [v]; omega)
  have hG (i j) : (G.1 i j).fits (v p w) := by
    have he := congrArg (fun M : Matrix (Fin 24) (Fin 24) GaussianRat => M i j) hGe
    change (G.1 i j).value=_ at he
    exact BinaryGaussianRat.fits_mono (BinaryGaussianRat.fits_of_value (hGc i j) (he ▸ hGBits p i j))
      (by dsimp only [v]; omega)
  have hS (i : Fin (m+1)) := hSite W.1 (K i) (v p w) hW (fun a b => BinaryGaussianRat.fits_mono (hK i a b) hvw)
  have hE (i : Fin m) := hEdge p (v p w) W.1 G.1 (J i) hv hW hWe hG hGe
    (fun j => ⟨(hJ i j).1,ratFitsBits_mono hvw (hJ i j).2⟩)
  have hLC : 0<L p w := by dsimp only [L]; omega
  have hX (i j) : ((E i).1.1.1 j).fits (L p w) := by
    simp only [E,eagerFiniteVector_eq]
    exact BinaryGaussianRat.fits_mono ((hE i).1 j).1 (by dsimp only [L,xW]; omega)
  have hF (i b) : ((S i).1.1 b).Canonical ∧ RatFitsBits (L p w) ((S i).1.1 b).value := by
    simp only [S,eagerFiniteVector_eq]
    exact ⟨((hS i).1 b).1,ratFitsBits_mono (by dsimp only [L,sW]; omega) ((hS i).1 b).2.2⟩
  have hL (i b) : ((E i).1.1.2.1 b).Canonical ∧ RatFitsBits (L p w) ((E i).1.1.2.1 b).value := by
    simp only [E,eagerFiniteVector_eq]
    exact ⟨((hE i).2.1 b).1,ratFitsBits_mono (by dsimp only [L,fW,A]; omega) ((hE i).2.1 b).2.2⟩
  have hR (i b) : ((E i).1.1.2.2 b).Canonical ∧ RatFitsBits (L p w) ((E i).1.1.2.2 b).value := by
    simp only [E,eagerFiniteVector_eq]
    exact ⟨((hE i).2.2.1 b).1,ratFitsBits_mono (by dsimp only [L,fW,A]; omega) ((hE i).2.2.1 b).2.2⟩
  have hS' (i) : (S i).1.2.Canonical ∧ RatFitsBits (L p w) (S i).1.2.value := by
    simp only [S,eagerFiniteVector_eq]
    exact ⟨(hS i).2.1.1,ratFitsBits_mono (by dsimp only [L,tW]; omega) (hS i).2.1.2.2⟩
  have hE' (i) : (E i).1.2.Canonical ∧ RatFitsBits (L p w) (E i).1.2.value := by
    simp only [E,eagerFiniteVector_eq]
    exact ⟨(hE i).2.2.2.1.1,ratFitsBits_mono (by dsimp only [L,eW,A]; omega) (hE i).2.2.2.1.2.2⟩
  have hD (q b) := binaryReferenceDriveExpression_spec (fun i => (E i).1.1.1) q
    (responseAxisEquiv.symm b) (L p w) hLC hX
  have hF' (q b) := binaryReferenceControlsExpression_spec (fun i => (S i).1.1)
    (fun i => (E i).1.1.2.1) (fun i => (E i).1.1.2.2) q (responseAxisEquiv.symm b) (L p w) hLC hF hL hR
  obtain ⟨hTc,hTe,hTfit,hTC⟩ := binaryReferenceLocalShiftSum_spec (fun i => (S i).1.2) (fun i => (E i).1.2) (L p w) hLC hS' hE'
  let J₀ (i : Fin m) := referenceRationalChartTarget (fun j => (J i j).value)
  let K₀ (i : Fin (m+1)) := (K i).map BinaryGaussianRat.value
  let f₀ (i : Fin (m+1)) := referenceRationalSiteFields p (K₀ i)
  let l₀ (i : Fin m) := referenceRationalByproductFields p (J₀ i) false
  let r₀ (i : Fin m) := referenceRationalByproductFields p (J₀ i) true
  have hXe : (fun i j => ((E i).1.1.1 j).value)=
      (fun i => responseRationalComplexCoordinates (responseRationalCalibration p (J₀ i))) := by
    funext i j
    simpa only [E,eagerFiniteVector_eq,J₀] using ((hE i).1 j).2
  have hFe : (fun i a => ((S i).1.1 a).value)=f₀ := by
    funext i b
    have he := ((hS i).1 b).2.1
    rw [hWe] at he
    simpa only [S,eagerFiniteVector_eq,f₀,K₀,referenceRationalSiteFields,eagerFiniteMatrix_eq] using he
  have hLe : (fun i a => ((E i).1.1.2.1 a).value)=l₀ := by
    funext i b
    simpa only [E,eagerFiniteVector_eq,l₀,J₀] using ((hE i).2.1 b).2.1
  have hRe : (fun i a => ((E i).1.1.2.2 a).value)=r₀ := by
    funext i b
    simpa only [E,eagerFiniteVector_eq,r₀,J₀] using ((hE i).2.2.1 b).2.1
  have hSe (i) : (S i).1.2.value=referenceRationalFieldTrace (responseRationalCoreBasis p) (f₀ i)-
      responseTargetRat*(K₀ i).trace.re/2 := by
    have he := (hS i).2.1.2.1
    rw [hWe] at he
    simpa only [S,eagerFiniteVector_eq,f₀,K₀,referenceRationalSiteFields,eagerFiniteMatrix_eq] using he
  have hEe (i) : (E i).1.2.value=referenceRationalFieldTrace (responseRationalCoreBasis p) (l₀ i)+
      referenceRationalFieldTrace (responseRationalCoreBasis p) (r₀ i)+
      responseRationalPauliCoordinate (responseComputedSecondOrder p (J₀ i)) (0,0) := by
    simpa only [E,eagerFiniteVector_eq,l₀,r₀,J₀] using (hE i).2.2.2.1.2.1
  simp only [Out,binaryReferenceProgram,eagerFiniteMatrix_apply,Matrix.of_apply]
  refine ⟨fun q b => ?_,fun q b => ?_,⟨hTc,?_,?_⟩,?_⟩
  · have he := (hD q (responseAxisEquiv b)).2.1
    rw [hXe] at he
    refine ⟨(hD q (responseAxisEquiv b)).1,?_,ratFitsBits_mono ?_ (hD q (responseAxisEquiv b)).2.2.1⟩
    · simpa only [P,referenceRationalProgram,J₀,D,Equiv.symm_apply_apply] using he
    · exact Nat.mul_le_mul_right _ (by dsimp only [U,binaryReferenceProgramOutputWidth] at *; omega)
  · have he := (hF' q (responseAxisEquiv b)).2.1
    rw [hFe,hLe,hRe] at he
    refine ⟨(hF' q (responseAxisEquiv b)).1,?_,ratFitsBits_mono ?_ (hF' q (responseAxisEquiv b)).2.2.1⟩
    · simpa only [P,referenceRationalProgram,J₀,f₀,K₀,l₀,r₀,F,Equiv.symm_apply_apply] using he
    · exact Nat.mul_le_mul_right _ (by dsimp only [U,binaryReferenceProgramOutputWidth] at *; omega)
  · change T.1.value=P.shift
    rw [hTe]
    simp only [hSe,hEe,P,referenceRationalProgram,J₀,f₀,K₀,l₀,r₀,eagerFiniteMatrix_eq]
  · have ht : 5+4*m≤1+m*38+(11+24*m)+(5+4*m) := by omega
    exact ratFitsBits_mono (Nat.mul_le_mul_right (L p w+1) ht) hTfit
  · let Bs := binaryReferenceSiteProgramBudget a c d e (v p w)
    let Be := binaryReferenceEdgeProgramBudget aa b₁ c₁ d₁ e₁ f₁ j₁ k₁ l₁ h₁ g₁ C a₀ c₀ d₀ e₀ z₀ p (v p w)
    have hSC : (∑ i, ((S i).2+1))≤(m+1)*(Bs+1) := by
      calc
        _ ≤ ∑ _ : Fin (m+1), (Bs+1) := Finset.sum_le_sum (fun i _ => Nat.add_le_add_right
          (by simpa only [S,eagerFiniteVector_eq] using (hS i).2.2) 1)
        _ = _ := by simp
    have hEC : (∑ i, ((E i).2+1))≤m*(Be+1) := by
      calc
        _ ≤ ∑ _ : Fin m, (Be+1) := Finset.sum_le_sum (fun i _ => Nat.add_le_add_right
          (by simpa only [E,eagerFiniteVector_eq] using (hE i).2.2.2.2) 1)
        _ = _ := by simp
    let d := 1+m*38
    let f := 11+24*m
    let t := 5+4*m
    let u := d*stepBudget (d*(L p w+1))+f*stepBudget (f*(L p w+1))+2
    have hRow (q : Fin (referenceChainLength m)) : (∑ b : Fin 3, ((D q b).2+(F q b).2+2))≤3*u := by
      calc
        _ ≤ ∑ _ : Fin 3, u := Finset.sum_le_sum
          (fun b _ => Nat.add_le_add_right (Nat.add_le_add (hD q b).2.2.2 (hF' q b).2.2.2) 2)
        _ = _ := by simp
    have hAll : (∑ q, ∑ b, ((D q b).2+(F q b).2+2))≤referenceChainLength m*(3*u) := by
      calc
        _ ≤ ∑ _ : Fin (referenceChainLength m), 3*u := Finset.sum_le_sum (fun q _ => hRow q)
        _ = _ := by simp
    change W.2≤_ at hWC
    change G.2≤_ at hGC
    change T.2≤t*stepBudget (t*(L p w+1)) at hTC
    change W.2+G.2+(∑ i, ((S i).2+1))+(∑ e, ((E e).2+1))+(∑ q, ∑ b, ((D q b).2+(F q b).2+2))+T.2+1≤_
    calc
      _ ≤ binaryResponseCoreBasisBudget ba bb bc p+binaryResponseGramBudget responseInverseScale ga gb gc gd ge gf p+
          (m+1)*(Bs+1)+m*(Be+1)+(referenceChainLength m*(3*u)+t*stepBudget (t*(L p w+1))+1) := by
        simpa only [Nat.add_assoc] using Nat.add_le_add_right
          (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hWC hGC) hSC) hEC) hAll) hTC) 1
      _ = _ := rfl

end QMA1D
