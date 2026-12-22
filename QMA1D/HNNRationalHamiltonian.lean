import QMA1D.HNNCompilerParameters
import QMA1D.GaussianRational

/-! The compiler's local matrices can be generated with Gaussian rational arithmetic. -/

namespace QMA1D

open Matrix
open scoped Kronecker

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def hnnRationalProjector {ι : Type*} [DecidableEq ι] (test : ι → Bool) : Matrix ι ι GaussianRat :=
  Matrix.diagonal fun x => if test x then 1 else 0

def hnnRationalTransition (r : HNNRule) (G : Matrix (Fin 4) (Fin 4) GaussianRat) :
    Matrix HNNPairBasis HNNPairBasis GaussianRat :=
  Matrix.of fun y x =>
    if hnnPairLabel x = r.rewrite.fromPair ∧ hnnPairLabel y = r.rewrite.toPair then
      if r = .gate then G (hnnPairGateIndex y) (hnnPairGateIndex x)
      else if hnnPairContent y = hnnPairContent x then 1 else 0
    else 0

def hnnRationalPropagation (width i : ℕ) (G : Matrix (Fin 4) (Fin 4) GaussianRat) :
    Matrix HNNPairBasis HNNPairBasis GaussianRat :=
  let pos := hnnBondPosition width i
  hnnRationalProjector (fun x => hnnForwardDiagonalAt pos (hnnPairLabel x)) +
    hnnRationalProjector (fun x => hnnBackwardDiagonalAt pos (hnnPairLabel x)) +
    ∑ r : HNNRule, if r.atBond width i then -(hnnRationalTransition r G+(hnnRationalTransition r G)ᴴ) else 0

def hnnRationalPhysicalBond (width i : ℕ) (D J : ℚ) (G : Matrix (Fin 4) (Fin 4) GaussianRat) :
    Matrix HNNPairBasis HNNPairBasis GaussianRat :=
  gaussianRatScale D 1 • hnnRationalProjector
    (fun x => !hnnAllowedPair (hnnBondPosition width i) (hnnPairLabel x)) +
    gaussianRatScale J 1 • hnnRationalPropagation width i G

def hnnRationalPhysicalSite (length ancillas i : ℕ) (D J : ℚ) : Matrix HNNBasis HNNBasis GaussianRat :=
  let left := if i=0 then gaussianRatScale D 1 • hnnRationalProjector (fun x : HNNBasis => !hnnLeftAllowed x.label) else 0
  let right := if i+1=length then
    gaussianRatScale D 1 • hnnRationalProjector (fun x : HNNBasis => !hnnRightAllowed x.label) +
      hnnRationalProjector (fun x => x == .active false)
    else 0
  let init := if i%2=0 ∧ i/2<ancillas then gaussianRatScale J 1 • hnnRationalProjector
    (fun x => x == (if i==0 then .active true else .data true)) else 0
  left+right+init

def hnnRationalGroupedBond (width ancillas n : ℕ) (D J : ℚ)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) GaussianRat) (e : Fin (n+1)) :
    Matrix (Fin 64) (Fin 64) GaussianRat :=
  let p := hnnBasisIndexEquiv.symm.prodCongr hnnBasisIndexEquiv.symm
  let edge := (hnnRationalPhysicalBond width e.val D J (gate e)).submatrix p p
  let site (i : ℕ) := (hnnRationalPhysicalSite (n+2) ancillas i D J).submatrix hnnBasisOfIndex hnnBasisOfIndex
  let block := edge + (site e.val ⊗ₖ 1) + if e=Fin.last n then 1 ⊗ₖ site (n+1) else 0
  block.submatrix (finProdFinEquiv (m := 8) (n := 8)).symm (finProdFinEquiv (m := 8) (n := 8)).symm

noncomputable section

private theorem hnnRationalProjector_exact {ι : Type*} [DecidableEq ι] (p : ι → Bool) :
    (hnnRationalProjector p).map gaussianRatComplex=hnnLocalProjector p := by
  ext i j : 1
  by_cases h : i=j
  · subst j
    cases hp : p i <;> simp [hnnRationalProjector,hnnLocalProjector,hp]
  · simp [hnnRationalProjector,hnnLocalProjector,Matrix.diagonal_apply_ne _ h]

private theorem hnnRationalTransition_exact (r : HNNRule) (G : Matrix (Fin 4) (Fin 4) GaussianRat) :
    (hnnRationalTransition r G).map gaussianRatComplex=hnnRuleTransition r (G.map gaussianRatComplex) := by
  ext i j : 1
  simp only [hnnRationalTransition,hnnRuleTransition,Matrix.map_apply,Matrix.of_apply]
  split_ifs <;> simp

private theorem hnnRationalPropagation_exact (width i : ℕ) (G : Matrix (Fin 4) (Fin 4) GaussianRat) :
    (hnnRationalPropagation width i G).map gaussianRatComplex=hnnPropagationBondBlock width i (G.map gaussianRatComplex) := by
  simp only [hnnRationalPropagation,hnnPropagationBondBlock,hnnPropagationDiagonalBlock,
    Matrix.map_add _ (map_add _),hnnRationalProjector_exact]
  have hSum (A : HNNRule → Matrix HNNPairBasis HNNPairBasis GaussianRat) :
      (∑ r, A r).map gaussianRatComplex=∑ r, (A r).map gaussianRatComplex := by
    ext x y : 1
    simp [Matrix.sum_apply]
  rw [hSum]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  cases h : r.atBond width i
  · simp only [Bool.false_eq_true,ite_false,Matrix.map_zero gaussianRatComplex (map_zero gaussianRatComplex)]
  · simp only [ite_true,hnnPropagationHop]
    rw [Matrix.map_neg gaussianRatComplex (map_neg gaussianRatComplex),
      Matrix.map_add gaussianRatComplex (map_add gaussianRatComplex),
      Matrix.conjTranspose_map _ gaussianRatComplex_star,hnnRationalTransition_exact]

private theorem hnnRationalPhysicalBond_exact (width i : ℕ) (D J : ℚ) (G : Matrix (Fin 4) (Fin 4) GaussianRat) :
    (hnnRationalPhysicalBond width i D J G).map gaussianRatComplex=
      hnnPhysicalBondBlock width i D J (G.map gaussianRatComplex) := by
  simp [hnnRationalPhysicalBond,hnnPhysicalBondBlock,hnnForbiddenPairProjector,
    Matrix.map_add _ (map_add _),Matrix.map_smul' _ _ _ (map_mul _),gaussianRatComplex_scale,
    hnnRationalProjector_exact,hnnRationalPropagation_exact,Complex.ofReal_ratCast]

private theorem hnnRationalPhysicalSite_exact (length ancillas i : ℕ) (D J : ℚ) :
    (hnnRationalPhysicalSite length ancillas i D J).map gaussianRatComplex=
      hnnPhysicalSiteBlock length ancillas i D J := by
  simp only [hnnRationalPhysicalSite,hnnPhysicalSiteBlock,Matrix.map_add _ (map_add _)]
  have h (r : ℚ) (p : HNNBasis → Bool) :
      (gaussianRatScale r 1 • hnnRationalProjector p).map gaussianRatComplex=(r : ℂ) • hnnLocalProjector p := by
    rw [Matrix.map_smul' _ _ _ (map_mul _),gaussianRatComplex_scale,map_one,mul_one,hnnRationalProjector_exact]
  split_ifs <;> simp_all [h,beq_iff_eq,Matrix.map_zero _ (map_zero _),Matrix.map_add _ (map_add _),
    hnnRationalProjector_exact,hnnLeftPenaltyProjector,hnnRightPenaltyProjector,hnnRejectProjector,
    hnnAncillaProjector,Complex.ofReal_ratCast]

private theorem hnnRationalMap_submatrix {ι κ : Type*} (A : Matrix ι ι GaussianRat) (f : κ → ι) :
    (A.submatrix f f).map gaussianRatComplex=(A.map gaussianRatComplex).submatrix f f := rfl

theorem hnnRationalGroupedBond_exact (width ancillas n : ℕ) (D J : ℚ)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) GaussianRat) (e : Fin (n+1)) :
    (hnnRationalGroupedBond width ancillas n D J gate e).map gaussianRatComplex=
      hnnGroupedHamiltonianBlock width ancillas n D J J (fun j => (gate j).map gaussianRatComplex) e := by
  let e₀ := (finProdFinEquiv (m := 8) (n := 8)).symm
  let p := hnnBasisIndexEquiv.symm.prodCongr hnnBasisIndexEquiv.symm
  have hIdx : hnnBasisIndexEquiv.symm=hnnBasisOfIndex := rfl
  have hK (A B : Matrix (Fin 8) (Fin 8) GaussianRat) :
      (A ⊗ₖ B).map gaussianRatComplex=(A.map gaussianRatComplex) ⊗ₖ (B.map gaussianRatComplex) := by
    ext x y : 1
    simp [Matrix.kronecker_apply]
  rw [hnnRationalGroupedBond,hnnGroupedHamiltonianBlock,hnnGroupSiteTerms]
  simp only [hnnRationalMap_submatrix,Matrix.map_add _ (map_add _),hK,Matrix.map_one _ (map_zero _) (map_one _),
    hnnRationalPhysicalBond_exact,hnnRationalPhysicalSite_exact,hnnHamiltonianBondBlock,hnnHamiltonianSiteBlock,hIdx]
  split_ifs <;> simp [hK,Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.map_zero _ (map_zero _),hnnRationalMap_submatrix,hnnRationalPhysicalSite_exact,hIdx]

end
end QMA1D
