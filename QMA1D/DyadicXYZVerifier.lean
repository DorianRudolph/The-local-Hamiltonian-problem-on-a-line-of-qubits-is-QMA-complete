import QMA1D.DyadicVerifierProgram
import QMA1D.XYZCoefficientNorm
import QMA1D.FintypeSiteEnergy

/-! A dyadic XYZ chain can be used directly as input to the local Pauli sampler. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

structure DyadicXYZChain (n : ℕ) where
  exponent : ℕ
  scalar : ℤ
  exchange : Fin (n-1) → PauliAxis → ℤ
  field : Fin n → PauliAxis → ℤ

private def xyzAxisIndex : PauliAxis ≃ Fin 3 where
  toFun := fun a => match a with | .X => 0 | .Y => 1 | .Z => 2
  invFun := fun i => ![PauliAxis.X,.Y,.Z] i
  left_inv := by intro a; cases a <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def xyzPauliTermCount (n : ℕ) : ℕ := 1+((n-1)*3+n*3)

/-- The order used by the integer coefficient list and the term selector. -/
def xyzPauliTermIndex (n : ℕ) : XYZPauliTerm n ≃ Fin (xyzPauliTermCount n) :=
  (Equiv.sumCongr
    { toFun := fun _ => (0 : Fin 1)
      invFun := fun _ => ()
      left_inv := by intro x; rfl
      right_inv := by intro i; exact Subsingleton.elim _ _ }
    ((Equiv.sumCongr
      ((Equiv.prodCongr (Equiv.refl _) xyzAxisIndex).trans finProdFinEquiv)
      ((Equiv.prodCongr (Equiv.refl _) xyzAxisIndex).trans finProdFinEquiv)).trans
      finSumFinEquiv)).trans finSumFinEquiv

def DyadicXYZChain.coefficient {n : ℕ} (H : DyadicXYZChain n) : XYZPauliTerm n → ℤ
  | .inl _ => H.scalar
  | .inr (.inl (e,a)) => H.exchange e a
  | .inr (.inr (q,a)) => H.field q a

def DyadicXYZChain.coefficientList {n : ℕ} (H : DyadicXYZChain n) : List ℤ :=
  List.ofFn fun i => H.coefficient ((xyzPauliTermIndex n).symm i)

def DyadicXYZChain.selectedTerm {n : ℕ} (H : DyadicXYZChain n)
    (i : Fin (2^dyadicVerifierSamplingBits H.coefficientList)) :
    Option (XYZPauliTerm n × Bool) :=
  (dyadicVerifierSelect H.coefficientList i).bind fun (j,negative) =>
    if h : j<xyzPauliTermCount n then some ((xyzPauliTermIndex n).symm ⟨j,h⟩,negative) else none

noncomputable section

def DyadicXYZChain.toXYZ {n : ℕ} (H : DyadicXYZChain n) : XYZChain n where
  scalar := (H.scalar : ℝ)/2^H.exponent
  exchange e a := (H.exchange e a : ℝ)/2^H.exponent
  field q a := (H.field q a : ℝ)/2^H.exponent

/-- Choosing dyadic numerators recovers the original XYZ Hamiltonian exactly. -/
theorem dyadicXYZChain_exists_of_mesh {n : ℕ} (H : XYZChain n) (p : ℕ)
    (h : ∀ t, ∃ z : ℤ, xyzTermCoefficient H t=(z : ℝ)/2^p) :
    ∃ B : DyadicXYZChain n, B.exponent=p ∧ B.toXYZ=H := by
  choose z hz using h
  refine ⟨⟨p,z (.inl ()),fun e a => z (.inr (.inl (e,a))),fun i a => z (.inr (.inr (i,a)))⟩,rfl,?_⟩
  unfold DyadicXYZChain.toXYZ
  dsimp only
  cases H
  congr 1
  · exact (hz (.inl ())).symm
  · exact funext fun e => funext fun a => (hz (.inr (.inl (e,a)))).symm
  · exact funext fun i => funext fun a => (hz (.inr (.inr (i,a)))).symm

private theorem DyadicXYZChain.length_eq {n : ℕ} (H : DyadicXYZChain n) :
    H.coefficientList.length=xyzPauliTermCount n := List.length_ofFn

def DyadicXYZChain.measurementTerm {n : ℕ} (H : DyadicXYZChain n) (i : Fin H.coefficientList.length) :
    Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ :=
  pauliWord (xyzTermWord ((xyzPauliTermIndex n).symm (Fin.cast H.length_eq i)))

theorem DyadicXYZChain.sampledHamiltonian {n : ℕ} (H : DyadicXYZChain n) :
    (∑ i : Fin H.coefficientList.length,
      (((H.coefficientList[i.val] : ℝ)/2^H.exponent : ℝ) : ℂ) • H.measurementTerm i) =
      Matrix.reindex (spinBasis 2 n).symm (spinBasis 2 n).symm H.toXYZ.toMatrix := by
  rw [← xyzTermWord_expansion]
  refine Fintype.sum_equiv ((finCongr H.length_eq).trans (xyzPauliTermIndex n).symm) _ _ fun i => ?_
  have hCoeff : ∀ t, xyzTermCoefficient H.toXYZ t=(H.coefficient t : ℝ)/2^H.exponent := by
    rintro (_|(_|_)) <;> rfl
  simp only [DyadicXYZChain.coefficientList,List.getElem_ofFn,DyadicXYZChain.measurementTerm,
    Equiv.trans_apply,hCoeff,finCongr_apply]
  rfl

/-- The physical XYZ decision promises imply the amplified sampler guarantees, including
soundness against a joint witness on all repetitions. -/
theorem DyadicXYZChain.verifier_promises {n : ℕ} (H : DyadicXYZChain n) {a b : ℚ} (hab : a<b) :
    let z := H.coefficientList
    let bits := dyadicVerifierSamplingBits z
    let L : ℚ := (2 : ℚ)^bits/(2 : ℚ)^H.exponent
    let m := dyadicVerifierRounds L a b
    let T := dyadicVerifierThreshold m L a b
    let e : Fin (z.map Int.natAbs).length ≃ Fin z.length := finCongr (List.length_map Int.natAbs)
    let E := sampledLocalEffect (z.map Int.natAbs) (2^bits)
      (fun i => signedPauliTest (if z[(e i).val]<0 then -1 else 1) (H.measurementTerm (e i))) (((1/2 : ℝ) : ℂ) • 1)
    let A := repeatedTestAcceptance E m T
    (m : ℝ)≤3/(((b : ℝ)-a)/(2*(L : ℝ)))^2+2 ∧
    (Emin H.toXYZ.toMatrix≤(a : ℝ) →
      ∃ v : (Fin m → SpinConfig 2 n) → ℂ, vecNormSq v=1 ∧ (2/3 : ℝ)≤rayleigh A v) ∧
    ((b : ℝ)≤Emin H.toXYZ.toMatrix →
      ∀ v : (Fin m → SpinConfig 2 n) → ℂ, vecNormSq v=1 → rayleigh A v≤1/3) := by
  have hTerm (i : Fin H.coefficientList.length) :
      (H.measurementTerm i).IsHermitian ∧ opNorm (H.measurementTerm i)≤1 :=
    ⟨pauliWord_isHermitian _,operatorNorm_isometry_le_one _ (pauliWord_isometry _)⟩
  have h := dyadicVerifierProgram_promises H.coefficientList H.exponent H.measurementTerm hab hTerm
  dsimp only at h
  rw [H.sampledHamiltonian,emin_reindex] at h
  exact h

end
end QMA1D
