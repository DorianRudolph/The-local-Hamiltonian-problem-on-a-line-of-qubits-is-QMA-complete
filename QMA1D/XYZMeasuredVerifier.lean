import QMA1D.XYZMeasurementProgram

/-! The finite measured-gate verifier has the same promise guarantees as the amplified energy test. -/

namespace QMA1D

open Matrix

noncomputable section

def XYZMeasurementCommand.effect {n : ℕ} : XYZMeasurementCommand n → Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ
  | .fairBit => (((1/2 : ℝ) : ℂ) • 1)
  | .measure term negative =>
    let a := xyzTermWord term
    pauliWordReadoutBasis a*Matrix.diagonal (fun x => if xor negative (xyzTermReadoutParity term x) then 1 else 0)*
      (pauliWordReadoutBasis a)ᴴ

theorem XYZMeasurementCommand.effect_measure {n : ℕ} (t : XYZPauliTerm n) (negative : Bool) :
    (XYZMeasurementCommand.measure t negative).effect=
      signedPauliTest (if negative then -1 else 1) (pauliWord (xyzTermWord t)) := by
  simp only [XYZMeasurementCommand.effect,xyzTermReadoutAccepts_exact]
  exact pauliWordReadout_exact (xyzTermWord t) negative

def DyadicXYZChain.measurementEffect {n : ℕ} (H : DyadicXYZChain n) : Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ :=
  let b := dyadicVerifierSamplingBits H.coefficientList
  ((2^b : ℕ) : ℂ)⁻¹ • ∑ x, (H.measurementCommand x).effect

theorem DyadicXYZChain.measurementEffect_exact {n : ℕ} (H : DyadicXYZChain n) :
    let z := H.coefficientList
    let k := dyadicVerifierSamplingBits z
    let e : Fin (z.map Int.natAbs).length ≃ Fin z.length := finCongr (List.length_map Int.natAbs)
    H.measurementEffect=sampledLocalEffect (z.map Int.natAbs) (2^k)
      (fun i => signedPauliTest (if z[(e i).val]<0 then -1 else 1) (H.measurementTerm (e i))) (((1/2 : ℝ) : ℂ) • 1) := by
  intro z k e
  unfold DyadicXYZChain.measurementEffect sampledLocalEffect
  change (((2^k : ℕ) : ℂ)⁻¹ • ∑ x, (H.measurementCommand x).effect)=_
  apply congrArg (fun M => ((2^k : ℕ) : ℂ)⁻¹ • M)
  apply Finset.sum_congr rfl
  intro x _
  have hl : z.length=xyzPauliTermCount n := List.length_ofFn
  simp only [DyadicXYZChain.measurementCommand,DyadicXYZChain.selectedTerm,dyadicVerifierSelect]
  change (match ((sampleIntegerWeights (z.map Int.natAbs) x.val).map (fun i => (i,decide (z[i]?.getD 0<0)))).bind
    (fun (j,b) => if h : j<xyzPauliTermCount n then some ((xyzPauliTermIndex n).symm ⟨j,h⟩,b) else none) with
      | none => XYZMeasurementCommand.fairBit
      | some (t,b) => XYZMeasurementCommand.measure t b).effect=_
  cases h : sampleIntegerWeights (z.map Int.natAbs) x.val with
  | none => rfl
  | some i =>
    by_cases hi : i<z.length
    · have hJ : i<xyzPauliTermCount n := hl ▸ hi
      have hI : i<(z.map Int.natAbs).length := by simpa only [List.length_map] using hi
      simp only [Option.map_some,Option.bind_some,dif_pos hJ,dif_pos hI,XYZMeasurementCommand.effect_measure,
        List.getElem?_eq_getElem hi,Option.getD_some]
      have hN : (e ⟨i,hI⟩).val=i := rfl
      have hP : H.measurementTerm (e ⟨i,hI⟩)=pauliWord (xyzTermWord ((xyzPauliTermIndex n).symm ⟨i,hJ⟩)) := rfl
      simp only [hN,hP,decide_eq_true_eq]
    · have hJ : ¬i<xyzPauliTermCount n := hl ▸ hi
      have hI : ¬i<(z.map Int.natAbs).length := by simpa only [List.length_map] using hi
      simp only [Option.map_some,Option.bind_some,dif_neg hJ,dif_neg hI,XYZMeasurementCommand.effect]

theorem DyadicXYZChain.measuredVerifier_promises {n : ℕ} (H : DyadicXYZChain n) {a b : ℚ} (hab : a<b) :
    let L : ℚ := (2 : ℚ)^dyadicVerifierSamplingBits H.coefficientList/(2 : ℚ)^H.exponent
    let m := dyadicVerifierRounds L a b
    let A := repeatedTestAcceptance H.measurementEffect m (dyadicVerifierThreshold m L a b)
    (Emin H.toXYZ.toMatrix≤(a : ℝ) → ∃ v : (Fin m → SpinConfig 2 n) → ℂ, vecNormSq v=1 ∧ (2/3 : ℝ)≤rayleigh A v) ∧
    ((b : ℝ)≤Emin H.toXYZ.toMatrix → ∀ v : (Fin m → SpinConfig 2 n) → ℂ, vecNormSq v=1 → rayleigh A v≤1/3) := by
  intro L m A
  unfold A
  rw [H.measurementEffect_exact]
  exact (H.verifier_promises hab).2

end

def binaryXYZMeasurementCommand {n : ℕ} (H : DyadicXYZChain n) (x : List Bool) : XYZMeasurementCommand n × ℕ :=
  let r := dyadicVerifierSelectBinary H.coefficientList x
  let c := match r.1 with
    | none => .fairBit
    | some (i,b) => if h : i<xyzPauliTermCount n then .measure ((xyzPauliTermIndex n).symm ⟨i,h⟩) b else .fairBit
  (c,r.2+2)

theorem binaryXYZMeasurementCommand_exact {n : ℕ} (H : DyadicXYZChain n)
    (x : Fin (2^dyadicVerifierSamplingBits H.coefficientList)) :
    let k := dyadicVerifierSamplingBits H.coefficientList
    let R := binaryXYZMeasurementCommand H (binaryWordLE k x.val)
    R.1=H.measurementCommand x ∧ R.2≤3+xyzPauliTermCount n*(8*(k+1)+8) := by
  intro k R
  obtain ⟨hE,hC⟩ := dyadicVerifierSelectBinary_exact H.coefficientList x
  have hL : H.coefficientList.length=xyzPauliTermCount n := List.length_ofFn
  change (dyadicVerifierSelectBinary H.coefficientList (binaryWordLE k x.val)).1=dyadicVerifierSelect H.coefficientList x at hE
  change (dyadicVerifierSelectBinary H.coefficientList (binaryWordLE k x.val)).2≤1+H.coefficientList.length*(8*(k+1)+8) at hC
  refine ⟨?_,?_⟩
  · simp only [R,binaryXYZMeasurementCommand,DyadicXYZChain.measurementCommand,DyadicXYZChain.selectedTerm,hE]
    cases h : dyadicVerifierSelect H.coefficientList x with
    | none => rfl
    | some z =>
      obtain ⟨i,b⟩ := z
      by_cases hI : i<xyzPauliTermCount n <;> simp [hI]
  · change (dyadicVerifierSelectBinary H.coefficientList (binaryWordLE k x.val)).2+2≤_
    rw [hL] at hC
    exact (Nat.add_le_add_right hC 2).trans (by omega)

end QMA1D
