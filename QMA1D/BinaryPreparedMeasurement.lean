import QMA1D.BinarySamplerCoefficients
import QMA1D.XYZMeasuredVerifier

/-! Run the term selector on the stored binary weights, without rebuilding the weights per trial. -/

namespace QMA1D

set_option maxHeartbeats 1500000

private theorem binaryValueLE_pos_iff_any (x : List Bool) :
    0<binaryValueLE x ↔ x.any id=true := by
  induction x with
  | nil => simp [binaryValueLE]
  | cons b x ih =>
    cases b
    · simpa only [binaryValueLE,Bool.toNat_false,zero_add,List.any_cons,id_eq,Bool.false_or,Nat.mul_pos_iff_of_pos_left (by decide : 0<2)] using ih
    · simp [binaryValueLE,List.any_cons]

def binaryCoefficientNegative (x : BinaryInteger) : Bool := x.negative && x.magnitude.any id

theorem binaryCoefficientNegative_exact (x : BinaryInteger) : binaryCoefficientNegative x=decide (x.value<0) := by
  apply Bool.eq_iff_iff.mpr
  obtain ⟨neg,magnitude⟩ := x
  cases neg <;> simp [binaryCoefficientNegative,BinaryInteger.value] <;> norm_cast
  simpa using (binaryValueLE_pos_iff_any magnitude).symm

theorem BinaryInteger.magnitude_value (x : BinaryInteger) : binaryValueLE x.magnitude=x.value.natAbs := by
  unfold BinaryInteger.value
  cases h : x.negative <;> simp [h]

def binaryPreparedMeasurement {n : ℕ} (zs : List BinaryInteger) (x : List Bool) : XYZMeasurementCommand n × ℕ :=
  let R := binarySampleWeights (zs.map BinaryInteger.magnitude) x
  match R.1 with
  | none => (.fairBit,R.2+1)
  | some i =>
    let z := zs[i]?.getD ⟨false,[]⟩
    let c := if h : i<xyzPauliTermCount n then .measure ((xyzPauliTermIndex n).symm ⟨i,h⟩) (binaryCoefficientNegative z)
      else .fairBit
    (c,R.2+zs.length+z.magnitude.length+3)

theorem binaryPreparedMeasurement_exact {n : ℕ} (H : DyadicXYZChain n) (zs : List BinaryInteger)
    (hz : zs.map BinaryInteger.value=H.coefficientList)
    (x : Fin (2^dyadicVerifierSamplingBits H.coefficientList)) (w : ℕ) (hw : ∀ z∈zs, z.magnitude.length≤w) :
    let k := dyadicVerifierSamplingBits H.coefficientList
    let R := binaryPreparedMeasurement (n := n) zs (binaryWordLE k x.val)
    R.1=H.measurementCommand x ∧ R.2≤1+xyzPauliTermCount n*(8*max w k+9)+w+3 := by
  intro k Out
  let coins := binaryWordLE k x.val
  let R := binarySampleWeights (zs.map BinaryInteger.magnitude) coins
  have hL : zs.length=xyzPauliTermCount n := by
    have h := congrArg List.length hz
    simpa only [List.length_map,DyadicXYZChain.coefficientList,List.length_ofFn] using h
  have hW : (zs.map BinaryInteger.magnitude).map binaryValueLE=H.coefficientList.map Int.natAbs := by
    rw [← hz,List.map_map,List.map_map]
    exact List.map_congr_left (fun z hz => z.magnitude_value)
  have hR : R.1=sampleIntegerWeights (H.coefficientList.map Int.natAbs) x.val := by
    rw [show R.1=_ from binarySampleWeights_exact _ _,hW,show binaryValueLE coins=x.val from binaryWordLE_value x.isLt]
  have hC : R.2≤1+xyzPauliTermCount n*(8*max w k+8) := by
    have h := binarySampleWeights_cost (zs.map BinaryInteger.magnitude) coins (max w k)
      (by rw [show coins.length=k from binaryWordLE_length ..]; exact le_max_right ..)
      (fun z hz => by obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz; exact (hw y hy).trans (le_max_left ..))
    simpa only [R,List.length_map,hL] using h
  have hSign (i : ℕ) : binaryCoefficientNegative (zs[i]?.getD ⟨false,[]⟩)=decide (H.coefficientList[i]?.getD 0<0) := by
    have h := congrArg (fun (l : List ℤ) => l[i]?) hz
    rw [List.getElem?_map] at h
    rw [binaryCoefficientNegative_exact,← h]
    cases zs[i]? <;> rfl
  have hLen (i : ℕ) : (zs[i]?.getD ⟨false,[]⟩).magnitude.length≤w := by
    cases h : zs[i]? with
    | none => simp [h]
    | some z => exact hw z (List.mem_of_getElem? h)
  constructor
  · simp only [Out,binaryPreparedMeasurement,DyadicXYZChain.measurementCommand,DyadicXYZChain.selectedTerm,
      dyadicVerifierSelect,show binaryWordLE k x.val=coins from rfl,show binarySampleWeights _ coins=R from rfl,← hR]
    cases h : R.1 with
    | none => rfl
    | some i => by_cases hi : i<xyzPauliTermCount n <;> simp [hi,hSign]
  · simp only [Out,binaryPreparedMeasurement,show binarySampleWeights _ (binaryWordLE k x.val)=R from rfl]
    cases h : R.1 with
    | none =>
      have h := Nat.mul_le_mul_left (xyzPauliTermCount n) (show 8*max w k+8≤8*max w k+9 by omega)
      change R.2+1≤_
      omega
    | some i =>
      have h := hLen i
      rw [show 8*max w k+9=(8*max w k+8)+1 by omega,Nat.mul_add,mul_one]
      change R.2+zs.length+(zs[i]?.getD ⟨false,[]⟩).magnitude.length+3≤_
      omega

end QMA1D
