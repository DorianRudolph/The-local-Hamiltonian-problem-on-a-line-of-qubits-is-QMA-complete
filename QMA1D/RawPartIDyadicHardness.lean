import QMA1D.RawPartIHardness

/-! Dyadic output thresholds for the Part I reduction. -/

namespace QMA1D

open Turing RationalTapeArithmetic

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private abbrev InputRoutine := RationalTapeArithmetic rawHNNHardnessTape
private abbrev inputBlank : Unit ⊕ (Unit ⊕ Option CircuitPairLetter) := .inl ()

private noncomputable def thresholdTolerance (params : PartIRationalParameters) : InputRoutine :=
  ((rawPartIThreshold params true).sub inputBlank (rawPartIThreshold params false)).div inputBlank (constant 4)

private noncomputable def thresholdBits (params : PartIRationalParameters) (p : RawHNNHardnessInput) : ℕ :=
  binarySufficientDyadicBits 0 ((thresholdTolerance params).value p)

private noncomputable def thresholdPower (params : PartIRationalParameters) : InputRoutine where
  value := fun p => binaryTwoPower (thresholdBits params p)
  canonical := fun _ => binaryTwoPower_canonical _
  machine := machineComposition_polytime (thresholdTolerance params).sufficientBits binaryTwoPower_polytime ()

/-- Round the accepting threshold up and the rejecting threshold down. -/
noncomputable def rawPartIDyadicThreshold (params : PartIRationalParameters) (upper : Bool) : InputRoutine :=
  if upper then roundWithPower inputBlank (thresholdPower params) (rawPartIThreshold params true)
  else (roundWithPower inputBlank (thresholdPower params) (rawPartIThreshold params false).neg).neg

private theorem rawPartIDyadicThreshold_value (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (upper : Bool) :
    ((rawPartIDyadicThreshold params upper).value p).value =
      if upper then roundDyadicRat (thresholdBits params p) ((rawPartIThreshold params true).value p).value
      else -roundDyadicRat (thresholdBits params p) (-((rawPartIThreshold params false).value p).value) := by
  have hp : ((thresholdPower params).value p).value = (2 : ℚ)^(thresholdBits params p) := binaryTwoPower_exact _
  cases upper <;> simp only [rawPartIDyadicThreshold,Bool.false_eq_true,ite_true,ite_false,
    neg_value,BinaryRational.negate_exact,roundWithPower_value _ _ _ _ _ hp]

private theorem roundDown_bounds (bits : ℕ) (x : ℚ) :
    x-1/(2 : ℚ)^bits ≤ roundDyadicRat bits x ∧ roundDyadicRat bits x ≤ x := by
  let d : ℚ := (2 : ℚ)^bits
  have hd : 0<d := by dsimp [d]; positivity
  change x-1/d ≤ (⌊d*x⌋ : ℚ)/d ∧ (⌊d*x⌋ : ℚ)/d ≤ x
  refine ⟨(le_div_iff₀ hd).mpr ?_, (div_le_iff₀ hd).mpr ?_⟩
  · rw [sub_mul,one_div,mul_comm x d,inv_mul_cancel₀ hd.ne']
    linarith [Int.lt_floor_add_one (d*x)]
  · simpa only [mul_comm] using Int.floor_le (d*x)

theorem rawPartIDyadicThreshold_bounds (params : PartIRationalParameters) (p : RawHNNHardnessInput)
    (a b : ℚ) (ha : ((rawPartIThreshold params false).value p).value = a)
    (hb : ((rawPartIThreshold params true).value p).value = b) (hab : a<b) :
    let A := ((rawPartIDyadicThreshold params false).value p).value
    let B := ((rawPartIDyadicThreshold params true).value p).value
    a≤A ∧ B≤b ∧ (b-a)/2≤B-A := by
  intro A B
  have htol : ((thresholdTolerance params).value p).value = (b-a)/4 := by
    simp only [thresholdTolerance,div_rat,sub_rat,constant_rat,ha,hb]
  have hbits : thresholdBits params p = sufficientDyadicBits 0 ((b-a)/4) := by
    unfold thresholdBits
    rw [binarySufficientDyadicBits_exact _ _ ((thresholdTolerance params).canonical p),htol]
  have hmesh : 1/(2 : ℚ)^(thresholdBits params p) ≤ (b-a)/4 :=
    hbits.symm ▸ sufficientDyadicBits_mesh 0 (div_pos (sub_pos.mpr hab) (by norm_num))
  have hA : A = -roundDyadicRat (thresholdBits params p) (-a) := by
    simpa only [Bool.false_eq_true,ite_false,ha] using rawPartIDyadicThreshold_value params p false
  have hB : B = roundDyadicRat (thresholdBits params p) b := by
    simpa only [ite_true,hb] using rawPartIDyadicThreshold_value params p true
  obtain ⟨hl,hu⟩ := roundDown_bounds (thresholdBits params p) (-a)
  obtain ⟨hl',hu'⟩ := roundDown_bounds (thresholdBits params p) b
  exact ⟨by linarith, by linarith, by linarith⟩

noncomputable def rawPartIDyadicXYZOutputRecords (params : PartIRationalParameters) :
    RawHNNHardnessInput → List BinaryRational :=
  rawPartIXYZRecordsWithThresholds params true (rawPartIDyadicThreshold params false) (rawPartIDyadicThreshold params true)

noncomputable def rawPartIDyadicXYZOutput_polytime (params : PartIRationalParameters) :
    TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows binaryRationalWord) (rawPartIDyadicXYZOutputRecords params) :=
  rawPartIXYZWithThresholds_polytime params true (rawPartIDyadicThreshold params false) (rawPartIDyadicThreshold params true)

private theorem roundedCoefficient_dyadic (x : ℚ) (p k : ℕ) :
    (1/(2 : ℚ)^k)*roundDyadicRat p x = (⌊(2 : ℚ)^p*x⌋ : ℚ)/2^(p+k) := by
  rw [roundDyadicRat,pow_add]
  simp only [div_eq_mul_inv,one_mul,mul_inv_rev,mul_comm,mul_assoc]

private theorem normalizedCoefficients_dyadic (params : PartIRationalParameters) (p : RawHNNHardnessInput) :
    ∀ q ∈ rationalPartIXYZRecords (rawPartIOutputXYZ params true p), ∃ (m : ℤ) (k : ℕ), q=(m : ℚ)/2^k := by
  obtain ⟨k,hk⟩ := partINormalizer_power params (rawHNNPartISetupInput p)
  change (rawPartISetup params p).normalizer.value = _ at hk
  let r := (rawPartISetup params p).outputPrecision
  let H := rawPartIUnroundedXYZ params p
  have h : rawPartIOutputXYZ params true p = partIRationalNormalize (H.roundDown r) ((2 : ℚ)^k) := by
    unfold rawPartIOutputXYZ
    simp only [ite_true]
    rw [rawPartIUnroundedXYZ_round]
    exact congrArg (partIRationalNormalize (rawPartIPhysicalAssembly params p).1) hk
  rw [h]
  apply rationalPartIXYZRecords_forall
  · exact ⟨0,0,by simp [partIRationalNormalize,RationalXYZChain.scale,RationalXYZChain.scalarless]⟩
  · intro i a
    exact ⟨_,r+k,roundedCoefficient_dyadic (H.exchange i a) r k⟩
  · intro i a
    exact ⟨_,r+k,roundedCoefficient_dyadic (H.field i a) r k⟩

private theorem roundedThreshold_dyadic (params : PartIRationalParameters) (p : RawHNNHardnessInput) (upper : Bool) :
    ∃ (m : ℤ) (k : ℕ), ((rawPartIDyadicThreshold params upper).value p).value = (m : ℚ)/2^k := by
  rw [rawPartIDyadicThreshold_value]
  cases upper <;> simp only [Bool.false_eq_true,ite_true,ite_false,roundDyadicRat]
  · exact ⟨-_,thresholdBits params p,by rw [Int.cast_neg,neg_div]⟩
  · exact ⟨_,thresholdBits params p,rfl⟩

/-- The circuit-to-XYZ Turing machine emits a wholly dyadic decision instance. -/
theorem rawPartIDyadicHardness :
    ∃ (params : PartIRationalParameters) (c : ℚ) (d : ℕ), 0<c ∧
      Nonempty (TM2ComputableInPolyTime rawHNNHardnessTape (encodedRows binaryRationalWord)
        (rawPartIDyadicXYZOutputRecords params)) ∧
      ∀ p : RawHNNHardnessInput,
        let H := rawPartIOutputXYZ params true p
        let a := ((rawPartIDyadicThreshold params false).value p).value
        let b := ((rawPartIDyadicThreshold params true).value p).value
        (rawPartIDyadicXYZOutputRecords params p).map BinaryRational.value =
          rationalPartIXYZRecords H ++ [a,b] ∧
        (∀ q ∈ (rawPartIDyadicXYZOutputRecords params p).map BinaryRational.value, ∃ (m : ℤ) (k : ℕ), q=(m : ℚ)/2^k) ∧
        H.scalar = 0 ∧
        (∀ e axis, |(H.exchange e axis : ℝ)|≤1) ∧
        (∀ i axis, |(H.field i axis : ℝ)|≤1) ∧
        (pairVerifierAccepts p.ancillas p.circuit.gates → Emin H.interpret.toMatrix≤(a : ℝ)) ∧
        (pairVerifierRejects p.ancillas p.circuit.gates → (b : ℝ)≤Emin H.interpret.toMatrix) ∧
        c/((rawHNNHardnessTape p).length : ℚ)^d ≤ b-a := by
  obtain ⟨params,c,d,hc,_,H⟩ := rawPartIHardness
  refine ⟨params,c/2,d,by positivity,⟨rawPartIDyadicXYZOutput_polytime params⟩,?_⟩
  intro p Q a b
  obtain ⟨_,hs,he,hf,hy,hn,hgap⟩ := H p
  let A := ((rawPartIThreshold params false).value p).value
  let B := ((rawPartIThreshold params true).value p).value
  have hp : 0<(rawHNNHardnessTape p).length := by
    have hl := rawPartIPhysicalLength_le_input p
    have hn' := (rawHNNPartISetupInput p).lengthValid
    change 2≤rawHNNPhysicalLength p at hn'
    by_contra! h
    simp only [Nat.le_zero.mp h,zero_pow (by decide : (3 : ℕ)≠0),mul_zero] at hl
    omega
  have hC : 0<c/((rawHNNHardnessTape p).length : ℚ)^d := div_pos hc (pow_pos (by exact_mod_cast hp) _)
  have hab : A<B := sub_pos.mp (hC.trans_le hgap)
  obtain ⟨ha,hb,hg⟩ := rawPartIDyadicThreshold_bounds params p A B rfl rfl hab
  have hrecords : (rawPartIDyadicXYZOutputRecords params p).map BinaryRational.value =
      rationalPartIXYZRecords Q ++ [a,b] := rawPartIXYZWithThresholds_exact params true _ _ p
  refine ⟨hrecords,?_,hs,he,hf,fun h => (hy h).trans (Rat.cast_le.mpr ha),
    fun h => (Rat.cast_le.mpr hb).trans (hn h),?_⟩
  · intro q hq
    rw [hrecords,List.mem_append] at hq
    rcases hq with hq | hq
    · exact normalizedCoefficients_dyadic params p q hq
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl
      · exact roundedThreshold_dyadic params p false
      · exact roundedThreshold_dyadic params p true
  · calc
      _ = (c/((rawHNNHardnessTape p).length : ℚ)^d)/2 := by rw [div_div,div_div,mul_comm 2]
      _ ≤ (B-A)/2 := by exact div_le_div_of_nonneg_right hgap (by norm_num)
      _ ≤ b-a := hg

end QMA1D
