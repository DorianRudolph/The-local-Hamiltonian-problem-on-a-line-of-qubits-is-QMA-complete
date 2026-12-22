import QMA1D.XYZPromiseStatement
import QMA1D.CoherentXYZVerifier

/-! General normalized XYZ inputs admit coherent Pauli-sampling verifiers.
Their mesh, witness width, and gate count are bounded by the input tape length. -/

namespace QMA1D.PromiseStatement

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem recordWidth_le (rs : List BinaryRational) (r : BinaryRational) (hr : r∈rs) :
    r.denominator.length ≤ (encodedRows binaryRationalWord rs).length := by
  induction rs with
  | nil => simp at hr
  | cons a rs ih =>
    simp only [encodedRows,List.flatMap_cons,List.length_append,List.length_map,List.length_singleton]
    rcases List.mem_cons.mp hr with rfl | hr
    · (simp [binaryRationalWord]; omega)
    · have h := ih hr
      unfold encodedRows at h
      omega

private theorem record_onMesh (r : BinaryRational) (t : ℕ) (hw : r.denominator.length ≤ t)
    (h : ∃ (m : ℤ) (p : ℕ), r.value = (m : ℚ)/2^p) :
    ∃ z : ℤ, (r.value : ℝ) = (z : ℝ)/2^t := by
  let d := binaryValueLE r.denominator
  by_cases hd : d=0
  · have hz : r.value=0 := by
      change (r.numerator.value : ℚ)/(d : ℚ)=0
      simp [hd]
    exact ⟨0,by simp [hz]⟩
  obtain ⟨m,p,hp⟩ := h
  have hD (u : ℤ) (v : ℕ) : ((u : ℚ)/(v : ℚ)).den ∣ v := by
    have H := Rat.den_dvd u (v : ℤ)
    rw [Rat.divInt_eq_div,Int.cast_natCast,Int.natCast_dvd_natCast] at H
    exact H
  have hdvd : r.value.den ∣ d := hD r.numerator.value d
  have hpow : r.value.den ∣ (2 : ℕ)^p := by
    rw [hp]
    exact_mod_cast hD m ((2 : ℕ)^p)
  obtain ⟨j,_,hj⟩ := Nat.dvd_prime_pow Nat.prime_two |>.mp hpow
  have hlt : (2 : ℕ)^j < (2 : ℕ)^t := by
    rw [← hj]
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdvd).trans_lt
      ((binaryValueLE_lt_radix r.denominator).trans_le (Nat.pow_le_pow_right (by decide) hw))
  have hjt : j ≤ t := ((Nat.pow_lt_pow_iff_right (by decide : 1<(2 : ℕ))).mp hlt).le
  refine ⟨r.value.num*(2 : ℤ)^(t-j),?_⟩
  have he : (r.value : ℝ) = (r.value.num : ℝ)/(r.value.den : ℝ) := by
    exact_mod_cast (Rat.num_div_den r.value).symm
  rw [he,hj]
  push_cast
  rw [show t=j+(t-j) by omega,pow_add]
  field_simp
  rw [Nat.add_sub_cancel_left]

theorem OpenXYZValid.onMesh_of_tape_le {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) {p : ℕ} (ht : (encOpenXYZ x).length≤p) :
    (H.onMesh p).toXYZ = H.interpret := by
  obtain ⟨_,hr,hd,_,_,_,_,_⟩ := h
  have mesh (q : ℚ) (hq : q ∈ xyzValues H a b) :
      ∃ z : ℤ, (q : ℝ) = (z : ℝ)/2^p := by
    have hm := hq
    rw [← hr] at hm
    obtain ⟨r,hrm,rfl⟩ := List.mem_map.mp hm
    have hlen : (encodedRows binaryRationalWord x.1).length ≤ (encOpenXYZ x).length := by simp [encOpenXYZ]
    exact record_onMesh r _ ((recordWidth_le x.1 r hrm).trans (hlen.trans ht)) (hd _ hq)
  obtain ⟨hs,he,hf⟩ := xyzValues_coefficients H a b
  exact H.onMesh_exact _ (mesh _ hs) (fun i j => mesh _ (he i j)) (fun i j => mesh _ (hf i j))

theorem OpenXYZValid.onMesh {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) :
    (H.onMesh (encOpenXYZ x).length).toXYZ = H.interpret :=
  h.onMesh_of_tape_le le_rfl

private theorem records_le_encodedRows {X A : Type} (word : X → List A) (rs : List X) :
    rs.length ≤ (encodedRows word rs).length := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [encodedRows,List.flatMap_cons,List.length_append,List.length_map,List.length_cons] at *
    omega

private theorem sites_le_tape {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) : n≤(encOpenXYZ x).length := by
  have hr := congrArg List.length h.2.1
  simp only [List.length_map,xyzValues_length H h.1] at hr
  have ht := records_le_encodedRows binaryRationalWord x.1
  have he : (encodedRows binaryRationalWord x.1).length ≤ (encOpenXYZ x).length := by
    simp [encOpenXYZ]
  omega

private theorem normalizedCoefficients {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) (u : XYZPauliTerm n) :
    |xyzTermCoefficient (H.onMesh (encOpenXYZ x).length).toXYZ u|≤2 := by
  rw [h.onMesh]
  obtain ⟨_,_,_,hs,he,hf,_,_⟩ := h
  rcases u with _|⟨e,j⟩|⟨i,j⟩
  · simp [xyzTermCoefficient,RationalXYZChain.interpret,hs]
  · exact (he e j).trans (by norm_num)
  · exact (hf i j).trans (by norm_num)

private theorem normalizedRoundBound {n : ℕ} (H : DyadicXYZChain n)
    (hb : ∀ t, |xyzTermCoefficient H.toXYZ t|≤2)
    {a b : ℚ} (hab : a<b) {D : ℝ} (hD : 0<D) (hGap : 1/D≤(b : ℝ)-(a : ℝ)) :
    let L : ℚ := (2 : ℚ)^dyadicVerifierSamplingBits H.coefficientList/(2 : ℚ)^H.exponent
    let m := dyadicVerifierRounds L a b
    (m : ℝ)≤12*((24 : ℝ)*n+5)^2*D^2+2 := by
  intro L m
  have hL : 0<(L : ℝ) := by dsimp only [L]; positivity
  have hB := H.verifierNormalization_linear hb
  have hδ : 0<(b : ℝ)-(a : ℝ) := sub_pos.mpr (Rat.cast_lt.mpr hab)
  have hRecip : 1/((b : ℝ)-(a : ℝ))≤D := (div_le_iff₀ hδ).mpr (by
    have h := (div_le_iff₀ hD).mp hGap
    rwa [mul_comm])
  have hTest := (H.verifier_promises hab).1
  change (m : ℝ)≤3/(((b : ℝ)-a)/(2*(L : ℝ)))^2+2 at hTest
  refine hTest.trans ?_
  have hMul : (L : ℝ)*(1/((b : ℝ)-(a : ℝ)))≤(24*(n : ℝ)+5)*D :=
    mul_le_mul hB hRecip (one_div_nonneg.mpr hδ.le) (by positivity)
  have hSq := pow_le_pow_left₀ (mul_nonneg hL.le (one_div_nonneg.mpr hδ.le)) hMul 2
  rw [mul_pow,mul_pow] at hSq
  have he : 3/(((b : ℝ)-a)/(2*(L : ℝ)))^2 =
      12*(L : ℝ)^2*(1/((b : ℝ)-a))^2 := by field_simp [hδ.ne',hL.ne']; ring
  rw [he]
  linarith only [mul_le_mul_of_nonneg_left hSq (by norm_num : (0 : ℝ)≤12)]

/-- The coherent verifier has completeness and soundness for every legal
open XYZ input and an explicit polynomial bound on its width and gate count. -/
theorem openXYZ_coherentVerifier_bounds {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) :
    let t := (encOpenXYZ x).length
    let Q := H.onMesh t
    let k := dyadicVerifierSamplingBits Q.coefficientList
    let L := (2 : ℚ)^k/(2 : ℚ)^t
    let m := dyadicVerifierRounds L a b
    let T := dyadicVerifierThreshold m L a b
    let K := t+24*t+6
    let M := 12*(24*t+5)^2*t^2+2
    let B := (6*t+2)*(4+6*(K+1))
    (Emin (xyzHam H) ≤ (a : ℝ) → ∃ v, vecNormSq v=1 ∧ (2/3 : ℝ)≤dyadicCoherentVerifierAcceptance Q m T v) ∧
    ((b : ℝ) ≤ Emin (xyzHam H) → ∀ v, vecNormSq v=1 → dyadicCoherentVerifierAcceptance Q m T v≤1/3) ∧
    coherentVerifierWidth m T (trialOutput Q.coefficientList n) ≤ M*(K+1+B+1+(t+1))+3+5*(M*M) ∧
    (dyadicCoherentVerifierCircuit Q m T).length ≤ M*(K+57*B+83*(6*t+1)+17)+19*(1+15*(M*M)) := by
  intro t Q k L m T K M B
  have hGrid := h.onMesh
  change Q.toXYZ=H.interpret at hGrid
  have hg := h.gap_from_tape_length
  have hnT : n≤t := sites_le_tape h
  have ht : 0<t := h.1.trans_le hnT
  have hab : a<b := sub_pos.mp (lt_of_lt_of_le (by positivity) hg)
  have hCoef : ∀ u, |xyzTermCoefficient Q.toXYZ u|≤2 := normalizedCoefficients h
  have hK : k≤K := by
    have hNorm := Q.verifierNormalization_linear hCoef
    have hN : L ≤ (24*n+5 : ℕ) := by
      apply (Rat.cast_le (K := ℝ)).mp
      push_cast
      exact hNorm
    have hLog := dyadicVerifierSamplingBits_logBound Q.coefficientList t (24*n+5) hN
    have hNat := Nat.log2_le_self (24*n+5)
    change k≤t+(24*n+5).log2+1 at hLog
    dsimp only [K]
    omega
  have hGapR : 1/(t : ℝ)≤(b : ℝ)-(a : ℝ) := by
    have H' : 1/(t : ℚ)≤b-a := hg
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast,Rat.cast_sub] using (Rat.cast_le (K := ℝ)).mpr H'
  have hMR := normalizedRoundBound Q hCoef hab (by exact_mod_cast ht : 0<(t : ℝ)) hGapR
  change (m : ℝ)≤12*((24 : ℝ)*n+5)^2*(t : ℝ)^2+2 at hMR
  have hM : m≤M := by
    have hm' : m≤12*(24*n+5)^2*t^2+2 := by exact_mod_cast hMR
    exact hm'.trans (by dsimp only [M]; gcongr)
  have hCount : Q.coefficientList.length≤6*t := by
    rw [show Q.coefficientList.length=xyzPauliTermCount n from List.length_ofFn]
    unfold xyzPauliTermCount
    omega
  let c := Q.coefficientList.length
  let B₀ := (c+1)*(4+6*(k+1))
  have hB : B₀≤B := by
    dsimp only [B₀,B]
    apply Nat.mul_le_mul (by omega)
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 6 (Nat.succ_le_succ hK)) 4
  have hc : c≤6*t := hCount
  have hw : k+1+B₀+1+(n+1)≤K+1+B+1+(t+1) := by omega
  have hgates : k+57*B₀+83*c+17≤K+57*B+83*(6*t+1)+17 := by omega
  have hsq := Nat.mul_le_mul hM hM
  have hs := dyadicCoherentVerifierCircuit_size Q m T
  have hAccept := Q.measuredVerifier_promises hab
  change (Emin Q.toXYZ.toMatrix≤(a : ℝ) → ∃ v, vecNormSq v=1 ∧
    (2/3 : ℝ)≤rayleigh (repeatedTestAcceptance Q.measurementEffect m T) v) ∧
    ((b : ℝ)≤Emin Q.toXYZ.toMatrix → ∀ v, vecNormSq v=1 →
    rayleigh (repeatedTestAcceptance Q.measurementEffect m T) v≤1/3) at hAccept
  rw [hGrid] at hAccept
  refine ⟨?_,?_,hs.1.trans ?_,hs.2.trans ?_⟩
  · intro hY
    obtain ⟨v,hv,hp⟩ := hAccept.1 hY
    exact ⟨v,hv,by rw [dyadicCoherentVerifierAcceptance_exact]; exact hp⟩
  · intro hN v hv
    rw [dyadicCoherentVerifierAcceptance_exact]
    exact hAccept.2 hN v hv
  · exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul hM hw) 3)
      (Nat.mul_le_mul_left 5 hsq)
  · exact Nat.add_le_add (Nat.mul_le_mul hM hgates)
      (Nat.mul_le_mul_left 19 (Nat.add_le_add_left (Nat.mul_le_mul_left 15 hsq) 1))

/-- The witness register and coherent sampling parameters computed from the
decoded input. This applies to every record tape. -/
def openXYZVerifierParameters (x : OpenXYZInput) : Σ n, DyadicXYZChain n × ℕ × ℕ :=
  let d := decodeOpenXYZ x
  let t := (encOpenXYZ x).length
  let Q := d.chain.onMesh t
  let k := dyadicVerifierSamplingBits Q.coefficientList
  let L : ℚ := (2 : ℚ)^k/(2 : ℚ)^t
  let m := dyadicVerifierRounds L d.lower d.upper
  ⟨d.sites,Q,m,dyadicVerifierThreshold m L d.lower d.upper⟩

/-- Acceptance and rejection of the coherent verifier on the actual
decoded tape, for all instances in either side of the promise. -/
theorem openXYZ_decodedVerifier_promises (x : OpenXYZInput) :
    let V := openXYZVerifierParameters x
    let A := dyadicCoherentVerifierAcceptance V.2.1 V.2.2.1 V.2.2.2
    (x∈openXYZ.yes → ∃ v, vecNormSq v=1 ∧ (2/3 : ℝ)≤A v) ∧
    (x∈openXYZ.no → ∀ v, vecNormSq v=1 → A v≤1/3) := by
  dsimp only
  constructor
  · rintro ⟨n,H,a,b,h,hY⟩
    unfold openXYZVerifierParameters
    rw [decodeOpenXYZ_exact h]
    exact (openXYZ_coherentVerifier_bounds h).1 hY
  · rintro ⟨n,H,a,b,h,hN⟩
    unfold openXYZVerifierParameters
    rw [decodeOpenXYZ_exact h]
    exact (openXYZ_coherentVerifier_bounds h).2.1 hN

/-- The verifier obtained from the binary word has the same completeness
and soundness as the verifier obtained from its decoded instance. -/
theorem openXYZ_binaryVerifier_promises (x : OpenXYZInput) :
    let V := openXYZVerifierParameters (decodeOpenXYZBits (encOpenXYZBits x))
    let A := dyadicCoherentVerifierAcceptance V.2.1 V.2.2.1 V.2.2.2
    (x∈openXYZ.yes → ∃ v, vecNormSq v=1 ∧ (2/3 : ℝ)≤A v) ∧
    (x∈openXYZ.no → ∀ v, vecNormSq v=1 → A v≤1/3) := by
  rw [decodeOpenXYZBits_exact]
  exact openXYZ_decodedVerifier_promises x

/-- A single repetition budget for all binary inputs of a given length. -/
def openXYZRoundsForLength (length : ℕ) : ℕ :=
  12*(24*length+5)^2*length^2+2

theorem openXYZTape_le_bits (x : OpenXYZInput) :
    (encOpenXYZ x).length ≤ (encOpenXYZBits x).length := by
  change (encOpenXYZ x).length ≤ (xyzPairBits (xyzBitPairs (encOpenXYZ x))).length
  induction encOpenXYZ x with
  | nil => decide
  | cons c cs ih =>
    simp only [xyzBitPairs,List.flatMap_cons,xyzPairBits,List.length_cons,
      List.cons_append,List.nil_append] at *
    omega

theorem OpenXYZValid.sites_le_bits {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) : n≤(encOpenXYZBits x).length :=
  (sites_le_tape h).trans (openXYZTape_le_bits x)

/-- Every promised input has the required acceptance gap using a number of
repetitions fixed by the binary input length. The comparison threshold is
computed from the two input thresholds and this common repetition budget. -/
theorem openXYZ_fixedRounds_promises {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) :
    let Q := H.onMesh (encOpenXYZ x).length
    let m := openXYZRoundsForLength (encOpenXYZBits x).length
    let L : ℚ := (2 : ℚ)^dyadicVerifierSamplingBits Q.coefficientList/(2 : ℚ)^Q.exponent
    let T := dyadicVerifierThreshold m L a b
    (Emin (xyzHam H) ≤ (a : ℝ) → ∃ v, vecNormSq v=1 ∧ (2/3 : ℝ)≤dyadicCoherentVerifierAcceptance Q m T v) ∧
    ((b : ℝ) ≤ Emin (xyzHam H) → ∀ v, vecNormSq v=1 → dyadicCoherentVerifierAcceptance Q m T v≤1/3) := by
  intro Q m L T
  let t := (encOpenXYZ x).length
  let ℓ := (encOpenXYZBits x).length
  have hn : n≤t := sites_le_tape h
  have hℓ : t≤ℓ := openXYZTape_le_bits x
  have ht : 0<t := h.1.trans_le hn
  have hg := h.gap_from_tape_length
  have hab : a<b := sub_pos.mp (lt_of_lt_of_le (by positivity) hg)
  have hGap : 1/(t : ℝ)≤(b : ℝ)-(a : ℝ) := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_natCast,Rat.cast_sub] using (Rat.cast_le (K := ℝ)).mpr hg
  have hB := normalizedRoundBound Q (normalizedCoefficients h) hab
    (by exact_mod_cast ht : 0<(t : ℝ)) hGap
  change ((dyadicVerifierRounds L a b : ℕ) : ℝ)≤12*((24 : ℝ)*n+5)^2*(t : ℝ)^2+2 at hB
  have hb : dyadicVerifierRounds L a b≤12*(24*n+5)^2*t^2+2 := by exact_mod_cast hB
  have hEnough : dyadicVerifierRounds L a b≤m :=
    hb.trans (by dsimp only [m,ℓ,openXYZRoundsForLength]; gcongr <;> omega)
  have hTerm (i : Fin Q.coefficientList.length) :
      (Q.measurementTerm i).IsHermitian ∧ opNorm (Q.measurementTerm i)≤1 :=
    ⟨pauliWord_isHermitian _,operatorNorm_isometry_le_one _ (pauliWord_isometry _)⟩
  have hResult := dyadicVerifierProgram_promises_of_rounds Q.coefficientList Q.exponent
    Q.measurementTerm hab hTerm m hEnough
  dsimp only at hResult
  rw [Q.sampledHamiltonian,emin_reindex,← Q.measurementEffect_exact,h.onMesh] at hResult
  simp only [dyadicCoherentVerifierAcceptance_exact]
  exact hResult

end QMA1D.PromiseStatement
