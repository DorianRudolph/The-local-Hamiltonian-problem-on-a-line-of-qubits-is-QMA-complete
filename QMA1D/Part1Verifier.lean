import QMA1D.Part1Normalize
import QMA1D.CslibVerifierPreprocess
import QMA1D.CslibXYZVerifier

/-! Polynomial-time rational preprocessing and the Part I verifier. -/

namespace QMA1D.Part1

open PromiseStatement
open Cslib.Complexity Cslib.Quantum Cslib.Circuits.Boolean Turing.MultiTapeTM
open scoped Polynomial

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem unaryPower_polytime (d : ℕ) :
    ComputableInPolyTime (fun n : ℕ => n^d) encUnary encUnary := by
  induction d with
  | zero => simpa only [pow_zero] using ComputableInPolyTime.const 1
  | succ k ih =>
    simpa only [pow_succ] using ComputableInPolyTime.unary_mul' ih (ComputableInPolyTime.id' (encIn := encUnary))

private theorem evalPolynomial_unary (p : ℕ[X]) :
    ComputableInPolyTime p.eval encUnary encUnary := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using ComputableInPolyTime.unary_add' hp hq
  | monomial d a =>
    simpa only [Polynomial.eval_monomial] using
      ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const a) (unaryPower_polytime d)

private theorem scale_unary (p : ℕ[X]) : ComputableInPolyTime (coefficientScale p) encUnary encUnary := by
  have h := evalPolynomial_unary p
  unfold coefficientScale
  fun_prop

private theorem gap_unary (p : ℕ[X]) : ComputableInPolyTime (verifierGapBound p) encUnary encUnary := by
  have h := (unaryPower_polytime 2).comp (scale_unary p)
  unfold verifierGapBound
  fun_prop

private theorem precision_unary (p : ℕ[X]) : ComputableInPolyTime (verifierPrecision p) encUnary encUnary := by
  have h := (unaryPower_polytime 2).comp (scale_unary p)
  unfold verifierPrecision
  fun_prop

private theorem round_polytime :
    ComputableInPolyTime (fun x : ℕ × ℚ => roundDyadicRat x.1 x.2)
      (encPair encUnary encRat) encRat := by
  have hPow := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const (2 : ℚ))
    (ComputableInPolyTime.fst encUnary encRat)
  have hMul := ComputableInPolyTime.rat_mul' hPow (ComputableInPolyTime.snd encUnary encRat)
  exact ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_intCast.comp (ComputableInPolyTime.rat_floor.comp hMul)) hPow

private def normCoeff (p : ℕ[X]) (l : ℕ) (q : ℚ) : ℚ :=
  roundDyadicRat (verifierPrecision p l) ((1/(coefficientScale p l : ℚ))*q)

private theorem roundComputed {α : Type} {enc : α ↪ List Bool} {r : α → ℕ} {u : α → ℚ}
    (hr : ComputableInPolyTime r enc encUnary) (hu : ComputableInPolyTime u enc encRat) :
    ComputableInPolyTime (fun x => roundDyadicRat (r x) (u x)) enc encRat :=
  ComputableInPolyTime.comp (f := fun z : ℕ × ℚ => roundDyadicRat z.1 z.2)
    (g := fun x => (r x,u x)) round_polytime (hr.prod hu)

private def normalizedValues (p : ℕ[X]) (x : List Bool) : List ℚ :=
  let l := x.length
  let rs := xyzRuntimeValues x
  0 :: ((rs.take (rs.length-2)).map (normCoeff p l) ++
    [normalizedLower p l (rs.getD (rs.length-2) 0),normalizedUpper p l (rs.getD (rs.length-1) 0)])

attribute [local irreducible] xyzRuntimeValues

private theorem recordIndex_polytime (k : ℕ) :
    ComputableInPolyTime (fun x : List Bool => (xyzRuntimeValues x).length-k) encBits encUnary :=
  ComputableInPolyTime.unary_sub'
    ((ComputableInPolyTime.length_list encRat).comp xyzRuntimeValues_polytime) (ComputableInPolyTime.const k)

private theorem wordScale_polytime (p : ℕ[X]) :
    ComputableInPolyTime (fun x : List Bool => (coefficientScale p x.length : ℚ)) encBits encRat :=
  ComputableInPolyTime.rat_natCast.comp
    (ComputableInPolyTime.unary_to_binary.comp ((scale_unary p).comp ComputableInPolyTime.length_bits))

private theorem wordPrecision_polytime (p : ℕ[X]) :
    ComputableInPolyTime (fun x : List Bool => verifierPrecision p x.length) encBits encUnary :=
  (precision_unary p).comp ComputableInPolyTime.length_bits

private theorem normalizeCoefficient_polytime (p : ℕ[X]) :
    ComputableInPolyTime (fun z : ℕ × ℚ => normCoeff p z.1 z.2)
      (encPair encUnary encRat) encRat := by
  have hF := ComputableInPolyTime.fst encUnary encRat
  have hScale := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp ((scale_unary p).comp hF))
  have hInv : ComputableInPolyTime (fun z : ℕ × ℚ => 1/(coefficientScale p z.1 : ℚ))
      (encPair encUnary encRat) encRat := ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1) hScale
  exact roundComputed ((precision_unary p).comp hF)
    (ComputableInPolyTime.rat_mul' hInv (ComputableInPolyTime.snd encUnary encRat))

private theorem normalizedCoefficients_polytime (p : ℕ[X]) :
    ComputableInPolyTime (fun x : List Bool =>
      ((xyzRuntimeValues x).take ((xyzRuntimeValues x).length-2)).map (normCoeff p x.length))
      encBits (encList encRat) := by
  have hTake : ComputableInPolyTime
      (fun x => (xyzRuntimeValues x).take ((xyzRuntimeValues x).length-2)) encBits (encList encRat) :=
    ComputableInPolyTime.listTakeWithInput xyzRuntimeValues_polytime (recordIndex_polytime 2)
  exact ComputableInPolyTime.mapWith (normalizeCoefficient_polytime p) ComputableInPolyTime.length_bits hTake

private theorem wordSlack_polytime (p : ℕ[X]) :
    ComputableInPolyTime (fun x : List Bool => 1/(8*(coefficientScale p x.length : ℚ)^2)) encBits encRat := by
  have hw := wordScale_polytime p
  have hh : ComputableInPolyTime (fun x : List Bool => (coefficientScale p x.length : ℚ)^2) encBits encRat := by
    rw [show (fun x : List Bool => (coefficientScale p x.length : ℚ)^2) =
        fun x => (coefficientScale p x.length : ℚ)*(coefficientScale p x.length : ℚ) by
          funext x; rw [pow_two]]
    exact ComputableInPolyTime.rat_mul' hw hw
  exact ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 8) hh)

private theorem wordThreshold_polytime (p : ℕ[X]) (k : ℕ) :
    ComputableInPolyTime (fun x : List Bool =>
      let rs := xyzRuntimeValues x
      (rs.getD (rs.length-k) 0)/(coefficientScale p x.length : ℚ)) encBits encRat :=
  ComputableInPolyTime.rat_div' (ComputableInPolyTime.listGetDWithInput
    xyzRuntimeValues_polytime (recordIndex_polytime k) 0) (wordScale_polytime p)

private theorem normalizedLower_polytime (p : ℕ[X]) :
    ComputableInPolyTime (fun x : List Bool =>
      normalizedLower p x.length ((xyzRuntimeValues x).getD ((xyzRuntimeValues x).length-2) 0)) encBits encRat :=
  roundComputed (wordPrecision_polytime p)
    (ComputableInPolyTime.rat_add' (wordThreshold_polytime p 2) (wordSlack_polytime p))

private theorem normalizedUpper_polytime (p : ℕ[X]) :
    ComputableInPolyTime (fun x : List Bool =>
      normalizedUpper p x.length ((xyzRuntimeValues x).getD ((xyzRuntimeValues x).length-1) 0)) encBits encRat :=
  roundComputed (wordPrecision_polytime p)
    (ComputableInPolyTime.rat_sub' (wordThreshold_polytime p 1) (wordSlack_polytime p))

private theorem pairList_polytime {α β : Type} {enc : α ↪ List Bool} {out : β ↪ List Bool}
    {a b : α → β} (ha : ComputableInPolyTime a enc out) (hb : ComputableInPolyTime b enc out) :
    ComputableInPolyTime (fun x => [a x,b x]) enc (encList out) :=
  (ComputableInPolyTime.cons out).comp
    (ha.prod ((ComputableInPolyTime.cons out).comp (hb.prod (ComputableInPolyTime.const []))))

section
attribute [local irreducible] normalizedLower normalizedUpper

private theorem normalizedThresholds_polytime (p : ℕ[X]) :
    ComputableInPolyTime (fun x : List Bool =>
      [normalizedLower p x.length ((xyzRuntimeValues x).getD ((xyzRuntimeValues x).length-2) 0),
        normalizedUpper p x.length ((xyzRuntimeValues x).getD ((xyzRuntimeValues x).length-1) 0)])
      encBits (encList encRat) :=
  pairList_polytime (normalizedLower_polytime p) (normalizedUpper_polytime p)

end

private theorem normalizedValues_polytime (p : ℕ[X]) :
    ComputableInPolyTime (normalizedValues p) encBits (encList encRat) := by
  have hZero : ComputableInPolyTime (fun _ : List Bool => (0 : ℚ)) encBits encRat :=
    ComputableInPolyTime.const 0
  have hTail := (normalizedCoefficients_polytime p).listAppend' (normalizedThresholds_polytime p)
  have hAll := (ComputableInPolyTime.cons encRat).comp (hZero.prod hTail)
  exact hAll.of_enc_eq (fun _ => rfl)

private theorem normalizedValues_exact {p : ℕ[X]} {xs : XYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : Valid p xs H a b) :
    let l := (encXYZ xs).length
    normalizedValues p (encXYZ xs) =
      xyzValues (normalizedHamiltonian p l H) (normalizedLower p l a) (normalizedUpper p l b) := by
  intro l
  have hVals : 0 :: xyzRuntimeValues (encXYZ xs) = xyzValues H a b := by
    change 0 :: xyzRuntimeValues (encOpenXYZBits (xs,0)) = _
    rw [xyzRuntimeValues_exact]
    exact h.2.1
  let r := xyzRuntimeValues (encXYZ xs)
  obtain ⟨h0,hTail⟩ := List.cons.inj hVals
  have hLast : r.getD (r.length-2) 0 = a ∧ r.getD (r.length-1) 0 = b := by
    change r = (xyzValues H a b).tail at hTail
    rw [hTail]
    have hEnds (u : List ℚ) :
        (u++[a,b]).getD ((u++[a,b]).length-2) 0=a ∧
        (u++[a,b]).getD ((u++[a,b]).length-1) 0=b := by
      have h₁ : (u++[a,b]).length-2=u.length := by simp
      have h₂ : (u++[a,b]).length-1=u.length+1 := by simp
      rw [h₁,h₂,List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega)]
      simp
    exact hEnds _
  have hReal := xyzValues_mapCoefficients H a b (normalizedLower p l a) (normalizedUpper p l b) (normCoeff p l)
  rw [← hVals] at hReal
  change normCoeff p l H.scalar :: ((r.take (r.length+1-3)).map (normCoeff p l) ++
    [normalizedLower p l a,normalizedUpper p l b]) = _ at hReal
  have hS : normCoeff p l H.scalar=0 := by
    rw [← h0]
    simp [normCoeff,roundDyadicRat]
  change normalizedValues p (encXYZ xs) =
    xyzValues ⟨normCoeff p l H.scalar,fun e axis => normCoeff p l (H.exchange e axis),
      fun i axis => normCoeff p l (H.field i axis)⟩ _ _
  rw [← hReal,hS]
  change 0 :: ((r.take (r.length-2)).map (normCoeff p l) ++
    [normalizedLower p l (r.getD (r.length-2) 0),normalizedUpper p l (r.getD (r.length-1) 0)]) = _
  rw [hLast.1,hLast.2,show r.length+1-3=r.length-2 by omega]

private def binaryRecord (q : ℚ) : BinaryRational :=
  ⟨⟨decide (q.num<0),q.num.natAbs.bits⟩,q.den.bits⟩

private theorem binaryValueLE_bits (n : ℕ) : binaryValueLE n.bits = n := by
  have he (xs : List Bool) : binaryValueLE xs = xs.foldr Nat.bit 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [binaryValueLE,List.foldr_cons,ih]
      cases x <;> simp [Nat.bit] <;> omega
  rw [he,Nat.foldr_bit_bits]

private theorem binaryRecord_value (q : ℚ) : (binaryRecord q).value = q := by
  rw [BinaryRational.value]
  simp only [binaryRecord,BinaryInteger.value,binaryValueLE_bits]
  rw [show (if decide (q.num<0) then -(q.num.natAbs : ℤ) else q.num.natAbs) = q.num by
    cases h : q.num <;> simp <;> omega]
  exact Rat.num_div_den q

private def cellBits (a : OpenXYZLetter) : List Bool :=
  [(letterBitPairs a).1.1,(letterBitPairs a).1.2,(letterBitPairs a).2.1,(letterBitPairs a).2.2]

private def recordBits (q : ℚ) : List Bool :=
  cellBits (.inl (some (.inr (decide (q.num<0))))) ++
  (q.num.natAbs.bits.flatMap fun b => cellBits (.inl (some (.inl (.inl b))))) ++
  (q.den.bits.flatMap fun b => cellBits (.inl (some (.inl (.inr b))))) ++ cellBits (.inl none)

private theorem recordBits_polytime : ComputableInPolyTime recordBits encRat encBits := by
  have hn := ComputableInPolyTime.rat_num
  have hd := ComputableInPolyTime.rat_den
  have hs := ComputableInPolyTime.intBin_lt' hn (ComputableInPolyTime.const 0)
  let flat (f : Bool → List Bool) (x : List Bool) := x.flatMap f
  have hf (f : Bool → List Bool) : ComputableInPolyTime (flat f) encBits encBits := by
    have hbit := ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits) f
    have hid := ComputableInPolyTime.bitsToList
    have hList := ComputableInPolyTime.bitsToList.comp hbit
    exact ComputableInPolyTime.listToBits.comp
      (ComputableInPolyTime.flatMapWithInput hid (hList.comp (ComputableInPolyTime.snd _ _)))
  have hSign := (ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encBits)
    (fun b => cellBits (.inl (some (.inr b))))).comp hs
  have hNum := (hf fun b => cellBits (.inl (some (.inl (.inl b))))).comp
    (ComputableInPolyTime.natBits.comp (ComputableInPolyTime.intBin_natAbs.comp hn))
  have hDen := (hf fun b => cellBits (.inl (some (.inl (.inr b))))).comp
    (ComputableInPolyTime.natBits.comp hd)
  exact (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsAppend
    (ComputableInPolyTime.bitsAppend hSign hNum) hDen)
    (ComputableInPolyTime.const (cellBits (.inl none))))

private theorem encodedCells_bits (xs : List OpenXYZLetter) :
    xyzPairBits (xyzBitPairs xs) = xs.flatMap cellBits := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [xyzBitPairs,List.flatMap_cons,xyzPairBits,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil] at ih ⊢
    simp only [cellBits,List.cons_append]
    exact congrArg (fun tail => (letterBitPairs a).1.1 :: (letterBitPairs a).1.2 ::
      (letterBitPairs a).2.1 :: (letterBitPairs a).2.2 :: tail) ih

private theorem binaryRecords_bits (rs : List ℚ) (k : ℕ) :
    encOpenXYZBits (rs.map binaryRecord,k) =
      rs.flatMap recordBits ++ (List.replicate k (cellBits (.inr ()))).flatten := by
  change xyzPairBits (xyzBitPairs (encOpenXYZ (rs.map binaryRecord,k))) = _
  rw [encodedCells_bits]
  have hBody (qs : List ℚ) :
      ((encodedRows binaryRationalWord (qs.map binaryRecord)).map Sum.inl).flatMap cellBits = qs.flatMap recordBits := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      simp only [encodedRows,List.map_cons,List.flatMap_cons,List.map_append,List.map_map,List.flatMap_append,
        List.length_map,Function.comp_def] at ih ⊢
      rw [ih]
      simp [binaryRationalWord,binaryRecord,recordBits,List.flatMap_map,List.flatMap_append,List.append_assoc]
  rw [encOpenXYZ,List.flatMap_append,hBody]
  simp [List.map_replicate,List.flatMap_replicate]

private def normalizedBody (p : ℕ[X]) (word : List Bool) : List Bool :=
  (normalizedValues p word).flatMap recordBits

private theorem normalizedBody_polytime (p : ℕ[X]) :
    ComputableInPolyTime (normalizedBody p) encBits encBits := by
  apply ComputableInPolyTime.listToBits.comp
  exact ComputableInPolyTime.flatMapWithInput (normalizedValues_polytime p)
    (ComputableInPolyTime.bitsToList.comp (recordBits_polytime.comp (ComputableInPolyTime.snd _ _)))

private def paddedWidth (p S : ℕ[X]) (l : ℕ) : ℕ := 4*(S.eval l+verifierGapBound p l)

private def suffixCount (p S : ℕ[X]) (x : List Bool) : ℕ :=
  S.eval x.length+verifierGapBound p x.length-(normalizedBody p x).length/4

private def paddedWord (p S : ℕ[X]) (x : List Bool) : List Bool :=
  normalizedBody p x ++ (List.replicate (suffixCount p S x) (cellBits (.inr ()))).flatten

private theorem paddedWidth_polytime (p S : ℕ[X]) :
    ComputableInPolyTime (paddedWidth p S) encUnary encUnary := by
  have hS := evalPolynomial_unary S
  have h := gap_unary p
  unfold paddedWidth
  fun_prop

private theorem paddedWord_polytime (p S : ℕ[X]) :
    ComputableInPolyTime (paddedWord p S) encBits encBits := by
  have hl := ComputableInPolyTime.length_bits
  have hN := normalizedBody_polytime p
  have hCount := ComputableInPolyTime.unary_sub'
    (ComputableInPolyTime.unary_add' ((evalPolynomial_unary S).comp hl) ((gap_unary p).comp hl))
    ((ComputableInPolyTime.unary_div_const 4).comp (hl.comp hN))
  have hPads := ComputableInPolyTime.replicate hCount
    (ComputableInPolyTime.const (encOut := encList encBool) (cellBits (.inr ())))
  exact ComputableInPolyTime.bitsAppend hN
    (ComputableInPolyTime.listToBits.comp ((ComputableInPolyTime.flatten encBool).comp hPads))

private theorem paddedWord_length {p S : ℕ[X]} (x : List Bool) (h : (normalizedBody p x).length ≤ S.eval x.length) :
    (paddedWord p S x).length = paddedWidth p S x.length := by
  have hBody : (normalizedBody p x).length % 4=0 := by
    have he := (congrArg List.length (binaryRecords_bits (normalizedValues p x) 0)).symm
    simp only [List.replicate_zero,List.flatten_nil,List.append_nil,normalizedBody] at he
    rw [encOpenXYZBits_length] at he
    change (normalizedBody p x).length= _ at he
    omega
  simp only [paddedWord,paddedWidth,suffixCount,List.length_append,List.length_flatten,
    List.map_replicate,List.sum_replicate,nsmul_eq_mul,cellBits,List.length_cons,List.length_nil]
  change (normalizedBody p x).length+
    (S.eval x.length+verifierGapBound p x.length-(normalizedBody p x).length/4)*4 = _
  omega

private theorem paddedWord_exact (p S : ℕ[X]) (x : List Bool) :
    paddedWord p S x = encOpenXYZBits ((normalizedValues p x).map binaryRecord,suffixCount p S x) :=
  (binaryRecords_bits (normalizedValues p x) (suffixCount p S x)).symm

private theorem paddedWord_valid {p S : ℕ[X]} {xs : XYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : Valid p xs H a b) (hS : (normalizedBody p (encXYZ xs)).length ≤ S.eval (encXYZ xs).length) :
    let x := encXYZ xs
    let l := x.length
    let z := ((normalizedValues p x).map binaryRecord,suffixCount p S x)
    OpenXYZValid z (normalizedHamiltonian p l H) (normalizedLower p l a) (normalizedUpper p l b) := by
  intro x l z
  obtain ⟨hs,hJ,hF,hg,_,_⟩ := normalizedPromises h
  have hk : verifierGapBound p l ≤ z.2 := by
    have hK : 0 < verifierGapBound p l := by unfold verifierGapBound coefficientScale; positivity
    change (normalizedBody p x).length ≤ S.eval l at hS
    change verifierGapBound p l ≤ S.eval l+verifierGapBound p l-(normalizedBody p x).length/4
    omega
  have hpos : 0<verifierGapBound p l := by unfold verifierGapBound coefficientScale; positivity
  have he : z.1.map BinaryRational.value = normalizedValues p x := by
    rw [show z.1=(normalizedValues p x).map binaryRecord from rfl, List.map_map]
    exact List.map_congr_left (fun q _ => binaryRecord_value q) |>.trans (List.map_id _)
  have hv : z.1.map BinaryRational.value =
      xyzValues (normalizedHamiltonian p l H) (normalizedLower p l a) (normalizedUpper p l b) := by
    exact he.trans (normalizedValues_exact h)
  refine ⟨h.1,hv,?_,hs,hJ,hF,hpos.trans_le hk,?_⟩
  · intro q hq
    rw [← hv,he] at hq
    simp only [normalizedValues,List.mem_cons,List.mem_append,List.mem_map,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | ⟨q,_,rfl⟩ | rfl | rfl
    · exact ⟨0,0,by norm_num⟩
    all_goals exact ⟨_,verifierPrecision p l,rfl⟩
  · exact (one_div_le_one_div_of_le (by exact_mod_cast hpos) (by exact_mod_cast hk)).trans hg

private theorem reindexedAcceptanceBounds (V : UniformVerifierFamily) {l : ℕ} {y : List Bool}
    (hy : y.length=l) (A : Qubits (V.witnessLength l) → ℝ)
    (hA : ∀ v, A v=V.acceptProb y (hy.symm ▸ v)) :
    ((∃ v, ‖v‖=1 ∧ (2/3 : ℝ) ≤ V.acceptProb y v) → ∃ v, ‖v‖=1 ∧ (2/3 : ℝ) ≤ A v) ∧
    ((∀ v, ‖v‖=1 → V.acceptProb y v ≤ (1/3 : ℝ)) → ∀ v, ‖v‖=1 → A v ≤ (1/3 : ℝ)) := by
  subst l
  constructor
  · rintro ⟨v,hv,hYes⟩
    refine ⟨v,hv,?_⟩
    exact (hA v).symm ▸ hYes
  · intro hNo v hv
    exact (hA v).symm ▸ hNo v hv

set_option maxHeartbeats 4500000 in
theorem openXYZ_mem_PromiseQMA (p : ℕ[X]) :
    openXYZ p ∈ PromiseQMA (fun _ => 2/3) (fun _ => 1/3) encXYZ := by
  obtain ⟨S,hS⟩ := (normalizedBody_polytime p).polyBounded_length.exists_polynomial
  have hS' (x : List Bool) : (normalizedBody p x).length ≤ S.eval x.length := hS x
  let L := paddedWidth p S
  have hL := paddedWidth_polytime p S
  have hF : ComputableInPolyTime (fun z : ℕ × List Bool => paddedWord p S z.2)
      (encPair encUnary encBits) encBits := (paddedWord_polytime p S).comp (ComputableInPolyTime.snd _ _)
  obtain ⟨C,hC,hEval⟩ := CircuitValue.exists_uniformCircuitFamily
    (ComputableInPolyTime.id' (encIn := encUnary)) hL hF
  let V := openXYZUniformVerifier
  let W := preprocessedVerifier V L hL C hC
  refine ⟨W,?_⟩
  intro xs
  let x := encXYZ xs
  let z := ((normalizedValues p x).map binaryRecord,suffixCount p S x)
  let y := paddedWord p S x
  have hy : y.length = L x.length := paddedWord_length x (hS' x)
  have hz : y = encOpenXYZBits z := paddedWord_exact p S x
  have hc' (i : Fin (L x.length)) :
      (C x.length).eval interpretation (fun j => x.getD j.val false) i = y.getD i.val false := by
    have hx : List.ofFn (fun j : Fin x.length => x.getD j.val false) = x := by
      apply List.ext_getElem (by simp)
      intro j hj hk
      simp [List.getD_eq_getElem?_getD,hk]
    simpa only [hx] using hEval x.length (fun j => x.getD j.val false) i
  have hAcc (v : Qubits (V.witnessLength (L x.length))) :
      W.acceptProb x v = V.acceptProb y (hy.symm ▸ v) :=
    preprocessedVerifier_acceptProb V hL hC x y hy hc' v
  have hTransfer := reindexedAcceptanceBounds V hy (fun v => W.acceptProb x v) hAcc
  constructor
  · rintro ⟨n,H,a,b,h,hY⟩
    obtain ⟨_,_,_,_,hY',_⟩ := normalizedPromises h
    apply hTransfer.1
    rw [hz]
    exact (openXYZUniformVerifier_isQMAVerifier z).1
      ⟨_,_,_,_,paddedWord_valid h (hS' x), hY' hY⟩
  · rintro ⟨n,H,a,b,h,hN⟩ v hv
    obtain ⟨_,_,_,_,_,hN'⟩ := normalizedPromises h
    have hQ : z ∈ cslibOpenXYZ.no := ⟨_,_,_,_,paddedWord_valid h (hS' x),hN' hN⟩
    have hSound : ∀ (u : Qubits (V.witnessLength y.length)), ‖u‖=1 → V.acceptProb y u ≤ (1/3 : ℝ) := by
      rw [hz]
      exact (openXYZUniformVerifier_isQMAVerifier z).2 hQ
    exact hTransfer.2 hSound v hv

theorem openXYZ_complete : OpenXYZCompleteness := by
  obtain ⟨p₀,h₀⟩ := openXYZ_hard
  exact ⟨p₀,fun p hp => ⟨openXYZ_mem_PromiseQMA p,h₀ p hp⟩⟩

end QMA1D.Part1
