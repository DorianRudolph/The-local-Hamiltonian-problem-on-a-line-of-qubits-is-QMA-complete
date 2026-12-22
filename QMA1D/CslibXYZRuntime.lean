import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import QMA1D.CslibXYZRecords

/-! Fixed-length classical computations carried out inside the Part I verifier.
The selector draws a coefficient slot and an independent uniform dyadic fraction.
The selected slot supplies a signed Pauli outcome, and all unused probability
is assigned to a fair outcome. -/

namespace QMA1D.PromiseStatement

open Turing.MultiTapeTM
open Cslib.Circuits Cslib.Circuits.Boolean

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def xyzSelectorBits (length : ℕ) : ℕ := (6*length+1).log2+1

def xyzSelectorWidth (length : ℕ) : ℕ := length+xyzSelectorBits length+length

def xyzSelectionWidth (length : ℕ) : ℕ := 2*(6*length)

def xyzSlotNormalization (length : ℕ) : ℚ := (2 : ℚ)^xyzSelectorBits length

def selectorSide (negative : Bool) (coefficient fraction : ℚ) : Bool :=
  if negative then decide (fraction < -coefficient) else decide (fraction < coefficient)

def selectorRow (length : ℕ) (rs : List ℚ) (slot : ℕ) (u : ℚ) (j : ℕ) : Bool :=
  let sites := rs.length/6
  let address := j/2
  let index := if address<3*length then address else address-3*length
  let valid := if address<3*length then decide (index<3*(sites-1)) else decide (index<3*sites)
  let i := if address<3*length then index+1 else 1+3*(sites-1)+index
  let negative := j%2 != 0
  (i == slot) && valid && selectorSide negative (rs.getD i 0) u

/-- In order, one flag for each positive and negative coefficient slot. -/
def xyzRuntimeSelector (x : ℕ × List Bool) : List Bool :=
  let length := x.1
  let bits := xyzSelectorBits length
  let rs := xyzRuntimeValues (x.2.take length)
  let slot := ofBits ((x.2.drop length).take bits)
  let u := (ofBits ((x.2.drop (length+bits)).take length) : ℚ)/(2 : ℚ)^length
  (List.range (xyzSelectionWidth length)).map (selectorRow length rs slot u)

theorem xyzSelectorBits_polytime : ComputableInPolyTime xyzSelectorBits encUnary encUnary := by
  have h : ComputableInPolyTime (fun n : ℕ => 6*n+1) encUnary encUnary := by fun_prop
  have hl := (ComputableInPolyTime.binary_log_two.comp ComputableInPolyTime.unary_to_binary).comp h
  unfold xyzSelectorBits
  simp only [Nat.log2_eq_log_two]
  fun_prop

private abbrev SelectorTask := (ℕ × List ℚ × ℕ × ℚ) × ℕ
private abbrev encSelectorTask : SelectorTask ↪ List Bool :=
  encPair (encPair encUnary (encPair (encList encRat) (encPair encNat encRat))) encUnary

private theorem binaryEquality {α : Type} {e : α ↪ List Bool} {a b : α → ℕ}
    (ha : ComputableInPolyTime a e encNat) (hb : ComputableInPolyTime b e encNat) :
    ComputableInPolyTime (fun x => a x == b x) e encBool := by
  have hl := ComputableInPolyTime.binary_lt' ha hb
  have hr := ComputableInPolyTime.binary_lt' hb ha
  have h : ComputableInPolyTime (fun x => !(decide (a x<b x) || decide (b x<a x))) e encBool := by
    fun_prop
  apply h.of_enc_eq
  intro x
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp
  omega

private theorem selectorRow_polytime :
    ComputableInPolyTime (fun p : SelectorTask =>
      selectorRow p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      encSelectorTask encBool := by
  have hSide : ComputableInPolyTime (fun p : Bool × ℚ × ℚ => selectorSide p.1 p.2.1 p.2.2)
      (encPair encBool (encPair encRat encRat)) encBool := by
    unfold selectorSide
    fun_prop
  have hi : ComputableInPolyTime (fun p : SelectorTask => p.2/2) encSelectorTask encUnary :=
    (ComputableInPolyTime.unary_div_const 2).comp (ComputableInPolyTime.snd _ _)
  have hs : ComputableInPolyTime (fun p : SelectorTask => p.1.2.1.length/6) encSelectorTask encUnary :=
    (ComputableInPolyTime.unary_div_const 6).comp (by fun_prop)
  have hm : ComputableInPolyTime (fun p : SelectorTask => p.2%2) encSelectorTask encUnary :=
    ComputableInPolyTime.unary_mod' (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.const 2)
  let a (p : SelectorTask) := p.2/2
  let n (p : SelectorTask) := p.1.2.1.length/6
  let b (p : SelectorTask) := 3*p.1.1
  let i (p : SelectorTask) := if a p<b p then a p else a p-b p
  let j (p : SelectorTask) := if a p<b p then i p+1 else 1+3*(n p-1)+i p
  let v (p : SelectorTask) := if a p<b p then decide (i p<3*(n p-1)) else decide (i p<3*n p)
  have ha : ComputableInPolyTime a encSelectorTask encUnary := hi
  have hn : ComputableInPolyTime n encSelectorTask encUnary := hs
  have hb : ComputableInPolyTime b encSelectorTask encUnary := by unfold b; fun_prop
  have hTest := ComputableInPolyTime.unary_lt' ha hb
  have hIndex : ComputableInPolyTime i encSelectorTask encUnary := by
    simpa only [i,decide_eq_true_eq] using ComputableInPolyTime.ite hTest ha (ComputableInPolyTime.unary_sub' ha hb)
  have hNminus := ComputableInPolyTime.unary_sub' hn (ComputableInPolyTime.const 1)
  have hThree : ComputableInPolyTime (fun _ : SelectorTask => 3) encSelectorTask encUnary :=
    ComputableInPolyTime.const 3
  have hBond := ComputableInPolyTime.unary_mul' hThree hNminus
  have hField := ComputableInPolyTime.unary_mul' hThree hn
  have hJ : ComputableInPolyTime j encSelectorTask encUnary := by
    simpa only [j,decide_eq_true_eq] using
      ComputableInPolyTime.ite hTest (ComputableInPolyTime.unary_add' hIndex (ComputableInPolyTime.const 1))
      (ComputableInPolyTime.unary_add' (ComputableInPolyTime.unary_add'
        (ComputableInPolyTime.const 1) hBond) hIndex)
  have hv : ComputableInPolyTime v encSelectorTask encBool := by
    simpa only [v,decide_eq_true_eq] using
      ComputableInPolyTime.ite hTest (ComputableInPolyTime.unary_lt' hIndex hBond)
      (ComputableInPolyTime.unary_lt' hIndex hField)
  have hRest := (ComputableInPolyTime.snd (encList encRat) (encPair encNat encRat)).comp
    ((ComputableInPolyTime.snd encUnary (encPair (encList encRat) (encPair encNat encRat))).comp
      (ComputableInPolyTime.fst _ encUnary))
  have hSlot := (ComputableInPolyTime.fst encNat encRat).comp hRest
  have he := binaryEquality (ComputableInPolyTime.unary_to_binary.comp hJ) hSlot
  have hNeg : ComputableInPolyTime (fun p : SelectorTask => p.2%2 != 0) encSelectorTask encBool :=
    ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.unary_beq hm (ComputableInPolyTime.const 0))
  have hq : ComputableInPolyTime (fun p : SelectorTask => p.1.2.1.getD (j p) 0) encSelectorTask encRat := by
    fun_prop
  have hU := (ComputableInPolyTime.snd encNat encRat).comp hRest
  have h := hSide.comp (hNeg.prod (hq.prod hU))
  change ComputableInPolyTime (fun p : SelectorTask => (j p == p.1.2.2.1) && v p &&
    selectorSide (p.2%2 != 0) (p.1.2.1.getD (j p) 0) p.1.2.2.2) encSelectorTask encBool
  have hAnd : ComputableInPolyTime (fun p : Bool × Bool => p.1 && p.2)
      (encPair encBool encBool) encBool := ComputableInPolyTime.of_finite _
  exact hAnd.comp ((hAnd.comp (he.prod hv)).prod h)

private theorem selectorInputs_polytime :
    ComputableInPolyTime (fun p : ℕ × List Bool =>
      (p.1,xyzRuntimeValues (p.2.take p.1),
        ofBits ((p.2.drop p.1).take (xyzSelectorBits p.1)),
        (ofBits ((p.2.drop (p.1+xyzSelectorBits p.1)).take p.1) : ℚ)/(2 : ℚ)^p.1))
      (encPair encUnary encBits) (encPair encUnary (encPair (encList encRat) (encPair encNat encRat))) := by
  have hrs := xyzRuntimeValues_polytime
  have hb := xyzSelectorBits_polytime
  have hnat := ComputableInPolyTime.bitsToNat
  fun_prop

theorem xyzRuntimeSelector_polytime :
    ComputableInPolyTime xyzRuntimeSelector (encPair encUnary encBits) encBits := by
  have hi : ComputableInPolyTime (fun p : ℕ × List Bool => List.range (xyzSelectionWidth p.1))
      (encPair encUnary encBits) (encList encUnary) := by
    unfold xyzSelectionWidth
    fun_prop
  have h := ComputableInPolyTime.mapWith selectorRow_polytime selectorInputs_polytime hi
  exact ComputableInPolyTime.listToBits.comp h

def xyzRuntimeThreshold (length : ℕ) (rs : List ℚ) : ℚ :=
  let a := rs.getD (rs.length-2) 0
  let b := rs.getD (rs.length-1) 0
  let L := xyzSlotNormalization length
  (openXYZRoundsForLength length : ℚ)*((1/2-b/(2*L))+(1/2-a/(2*L)))/2

/-- Test the number of positive outcomes against the input thresholds. -/
def xyzRuntimeCounter (x : ℕ × List Bool) : List Bool :=
  let m := openXYZRoundsForLength x.1
  let rs := xyzRuntimeValues (x.2.take x.1)
  let hits := ((x.2.drop x.1).take m).count true
  [decide (xyzRuntimeThreshold x.1 rs≤(hits : ℚ))]

private theorem xyzRuntimeThreshold_polytime :
    ComputableInPolyTime (fun p : ℕ × List ℚ => xyzRuntimeThreshold p.1 p.2)
      (encPair encUnary (encList encRat)) encRat := by
  have hm := openXYZRoundsForLength_polytime
  have hk := xyzSelectorBits_polytime
  have hL : ComputableInPolyTime (fun p : ℕ × List ℚ => xyzSlotNormalization p.1)
      (encPair encUnary (encList encRat)) encRat := by
    unfold xyzSlotNormalization
    fun_prop
  have hM : ComputableInPolyTime (fun p : ℕ × List ℚ => (openXYZRoundsForLength p.1 : ℚ))
      (encPair encUnary (encList encRat)) encRat :=
    ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp (hm.comp (ComputableInPolyTime.fst _ _)))
  have hs : ComputableInPolyTime (fun p : ℕ × List ℚ => p.2) (encPair encUnary (encList encRat)) (encList encRat) :=
    ComputableInPolyTime.snd _ _
  have hLen := (ComputableInPolyTime.length_list encRat).comp hs
  have ha := ComputableInPolyTime.listGetDWithInput hs
    (ComputableInPolyTime.unary_sub' hLen (ComputableInPolyTime.const 2)) 0
  have hb := ComputableInPolyTime.listGetDWithInput hs
    (ComputableInPolyTime.unary_sub' hLen (ComputableInPolyTime.const 1)) 0
  have hD := ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 2) hL
  have hA := ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1/2)) (ComputableInPolyTime.rat_div' ha hD)
  have hB := ComputableInPolyTime.rat_sub' (ComputableInPolyTime.const (1/2)) (ComputableInPolyTime.rat_div' hb hD)
  exact ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' hM (ComputableInPolyTime.rat_add' hB hA))
    (ComputableInPolyTime.const 2)

theorem xyzRuntimeCounter_polytime :
    ComputableInPolyTime xyzRuntimeCounter (encPair encUnary encBits) encBits := by
  have hm := openXYZRoundsForLength_polytime
  have hr := xyzRuntimeValues_polytime
  have ht := xyzRuntimeThreshold_polytime.comp
    (show ComputableInPolyTime (fun p : ℕ × List Bool => (p.1,xyzRuntimeValues (p.2.take p.1)))
      (encPair encUnary encBits) (encPair encUnary (encList encRat)) by fun_prop)
  have hHits : ComputableInPolyTime
      (fun p : ℕ × List Bool => ((p.2.drop p.1).take (openXYZRoundsForLength p.1)).count true)
      (encPair encUnary encBits) encUnary := by fun_prop
  have hRat := ComputableInPolyTime.rat_natCast.comp (ComputableInPolyTime.unary_to_binary.comp hHits)
  have hBool : ComputableInPolyTime
      (fun p : ℕ × List Bool =>
        decide (xyzRuntimeThreshold p.1 (xyzRuntimeValues (p.2.take p.1)) ≤
          (((p.2.drop p.1).take (openXYZRoundsForLength p.1)).count true : ℚ)))
      (encPair encUnary encBits) encBool := by
    exact ComputableInPolyTime.rat_le' ht hRat
  have hs : ComputableInPolyTime (fun b : Bool => [b]) encBool encBits := ComputableInPolyTime.of_finite _
  exact hs.comp hBool

theorem xyzRuntimeSelector_uniform :
    ∃ C : (l : ℕ) → Circuit signature (xyzSelectorWidth l) (xyzSelectionWidth l),
      ComputableInPolyTime (fun l => (C l).code) encUnary encCode ∧
      ∀ l x j, (C l).eval interpretation x j = (xyzRuntimeSelector (l,List.ofFn x)).getD j.val false := by
  have hk := xyzSelectorBits_polytime
  apply Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily _ _ xyzRuntimeSelector_polytime
  · unfold xyzSelectorWidth
    fun_prop
  · unfold xyzSelectionWidth
    fun_prop

theorem xyzRuntimeCounter_uniform :
    ∃ C : (l : ℕ) → Circuit signature (l+openXYZRoundsForLength l) 1,
      ComputableInPolyTime (fun l => (C l).code) encUnary encCode ∧
      ∀ l x j, (C l).eval interpretation x j = (xyzRuntimeCounter (l,List.ofFn x)).getD j.val false := by
  have hm := openXYZRoundsForLength_polytime
  exact Cslib.Complexity.CircuitValue.exists_uniformCircuitFamily
    (by fun_prop) (ComputableInPolyTime.const 1) xyzRuntimeCounter_polytime

theorem xyzRuntimeSelector_exact (x : OpenXYZInput) (slots fractions : List Bool)
    (hs : slots.length=xyzSelectorBits (encOpenXYZBits x).length)
    (hf : fractions.length=(encOpenXYZBits x).length) :
    let l := (encOpenXYZBits x).length
    xyzRuntimeSelector (l,encOpenXYZBits x++slots++fractions) =
      (List.range (xyzSelectionWidth l)).map
        (selectorRow l (x.1.map BinaryRational.value) (ofBits slots) ((ofBits fractions : ℚ)/(2 : ℚ)^l)) := by
  intro l
  unfold xyzRuntimeSelector
  dsimp only
  rw [List.append_assoc,List.take_append_length,xyzRuntimeValues_exact,List.drop_append_length,
    ← hs,List.take_append_length,
    show (encOpenXYZBits x).length+slots.length=(encOpenXYZBits x++slots).length by simp]
  rw [← List.append_assoc,List.drop_append_length]
  have hl : fractions.length≤l := hf.le
  rw [List.take_of_length_le hl]

theorem selectorRow_unique {l : ℕ} {rs : List ℚ} {slot i j : ℕ} {u : ℚ}
    (hu : 0≤u) (hi : selectorRow l rs slot u i=true) (hj : selectorRow l rs slot u j=true) :
    i=j := by
  unfold selectorRow at hi hj
  dsimp only at hi hj
  by_cases hilo : i/2<3*l <;> by_cases hjlo : j/2<3*l <;>
    simp only [hilo,hjlo,ite_true,ite_false,Bool.and_eq_true_iff,beq_iff_eq,
      decide_eq_true_eq] at hi hj
  all_goals
    rcases hi with ⟨⟨hI,hVi⟩,hSi⟩
    rcases hj with ⟨⟨hJ,hVj⟩,hSj⟩
    first
    | exfalso; omega
    | have hAddr : i/2=j/2 := by omega
      rw [hI] at hSi
      rw [hJ] at hSj
      by_cases he : i%2=0 <;> by_cases hf : j%2=0 <;>
        simp only [selectorSide,he,hf,bne_iff_ne,ne_eq,not_true_eq_false,not_false_eq_true,
          decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,decide_eq_true_eq] at hSi hSj
      · omega
      · linarith
      · linarith
      · omega

theorem xyzRuntimeSelector_unique (p : ℕ × List Bool) {i j : ℕ}
    (hi : (xyzRuntimeSelector p).getD i false=true) (hj : (xyzRuntimeSelector p).getD j false=true) :
    i=j := by
  have hI : i<(xyzRuntimeSelector p).length := by
    by_contra hn
    rw [List.getD_eq_default _ _ (by omega)] at hi
    contradiction
  have hJ : j<(xyzRuntimeSelector p).length := by
    by_contra hn
    rw [List.getD_eq_default _ _ (by omega)] at hj
    contradiction
  rw [List.getD_eq_getElem _ _ hI] at hi
  rw [List.getD_eq_getElem _ _ hJ] at hj
  have hBit (k : ℕ) (hk : k<(xyzRuntimeSelector p).length) :
      (xyzRuntimeSelector p)[k] = selectorRow p.1 (xyzRuntimeValues (p.2.take p.1))
        (ofBits ((p.2.drop p.1).take (xyzSelectorBits p.1)))
        ((ofBits ((p.2.drop (p.1+xyzSelectorBits p.1)).take p.1) : ℚ)/(2 : ℚ)^p.1) k := by
    simp [xyzRuntimeSelector]
  exact selectorRow_unique (by positivity) ((hBit i hI).symm ▸ hi) ((hBit j hJ).symm ▸ hj)

/-- In the fixed register layout, a bond flag uses the original exchange
record for that site and axis. -/
theorem selectorRow_bond {n l : ℕ} (H : RationalXYZChain n) (hn : 0<n) (hl : n≤l)
    (a b : ℚ) (slot : ℕ) (u : ℚ) (i : Fin (n-1)) (axis : PauliAxis) (negative : Bool) :
    let k := 3*i.val+(axisNumber axis).val
    selectorRow l (xyzValues H a b) slot u (2*k+negative.toNat) =
      ((k+1 == slot) && selectorSide negative (H.exchange i axis) u) := by
  intro k
  have hi := i.isLt
  have hAxis := (axisNumber axis).isLt
  have hK : k<3*(n-1) := by dsimp only [k]; omega
  have hL : k<3*l := by omega
  have hAddr : (2*k+negative.toNat)/2=k := by cases negative <;> simp <;> omega
  have hNeg : ((2*k+negative.toNat)%2 != 0)=negative := by
    cases negative <;> simp [Nat.add_mod] <;> omega
  have hCoef : (xyzValues H a b).getD (k+1) 0=H.exchange i axis := by
    rw [show k+1=1+3*i.val+(axisNumber axis).val by dsimp only [k]; omega]
    exact xyzValues_exchange_at H a b i axis
  unfold selectorRow
  dsimp only
  have hSites : (xyzValues H a b).length/6=n := by rw [xyzValues_length H hn]; omega
  rw [hAddr,hNeg]
  simp only [hSites,hL,ite_true,hK,decide_true,Bool.and_true,hCoef]

/-- In the fixed register layout, a field flag uses its original record after
the instance's exchange coefficients. -/
theorem selectorRow_field {n l : ℕ} (H : RationalXYZChain n) (hn : 0<n) (hl : n≤l)
    (a b : ℚ) (slot : ℕ) (u : ℚ) (i : Fin n) (axis : PauliAxis) (negative : Bool) :
    let k := 3*i.val+(axisNumber axis).val
    selectorRow l (xyzValues H a b) slot u (2*(3*l+k)+negative.toNat) =
      ((1+3*(n-1)+k == slot) && selectorSide negative (H.field i axis) u) := by
  intro k
  have hi := i.isLt
  have hAxis := (axisNumber axis).isLt
  have hK : k<3*n := by dsimp only [k]; omega
  have hAddr : (2*(3*l+k)+negative.toNat)/2=3*l+k := by cases negative <;> simp <;> omega
  have hNeg : ((2*(3*l+k)+negative.toNat)%2 != 0)=negative := by
    cases negative <;> simp [Nat.add_mod] <;> omega
  have hCoef : (xyzValues H a b).getD (1+3*(n-1)+k) 0=H.field i axis := by
    rw [show 1+3*(n-1)+k=1+3*(n-1)+3*i.val+(axisNumber axis).val by dsimp only [k]; omega]
    exact xyzValues_field_at H a b i axis
  unfold selectorRow
  dsimp only
  have hSites : (xyzValues H a b).length/6=n := by rw [xyzValues_length H hn]; omega
  have hPad : ¬3*l+k<3*l := by omega
  have hSub : 3*l+k-3*l=k := by omega
  rw [hAddr,hNeg]
  simp only [hSites,hPad,ite_false,hSub,hK,decide_true,Bool.and_true,hCoef]

private theorem thresholds_at_end {n : ℕ} (H : RationalXYZChain n) (a b : ℚ) :
    let rs := xyzValues H a b
    rs.getD (rs.length-2) 0=a ∧ rs.getD (rs.length-1) 0=b := by
  have h (qs : List ℚ) : (qs++[a,b]).getD ((qs++[a,b]).length-2) 0=a ∧
      (qs++[a,b]).getD ((qs++[a,b]).length-1) 0=b := by
    simp only [List.length_append,List.length_cons,List.length_nil]
    rw [List.getD_append_right _ _ _ _ (by omega),List.getD_append_right _ _ _ _ (by omega)]
    rw [show qs.length+2-2-qs.length=0 by omega,show qs.length+2-1-qs.length=1 by omega]
    exact ⟨rfl,rfl⟩
  simp only [xyzValues,← List.cons_append]
  exact h _

/-- In the counter, the threshold of the promised input is compared to the
number of measured successes supplied by the trial readout wires. -/
theorem xyzRuntimeCounter_exact {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) (outcomes : List Bool)
    (ho : outcomes.length=openXYZRoundsForLength (encOpenXYZBits x).length) :
    let l := (encOpenXYZBits x).length
    let T := dyadicVerifierThreshold (openXYZRoundsForLength l) (xyzSlotNormalization l) a b
    xyzRuntimeCounter (l,encOpenXYZBits x++outcomes) = [decide (T≤outcomes.count true)] := by
  intro l T
  unfold xyzRuntimeCounter
  dsimp only
  rw [List.take_append_length,List.drop_append_length,xyzRuntimeValues_exact,h.2.1,List.take_of_length_le ho.le]
  have ⟨ha,hb⟩ := thresholds_at_end H a b
  unfold xyzRuntimeThreshold T dyadicVerifierThreshold
  rw [ha,hb]
  simp only [Nat.ceil_le]

end QMA1D.PromiseStatement
