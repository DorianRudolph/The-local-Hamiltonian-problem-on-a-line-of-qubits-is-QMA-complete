import QMA1D.BinaryCircuitRouting
import QMA1D.TuringMachineIteration
import QMA1D.TuringMachineTaggedMap
import QMA1D.TuringMachineMapRows

/-! Unary wire-address tapes for the arbitrary-wire to adjacent-wire router. -/

namespace QMA1D

open Turing

private instance : Fintype CircuitAdjacentGate :=
  ⟨{.left .hadamard,.left .phase,.left .phaseInv,.right .hadamard,.right .phase,.right .phaseInv,
    .cnot,.swap},by intro g; rcases g with g|g|_|_ <;> (try cases g) <;> decide⟩

abbrev AdjacentGateLetter := Unit ⊕ CircuitAdjacentGate

def adjacentGateWord (i : ℕ) (g : CircuitAdjacentGate) : List AdjacentGateLetter :=
  List.replicate i (.inl ())++[.inr g]

def adjacentCircuitWord {w : ℕ} (g : FiniteAdjacentCircuit w) : List AdjacentGateLetter :=
  g.flatMap (fun a => adjacentGateWord a.1.val a.2)

private abbrev RouteLetter := Unit ⊕ AdjacentGateLetter
private abbrev RouteState := ℕ × List AdjacentGateLetter

private def routeStateWord (p : RouteState) : List RouteLetter :=
  List.replicate p.1 (.inl ())++p.2.map Sum.inr

private def routeStep (p : RouteState) : RouteState :=
  let k := p.1+1
  let gate := adjacentGateWord k .swap
  (k,gate++p.2++gate)

private def counterOnly : RouteLetter → Option RouteLetter
  | .inl _ => some (.inl ())
  | .inr _ => none

private def counterAsAddress : RouteLetter → Option RouteLetter
  | .inl _ => some (.inr (.inl ()))
  | .inr _ => none

private def circuitOnly : RouteLetter → Option RouteLetter
  | .inl _ => none
  | .inr a => some (.inr a)

private theorem filter_repeat {A B : Type} (f : A → Option B) (a : A) (n : ℕ) :
    (List.replicate n a).filterMap f =
      match f a with | none => [] | some b => List.replicate n b := by
  induction n with
  | zero => cases f a <;> rfl
  | succ n ih => cases h : f a <;> simp [List.replicate_succ, ih, h]

private noncomputable def wordConcat_polytime {A B : Type} [Fintype A] [Fintype B]
    {f g : List A → List B}
    (F : TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) f)
    (G : TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) g)
    (a : A) (b : B) :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) (fun xs => f xs++g xs) := by
  let L := machineFanout_polytime F G a b b
  let R := wordFilterMap_polytime (fun x : B ⊕ B => some (Sum.elim id id x)) b
  let C := machineComposition_polytime L R (.inl b)
  refine {tm:=C.tm,inputAlphabet:=C.inputAlphabet,outputAlphabet:=C.outputAlphabet,time:=C.time,outputsFun:=?_}
  intro xs
  simpa only [Function.comp_def,List.filterMap_append,List.filterMap_map,Sum.elim_inl,Sum.elim_inr,
    id,List.filterMap_some] using C.outputsFun xs

private noncomputable def routeStep_polytime :
    TM2ComputableInPolyTime routeStateWord routeStateWord routeStep := by
  let blank : RouteLetter := .inl ()
  let digit : RouteLetter := .inr (.inl ())
  let swap : RouteLetter := .inr (.inr .swap)
  let A := machineComposition_polytime (wordFilterMap_polytime counterOnly blank)
    (wordAppendOne_polytime blank) blank
  let S := machineComposition_polytime (wordFilterMap_polytime counterAsAddress digit)
    (machineComposition_polytime (wordAppendOne_polytime digit) (wordAppendOne_polytime swap) digit) digit
  let B := wordFilterMap_polytime circuitOnly blank
  let C := wordConcat_polytime A (wordConcat_polytime S (wordConcat_polytime B S blank blank) blank blank) blank blank
  refine {tm:=C.tm,inputAlphabet:=C.inputAlphabet,outputAlphabet:=C.outputAlphabet,time:=C.time,outputsFun:=?_}
  intro p
  have he : (routeStateWord p).filterMap counterOnly++[blank] =
      List.replicate (p.1+1) (.inl ()) := by
    simp [routeStateWord,filter_repeat,counterOnly,Function.comp_def,List.replicate_succ',blank]
  have hs : ((routeStateWord p).filterMap counterAsAddress++[digit])++[swap] =
      (adjacentGateWord (p.1+1) .swap).map Sum.inr := by
    simp [routeStateWord,filter_repeat,counterAsAddress,Function.comp_def,List.replicate_succ',
      adjacentGateWord,digit,swap,List.append_assoc]
  have hb : (routeStateWord p).filterMap circuitOnly=p.2.map Sum.inr := by
    simp [routeStateWord,filter_repeat,circuitOnly,Function.comp_def]
  have h := C.outputsFun (routeStateWord p)
  change TM2OutputsInTime C.tm _ (some (((_++[blank])++
    (((_++[digit])++[swap])++(_++((_++[digit])++[swap])))).map _)) _ at h
  simp only [he,hs,hb] at h
  simpa only [routeStateWord,routeStep,List.map_append,List.append_assoc] using h

private theorem routeStateStep_length (p : RouteState) :
    (routeStateWord (routeStep p)).length=(routeStateWord p).length+2*p.1+5 := by
  simp [routeStateWord,routeStep,adjacentGateWord]
  omega

private theorem routeIter_index (x : RouteState) (t : ℕ) : ((routeStep^[t]) x).1=x.1+t := by
  induction t with
  | zero => simp
  | succ t ih => rw [Function.iterate_succ_apply',routeStep,ih]; rfl

private theorem routeIter_length (x : RouteState) (t : ℕ) :
    (routeStateWord ((routeStep^[t]) x)).length≤(routeStateWord x).length+t*(2*(x.1+t)+5) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply',routeStateStep_length,routeIter_index,Nat.succ_mul]
    have hm : t*(2*(x.1+t)+5)≤t*(2*(x.1+(t+1))+5) := Nat.mul_le_mul_left _ (by omega)
    have he : (t+1)*(2*(x.1+(t+1))+5)=t*(2*(x.1+(t+1))+5)+(2*(x.1+(t+1))+5) := Nat.succ_mul ..
    omega

private structure RouteInterval where
  gate : CircuitAdjacentGate
  start : ℕ
  distance : ℕ

private def routeInitial (p : RouteInterval) : RouteState :=
  (p.start,adjacentGateWord p.start p.gate)

private def routeIntervalWord (p : RouteInterval) : List (Option RouteLetter) :=
  List.replicate p.distance none++(routeStateWord (routeInitial p)).map some

private noncomputable def routeIntervalMachine :
    TM2ComputableInPolyTime routeIntervalWord (fun x : List AdjacentGateLetter => x)
      (fun p => ((routeStep^[p.distance]) (routeInitial p)).2) := by
  let width : Polynomial ℕ := 8*(Polynomial.X+1)^2
  have hw (p : RouteInterval) (j : ℕ) (hj : j≤p.distance) :
      (routeStateWord ((routeStep^[j]) (routeInitial p))).length≤
        width.eval (p.distance+(routeStateWord (routeInitial p)).length) := by
    let L := p.distance+(routeStateWord (routeInitial p)).length
    have hL : p.start+p.distance≤L := by simp [L,routeInitial,routeStateWord,adjacentGateWord]; omega
    have hM : j*(2*(p.start+j)+5)≤L*(2*L+5) := Nat.mul_le_mul (by omega) (by omega)
    refine (routeIter_length (routeInitial p) j).trans ?_
    simp only [width,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one]
    change (routeStateWord (routeInitial p)).length+j*(2*(p.start+j)+5)≤8*(L+1)^2
    have hh : (routeStateWord (routeInitial p)).length≤L := Nat.le_add_left _ _
    nlinarith
  let M := machineEncodedIteration_polytime routeStep_polytime (.inl ()) RouteInterval.distance routeInitial width hw
  let F := wordFilterMap_polytime (Sum.elim (fun _ : Unit => none) some) (.inl () : AdjacentGateLetter)
  let B : TM2ComputableInPolyTime routeStateWord (fun x : List AdjacentGateLetter => x) Prod.snd := by
    refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
    intro s
    have hp : (routeStateWord s).filterMap (Sum.elim (fun _ : Unit => none) some)=s.2 := by
      simp [routeStateWord,filter_repeat,Function.comp_def]
    simpa only [id,hp] using F.outputsFun (routeStateWord s)
  let G := machineComposition_polytime M B (.inl ())
  exact G

private theorem routeInterval_exact {w : ℕ} (p : RouteInterval) (h : p.start+1+p.distance<w) :
    ((routeStep^[p.distance]) (routeInitial p)).2=
      adjacentCircuitWord (routeCircuitPairAux p.gate p.start p.distance h) := by
  rcases p with ⟨g,i,d⟩
  induction d with
  | zero => simp [routeInitial,routeCircuitPairAux,adjacentCircuitWord]
  | succ d ih =>
    have hd : i+1+d<w := by change i+1+(d+1)<w at h; omega
    change ((routeStep^[d+1]) (routeInitial ⟨g,i,d⟩)).2=_
    rw [Function.iterate_succ_apply']
    have he := ih hd
    change ((routeStep^[d]) (i,adjacentGateWord i g)).2 =
      adjacentCircuitWord (routeCircuitPairAux g i d hd) at he
    simp only [routeStep,routeIter_index,routeInitial,he,routeCircuitPairAux,adjacentCircuitWord,
      List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,List.append_assoc]
    rw [show i+d+1=i+1+d by omega]

private def instructionIntervals {w : ℕ} (a : CircuitPairInstruction w) : List RouteInterval :=
  if a.left<a.right then
    [⟨a.gate,a.left.val,a.right.val-a.left.val-1⟩]
  else
    let s : RouteInterval := ⟨.swap,a.right.val,a.left.val-a.right.val-1⟩
    [s,⟨a.gate,s.start,s.distance⟩,s]

private def intervalOutput (p : RouteInterval) : List AdjacentGateLetter :=
  ((routeStep^[p.distance]) (routeInitial p)).2

private theorem instructionIntervals_exact {w : ℕ} (a : CircuitPairInstruction w) :
    (instructionIntervals a).flatMap intervalOutput=adjacentCircuitWord a.route := by
  unfold instructionIntervals CircuitPairInstruction.route
  split_ifs with h
  · have hh : a.left.val<a.right.val := h
    have hj := a.right.isLt
    simpa [intervalOutput,routeCircuitPair] using
      routeInterval_exact ⟨a.gate,a.left.val,a.right.val-a.left.val-1⟩ (w := w) (by dsimp only; omega)
  · have hhFin : a.right<a.left := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm a.distinct)
    have hh : a.right.val<a.left.val := hhFin
    have hj := a.left.isLt
    have hS := routeInterval_exact ⟨.swap,a.right.val,a.left.val-a.right.val-1⟩ (w := w) (by dsimp only; omega)
    have hG := routeInterval_exact ⟨a.gate,a.right.val,a.left.val-a.right.val-1⟩ (w := w) (by dsimp only; omega)
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,intervalOutput,hS,hG,routeCircuitPair,
      adjacentCircuitWord,List.flatMap_append,List.append_assoc]

def routeCircuitIntervalEncoding {w : ℕ} (g : List (CircuitPairInstruction w)) :
    List (Option (Option RouteLetter)) :=
  encodedRows routeIntervalWord (g.flatMap instructionIntervals)

/-- The interval records contain a gate, a unary start address and a unary
distance. The machine generates the adjacent gates for the whole circuit. -/
private noncomputable def routeCircuitIntervalsUniform_polytime :
    TM2ComputableInPolyTime (fun g : Σ w, List (CircuitPairInstruction w) => routeCircuitIntervalEncoding g.2)
      (fun g : Σ w, FiniteAdjacentCircuit w => adjacentCircuitWord g.2)
      (fun g => ⟨g.1,(routeCircuitWithWork g.2).1⟩) := by
  let M := machineMapRows_polytime routeIntervalMachine none
  let F := wordFilterMap_polytime (id : Option AdjacentGateLetter → _) (.inl () : AdjacentGateLetter)
  have hf (xs : List (List AdjacentGateLetter)) :
      (encodedRows id xs).filterMap id=xs.flatten := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change ((x.map some++[none])++encodedRows id xs).filterMap id=x++xs.flatten
      rw [List.filterMap_append,ih]
      simp
  let B : TM2ComputableInPolyTime (encodedRows (id : List AdjacentGateLetter → _))
      (fun x : List AdjacentGateLetter => x) List.flatten := by
    refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
    intro xs
    have h := F.outputsFun (encodedRows id xs)
    rw [hf] at h
    exact h
  let G := machineComposition_polytime M B none
  have he {w : ℕ} (g : List (CircuitPairInstruction w)) :
      (g.flatMap instructionIntervals).flatMap intervalOutput=adjacentCircuitWord (routeCircuitWithWork g).1 := by
    rw [(routeCircuitWithWork_spec g).1,routeCircuit,adjacentCircuitWord,List.flatMap_assoc,List.flatMap_assoc]
    congr 1
    funext a
    exact instructionIntervals_exact a
  refine {tm:=G.tm,inputAlphabet:=G.inputAlphabet,outputAlphabet:=G.outputAlphabet,time:=G.time,outputsFun:=?_}
  rintro ⟨w,g⟩
  have h := G.outputsFun (g.flatMap instructionIntervals)
  change TM2OutputsInTime G.tm _ (some
    (((g.flatMap instructionIntervals).flatMap intervalOutput).map G.outputAlphabet.invFun)) _ at h
  rw [he] at h
  exact h

noncomputable def routeCircuitIntervals_polytime (w : ℕ) :
    TM2ComputableInPolyTime (routeCircuitIntervalEncoding (w := w)) adjacentCircuitWord
      (fun g => (routeCircuitWithWork g).1) := by
  let G := routeCircuitIntervalsUniform_polytime
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro g
  exact G.outputsFun ⟨w,g⟩

/-- A raw pair gate carries its two wire addresses in aligned unary columns,
most significant column first. Each column represents one unit of address. -/
abbrev CircuitPairLetter := (Bool × Bool) ⊕ CircuitAdjacentGate

def circuitPairWord {w : ℕ} (a : CircuitPairInstruction w) : List CircuitPairLetter :=
  (zipWithDefaults false false (List.replicate a.left.val true)
    (List.replicate a.right.val true)).reverse.map Sum.inl++[.inr a.gate]

private def pairPattern (backward : Bool) (i d : ℕ) (g : CircuitAdjacentGate) : List CircuitPairLetter :=
  List.replicate (d+1) (.inl (backward,!backward))++
    List.replicate i (.inl (true,true))++[.inr g]

private theorem pairColumns_left (i d : ℕ) :
    zipWithDefaults false false (List.replicate (i+d) true) (List.replicate i true) =
      List.replicate i (true,true)++List.replicate d (true,false) := by
  induction i with
  | zero =>
    induction d with
    | zero => rfl
    | succ d ih => simp [List.replicate_succ,zipWithDefaults]
  | succ i ih =>
    rw [show i+1+d=i+d+1 by omega,List.replicate_succ,List.replicate_succ,zipWithDefaults,ih,
      List.replicate_succ,List.cons_append]

private theorem pairColumns_right (i d : ℕ) :
    zipWithDefaults false false (List.replicate i true) (List.replicate (i+d) true) =
      List.replicate i (true,true)++List.replicate d (false,true) := by
  induction i with
  | zero => simp [zipWithDefaults]
  | succ i ih =>
    rw [show i+1+d=i+d+1 by omega,List.replicate_succ,List.replicate_succ,zipWithDefaults,ih,
      List.replicate_succ,List.cons_append]

private theorem circuitPairWord_forward {w : ℕ} (a : CircuitPairInstruction w) (h : a.left<a.right) :
    circuitPairWord a=pairPattern false a.left.val (a.right.val-a.left.val-1) a.gate := by
  have hh : a.left.val<a.right.val := h
  have he : a.left.val+(a.right.val-a.left.val-1+1)=a.right.val := by omega
  unfold circuitPairWord
  conv_lhs => arg 1; arg 2; arg 1; arg 4; rw [← he]
  rw [pairColumns_right]
  simp [pairPattern,List.reverse_append,List.map_append,List.append_assoc]

private theorem circuitPairWord_backward {w : ℕ} (a : CircuitPairInstruction w) (h : a.right<a.left) :
    circuitPairWord a=pairPattern true a.right.val (a.left.val-a.right.val-1) a.gate := by
  have hh : a.right.val<a.left.val := h
  have he : a.right.val+(a.left.val-a.right.val-1+1)=a.left.val := by omega
  unfold circuitPairWord
  conv_lhs => arg 1; arg 2; arg 1; arg 3; rw [← he]
  rw [pairColumns_left]
  simp [pairPattern,List.reverse_append,List.map_append,List.append_assoc]

/-- The tape row written from the wire addresses before assigning a circuit width. -/
def circuitPairAddressWord (left right : ℕ) (g : CircuitAdjacentGate) : List CircuitPairLetter :=
  List.replicate (left-right) (.inl (true,false)) ++
  List.replicate (right-left) (.inl (false,true)) ++
  List.replicate (min left right) (.inl (true,true)) ++ [.inr g]

theorem circuitPairAddressWord_exact {w : ℕ} (a : CircuitPairInstruction w) :
    circuitPairAddressWord a.left.val a.right.val a.gate = circuitPairWord a := by
  by_cases h : a.left<a.right
  · have h' : a.left.val<a.right.val := h
    rw [circuitPairWord_forward a h]
    simp [circuitPairAddressWord,pairPattern,Nat.sub_eq_zero_of_le h'.le,min_eq_left h'.le,
      show a.right.val-a.left.val-1+1=a.right.val-a.left.val by omega,List.append_assoc]
  · have h' : a.right<a.left := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm a.distinct)
    have hv : a.right.val<a.left.val := h'
    rw [circuitPairWord_backward a h']
    simp [circuitPairAddressWord,pairPattern,Nat.sub_eq_zero_of_le hv.le,min_eq_right hv.le,
      show a.left.val-a.right.val-1+1=a.left.val-a.right.val by omega,List.append_assoc]

private abbrev IntervalRecordLetter := Option (Option RouteLetter)

private def intervalFuelStep (seen : Bool) (a : CircuitPairLetter) : Bool × Option IntervalRecordLetter :=
  match a with
  | .inl (l,r) => if l != r then (true,if seen then some (some none) else none) else (seen,none)
  | .inr _ => (seen,none)

private def intervalFuelWord (xs : List CircuitPairLetter) : List IntervalRecordLetter :=
  columnScan intervalFuelStep (fun _ => []) false xs

private noncomputable def intervalFuelWord_polytime :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) intervalFuelWord := by
  let F := columnScanOptional_polytime false intervalFuelStep (fun _ => none) (none : IntervalRecordLetter)
  let G := machineComposition_polytime F (wordReverse_polytime (none : IntervalRecordLetter)) none
  refine {tm:=G.tm,inputAlphabet:=G.inputAlphabet,outputAlphabet:=G.outputAlphabet,time:=G.time,outputsFun:=?_}
  intro xs
  simpa only [intervalFuelWord,Function.comp_def,List.reverse_reverse,Option.toList,id] using G.outputsFun xs

private theorem intervalFuelWord_pattern (b : Bool) (i d : ℕ) (g : CircuitAdjacentGate) :
    intervalFuelWord (pairPattern b i d g)=List.replicate d (some none) := by
  have h (s : Bool) : columnScan intervalFuelStep (fun _ => []) s
      (List.replicate i (Sum.inl (true,true))++[.inr g])=[] := by
    induction i with
    | zero => rfl
    | succ i ih => simpa [List.replicate_succ,List.cons_append,columnScan,intervalFuelStep] using ih
  have ht (t : ℕ) : columnScan intervalFuelStep (fun _ => []) true
      (List.replicate t (Sum.inl (b,!b))++List.replicate i (.inl (true,true))++[.inr g])=
        List.replicate t (some none) := by
    induction t with
    | zero => simpa using h true
    | succ t ih =>
      cases b <;> simpa [List.replicate_succ,List.cons_append,columnScan,intervalFuelStep] using ih
  cases b <;> simpa [intervalFuelWord,pairPattern,List.replicate_succ,List.cons_append,
    columnScan,intervalFuelStep] using ht d

private def intervalShared (k : RouteLetter) : CircuitPairLetter → Option IntervalRecordLetter
  | .inl (true,true) => some (some (some k))
  | _ => none

private def intervalGate (override : Bool) : CircuitPairLetter → Option IntervalRecordLetter
  | .inr g => some (some (some (.inr (.inr (if override then .swap else g)))))
  | _ => none

private def intervalEnd : CircuitPairLetter → Option IntervalRecordLetter
  | .inr _ => some none
  | _ => none

private def oneIntervalRecord (override : Bool) (xs : List CircuitPairLetter) : List IntervalRecordLetter :=
  intervalFuelWord xs++
  xs.filterMap (intervalShared (.inl ()))++
  xs.filterMap (intervalShared (.inr (.inl ())))++
  xs.filterMap (intervalGate override)++
  xs.filterMap intervalEnd

private def pairBlank : CircuitPairLetter := .inl (false,false)

private noncomputable def oneIntervalRecord_polytime (override : Bool) :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) (oneIntervalRecord override) := by
  let A := intervalFuelWord_polytime
  let B := wordFilterMap_polytime (intervalShared (.inl ())) none
  let C := wordFilterMap_polytime (intervalShared (.inr (.inl ()))) none
  let D := wordFilterMap_polytime (intervalGate override) none
  let E := wordFilterMap_polytime intervalEnd none
  exact wordConcat_polytime (wordConcat_polytime (wordConcat_polytime (wordConcat_polytime A B pairBlank none)
    C pairBlank none) D pairBlank none) E pairBlank none

private theorem oneIntervalRecord_pattern (override backward : Bool) (i d : ℕ) (g : CircuitAdjacentGate) :
    oneIntervalRecord override (pairPattern backward i d g)=
      (routeIntervalWord ⟨if override then .swap else g,i,d⟩).map some++[none] := by
  rw [oneIntervalRecord,intervalFuelWord_pattern]
  cases backward <;>
    simp [pairPattern,filter_repeat,intervalShared,intervalGate,intervalEnd,routeIntervalWord,
      routeStateWord,routeInitial,adjacentGateWord,List.filterMap_append,List.map_append,List.append_assoc] <;> rfl

private def swapOnlyStep (state : Option Bool) (a : CircuitPairLetter) :
    Option Bool × Option CircuitPairLetter :=
  let active := state.getD (a == .inl (true,false))
  (some active,if active then some a else none)

private def swapOnlyWord (xs : List CircuitPairLetter) : List CircuitPairLetter :=
  columnScan swapOnlyStep (fun _ => []) none xs

private noncomputable def swapOnlyWord_polytime :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) swapOnlyWord := by
  let F := columnScanOptional_polytime (none : Option Bool) swapOnlyStep (fun _ => none) pairBlank
  let G := machineComposition_polytime F (wordReverse_polytime pairBlank) pairBlank
  refine {tm:=G.tm,inputAlphabet:=G.inputAlphabet,outputAlphabet:=G.outputAlphabet,time:=G.time,outputsFun:=?_}
  intro xs
  simpa only [swapOnlyWord,Function.comp_def,List.reverse_reverse,Option.toList,id] using G.outputsFun xs

private theorem swapOnlyScan (b : Bool) (xs : List CircuitPairLetter) :
    columnScan swapOnlyStep (fun _ => []) (some b) xs=if b then xs else [] := by
  induction xs with
  | nil => cases b <;> rfl
  | cons a xs ih => cases b <;> simp [columnScan,swapOnlyStep,ih]

private theorem swapOnlyWord_pattern (b : Bool) (i d : ℕ) (g : CircuitAdjacentGate) :
    swapOnlyWord (pairPattern b i d g)=if b then pairPattern b i d g else [] := by
  cases b <;> simp [swapOnlyWord,pairPattern,List.replicate_succ,List.cons_append,columnScan,
    swapOnlyStep,swapOnlyScan]

private def pairIntervalsWord (xs : List CircuitPairLetter) : List IntervalRecordLetter :=
  oneIntervalRecord true (swapOnlyWord xs)++oneIntervalRecord false xs++
    oneIntervalRecord true (swapOnlyWord xs)

private noncomputable def pairIntervalsWord_polytime :
    TM2ComputableInPolyTime (fun xs => xs) (fun ys => ys) pairIntervalsWord := by
  let S := machineComposition_polytime swapOnlyWord_polytime (oneIntervalRecord_polytime true) pairBlank
  let R := oneIntervalRecord_polytime false
  exact wordConcat_polytime (wordConcat_polytime S R pairBlank none) S pairBlank none

private theorem pairIntervalsWord_exact {w : ℕ} (a : CircuitPairInstruction w) :
    pairIntervalsWord (circuitPairWord a)=encodedRows routeIntervalWord (instructionIntervals a) := by
  unfold instructionIntervals
  split_ifs with h
  · rw [circuitPairWord_forward a h]
    have hn : oneIntervalRecord true []=[] := rfl
    simp [pairIntervalsWord,swapOnlyWord_pattern,oneIntervalRecord_pattern,encodedRows,hn]
  · have hh : a.right<a.left := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm a.distinct)
    rw [circuitPairWord_backward a hh]
    simp [pairIntervalsWord,swapOnlyWord_pattern,oneIntervalRecord_pattern,encodedRows,List.append_assoc]

def circuitPairTape {w : ℕ} (g : List (CircuitPairInstruction w)) : List (Option CircuitPairLetter) :=
  encodedRows circuitPairWord g

private noncomputable def routeCircuitPreprocess_polytime :
    TM2ComputableInPolyTime (fun g : Σ w, List (CircuitPairInstruction w) => circuitPairTape g.2)
      (fun g => routeCircuitIntervalEncoding g.2) id := by
  let M := machineMapRows_polytime pairIntervalsWord_polytime pairBlank
  let F := wordFilterMap_polytime (id : Option IntervalRecordLetter → _) (none : IntervalRecordLetter)
  have hf (xs : List (List IntervalRecordLetter)) :
      (encodedRows id xs).filterMap id=xs.flatten := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change ((x.map some++[none])++encodedRows id xs).filterMap id=x++xs.flatten
      rw [List.filterMap_append,ih]
      simp
  let B : TM2ComputableInPolyTime (encodedRows (id : List IntervalRecordLetter → _))
      (fun x : List IntervalRecordLetter => x) List.flatten := by
    refine {tm:=F.tm,inputAlphabet:=F.inputAlphabet,outputAlphabet:=F.outputAlphabet,time:=F.time,outputsFun:=?_}
    intro xs
    have h := F.outputsFun (encodedRows id xs)
    rw [hf] at h
    exact h
  let G := machineComposition_polytime M B none
  have he {w : ℕ} (g : List (CircuitPairInstruction w)) :
      ((g.map circuitPairWord).map pairIntervalsWord).flatten=routeCircuitIntervalEncoding g := by
    induction g with
    | nil => rfl
    | cons a g ih =>
      simp only [List.map_cons,List.flatten_cons,pairIntervalsWord_exact,ih,routeCircuitIntervalEncoding,
        List.flatMap_cons,encodedRows,List.flatMap_append]
  refine {tm:=G.tm,inputAlphabet:=G.inputAlphabet,outputAlphabet:=G.outputAlphabet,time:=G.time,outputsFun:=?_}
  rintro ⟨w,g⟩
  have h := G.outputsFun (g.map circuitPairWord)
  have hIn : encodedRows (fun xs => xs) (g.map circuitPairWord)=circuitPairTape g := by
    simp [encodedRows,circuitPairTape,List.flatMap_map]
  change TM2OutputsInTime G.tm _ (some
    (((g.map circuitPairWord).map pairIntervalsWord).flatten.map G.outputAlphabet.invFun)) _ at h
  rw [he,hIn] at h
  exact h

/-- Uniform tape computation of arbitrary-wire routing from paired unary
addresses. It computes the orientation and the swap intervals on tape. -/
noncomputable def routeCircuitUniform_polytime :
    TM2ComputableInPolyTime (fun g : Σ w, List (CircuitPairInstruction w) => circuitPairTape g.2)
      (fun g : Σ w, FiniteAdjacentCircuit w => adjacentCircuitWord g.2)
      (fun g => ⟨g.1,(routeCircuitWithWork g.2).1⟩) :=
  machineComposition_polytime routeCircuitPreprocess_polytime routeCircuitIntervalsUniform_polytime none

noncomputable def routeCircuit_polytime (w : ℕ) :
    TM2ComputableInPolyTime (circuitPairTape (w := w)) adjacentCircuitWord
      (fun g => (routeCircuitWithWork g).1) := by
  let G := routeCircuitUniform_polytime
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro g
  exact G.outputsFun ⟨w,g⟩

end QMA1D
