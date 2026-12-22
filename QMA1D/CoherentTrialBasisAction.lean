import QMA1D.CoherentTrialDispatch
import QMA1D.XYZLocalReadoutAction

/-! Identify the basis changes and output qubit of the compiled Pauli branch. -/

namespace QMA1D

open Matrix

def trialBasisRow (zs : List ℤ) {n : ℕ} (h : Fin (trialSelectorWidth zs) → Bool)
    (x : SpinConfig 2 n) (b : Bool) : Fin (trialWidth zs n) → Bool :=
  (trialWireSplit zs n).symm (h,Fin.addCases (fun i => finTwoEquiv (x i)) (fun _ => b))

theorem trialBasisRow_data (zs : List ℤ) {n : ℕ} (h : Fin (trialSelectorWidth zs) → Bool)
    (x : SpinConfig 2 n) (b : Bool) (i : Fin n) : trialBasisRow zs h x b (trialData zs i)=finTwoEquiv (x i) := by
  simp [trialBasisRow,trialWireSplit,pairCircuitRegisterSplit,trialData]

theorem trialBasisRow_out (zs : List ℤ) {n : ℕ} (h : Fin (trialSelectorWidth zs) → Bool)
    (x : SpinConfig 2 n) (b : Bool) : trialBasisRow zs h x b (trialOutput zs n)=b := by
  change Fin.addCases (motive := fun _ => Bool) h _ (Fin.natAdd _ (Fin.last n))=b
  simp only [Fin.addCases_right,show Fin.last n=Fin.natAdd n (0 : Fin 1) from rfl]

private theorem trialBasisRow_updateData (zs : List ℤ) {n : ℕ} (h : Fin (trialSelectorWidth zs) → Bool)
    (x : SpinConfig 2 n) (b : Bool) (i : Fin n) (c : Bool) :
    Function.update (trialBasisRow zs h x b) (trialData zs i) c=
      trialBasisRow zs h (Function.update x i (finTwoEquiv.symm c)) b := by
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro j
    have hj : Fin.castAdd (n+1) j≠trialData zs i := by
      intro he
      have hh := congrArg (fun q : Fin (trialWidth zs n) => q.val) he
      change j.val=trialSelectorWidth zs+i.val at hh
      have h := j.isLt
      omega
    rw [Function.update_of_ne hj]
    simp [trialBasisRow,trialWireSplit,pairCircuitRegisterSplit]
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro l
      change Function.update (trialBasisRow zs h x b) (trialData zs i) c (trialData zs l)=
        trialBasisRow zs h (Function.update x i (finTwoEquiv.symm c)) b (trialData zs l)
      by_cases hl : l=i
      · subst l
        simp only [Function.update_self,trialBasisRow_data,Equiv.apply_symm_apply]
      · have he : trialData zs l≠trialData zs i := by
          intro hh
          have ht := congrArg (fun q : Fin (trialWidth zs n) => q.val) hh
          exact hl (Fin.ext (Nat.add_left_cancel ht))
        rw [Function.update_of_ne he,trialBasisRow_data,trialBasisRow_data,Function.update_of_ne hl]
    · intro l
      have h0 : l=0 := Subsingleton.elim _ _
      subst l
      change Function.update (trialBasisRow zs h x b) (trialData zs i) c (trialOutput zs n)=
        trialBasisRow zs h (Function.update x i (finTwoEquiv.symm c)) b (trialOutput zs n)
      rw [Function.update_of_ne (by
        intro he
        have hh := congrArg (fun q : Fin (trialWidth zs n) => q.val) he
        change trialSelectorWidth zs+n=trialSelectorWidth zs+i.val at hh
        exact i.isLt.ne (Nat.add_left_cancel hh.symm)),trialBasisRow_out,trialBasisRow_out]

theorem trialBasisRow_updateOut (zs : List ℤ) {n : ℕ} (h : Fin (trialSelectorWidth zs) → Bool)
    (x : SpinConfig 2 n) (b c : Bool) :
    Function.update (trialBasisRow zs h x b) (trialOutput zs n) c=trialBasisRow zs h x c := by
  funext k
  refine Fin.addCases ?_ ?_ k
  · intro j
    rw [Function.update_of_ne (by
      intro he
      have hh := congrArg (fun q : Fin (trialWidth zs n) => q.val) he
      change j.val=trialSelectorWidth zs+n at hh
      have h := j.isLt
      omega)]
    simp [trialBasisRow,trialWireSplit,pairCircuitRegisterSplit]
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro i
      change Function.update (trialBasisRow zs h x b) (trialOutput zs n) c (trialData zs i)=
        trialBasisRow zs h x c (trialData zs i)
      rw [Function.update_of_ne (by
        intro he
        have hh := congrArg (fun q : Fin (trialWidth zs n) => q.val) he
        change trialSelectorWidth zs+i.val=trialSelectorWidth zs+n at hh
        exact i.isLt.ne (Nat.add_left_cancel hh)),trialBasisRow_data,trialBasisRow_data]
    · intro i
      have h0 : i=0 := Subsingleton.elim _ _
      subst i
      change Function.update (trialBasisRow zs h x b) (trialOutput zs n) c (trialOutput zs n)=
        trialBasisRow zs h x c (trialOutput zs n)
      rw [Function.update_self,trialBasisRow_out]

private def trialBasisInstruction (zs : List ℤ) {n : ℕ} (flag : Fin (zs.length+1))
    (g : Fin n × CircuitSingleGate) : CircuitPairInstruction (trialWidth zs n) :=
  ⟨trialData zs g.1,trialFlagGlobal zs n flag,trialData_ne_flag zs g.1 flag,.left g.2⟩

private theorem trialBasisInstruction_action (zs : List ℤ) {n : ℕ} (flag : Fin (zs.length+1))
    (g : Fin n × CircuitSingleGate) (X : (Fin (trialWidth zs n) → Bool) → ℂ)
    (h : Fin (trialSelectorWidth zs) → Bool) (x : SpinConfig 2 n) (b : Bool) :
    (circuitPairTransform (trialBasisInstruction zs flag g) *ᵥ X) (trialBasisRow zs h x b) =
      (xyzSingleReadoutGate g *ᵥ fun y => X (trialBasisRow zs h y b)) x := by
  obtain ⟨i,g⟩ := g
  have he := wirePairMatrix_left_mulVec (circuitSingleGate g) (trialData zs i) (trialFlagGlobal zs n flag)
    (trialData_ne_flag zs i flag) X (trialBasisRow zs h x b)
  change (circuitPairTransform (trialBasisInstruction zs flag (i,g)) *ᵥ X) (trialBasisRow zs h x b)=_ at he
  rw [he,xyzSingleReadoutGate_action,Fin.sum_univ_two,trialBasisRow_updateData,trialBasisRow_updateData,trialBasisRow_data]
  have hx : (⟨(finTwoEquiv (x i)).toNat,by cases finTwoEquiv (x i) <;> decide⟩ : Fin 2)=x i := by
    generalize x i = q
    fin_cases q <;> rfl
  simp only [hx]
  rfl

private theorem xyzSingleReadoutCircuit_cons {n : ℕ} (a : Fin n × CircuitSingleGate)
    (gs : List (Fin n × CircuitSingleGate)) :
    xyzSingleReadoutCircuit (a::gs)=xyzSingleReadoutCircuit gs*xyzSingleReadoutGate a := by
  have h (V : Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ) :
      gs.foldl (fun V g => xyzSingleReadoutGate g*V) V = xyzSingleReadoutCircuit gs*V := by
    induction gs generalizing V with
    | nil => simp [xyzSingleReadoutCircuit]
    | cons g gs ih =>
      unfold xyzSingleReadoutCircuit
      simp only [List.foldl_cons,ih,Matrix.mul_one,Matrix.mul_assoc]
  simpa only [xyzSingleReadoutCircuit,List.foldl_cons,Matrix.mul_one] using h (xyzSingleReadoutGate a)

private theorem trialBasisInstructions_action (zs : List ℤ) {n : ℕ} (flag : Fin (zs.length+1))
    (gs : List (Fin n × CircuitSingleGate)) (X : (Fin (trialWidth zs n) → Bool) → ℂ)
    (h : Fin (trialSelectorWidth zs) → Bool) (x : SpinConfig 2 n) (b : Bool) :
    pairCircuitVector (gs.map (trialBasisInstruction zs flag)) X (trialBasisRow zs h x b) =
      (xyzSingleReadoutCircuit gs *ᵥ fun y => X (trialBasisRow zs h y b)) x := by
  induction gs generalizing X with
  | nil => simp [pairCircuitVector,xyzSingleReadoutCircuit]
  | cons g gs ih =>
    change pairCircuitVector (gs.map (trialBasisInstruction zs flag))
      (circuitPairTransform (trialBasisInstruction zs flag g) *ᵥ X) (trialBasisRow zs h x b)=_
    rw [ih,xyzSingleReadoutCircuit_cons,← Matrix.mulVec_mulVec]
    simp only [trialBasisInstruction_action]

theorem trialBranch_activeAmplitude (zs : List ℤ) {n : ℕ} (term : Fin zs.length → XYZPauliTerm n) (i : Fin zs.length)
    (X : (Fin (trialWidth zs n) → Bool) → ℂ) (h : Fin (trialSelectorWidth zs) → Bool)
    (x : SpinConfig 2 n) (b : Bool) :
    let neg := decide (zs[i.val]<0)
    let o := xor neg (xyzTermReadoutParity (term i) x)
    (trialBranch zs term i).activeAmplitude X (trialBasisRow zs h x b) =
      (xyzSingleReadoutCircuit (xyzTermReadoutGates (term i)) *ᵥ
        fun y => X (trialBasisRow zs h y (xor o b))) x := by
  intro neg o
  have hp := coherentXYZBranch_parity (trialData zs) (trialFlagGlobal zs n (Fin.castSucc i)) (trialOutput zs n)
    (trialFlagGlobal_ne_output zs n (Fin.castSucc i)) (fun j => trialData_ne_flag zs j _) (trialData_ne_output zs)
    (term i) neg (trialBasisRow zs h x b)
  have he : (fun j => (⟨(trialBasisRow zs h x b (trialData zs j)).toNat,by cases trialBasisRow zs h x b (trialData zs j) <;> decide⟩ : Fin 2))=x := by
    funext j
    apply Fin.ext
    rw [trialBasisRow_data]
    generalize x j = q
    fin_cases q <;> rfl
  change xor neg (pauliWordParity (trialBasisRow zs h x b) (trialBranch zs term i).sites)=_ at hp
  have ho : xor neg (pauliWordParity (trialBasisRow zs h x b) (trialBranch zs term i).sites)=o := by
    exact hp.trans (by rw [he,← xyzTermReadoutAccepts_exact])
  have hG :
      ((trialBranch zs term i).sites.flatMap ControlledPauliSite.uncontrolled)=
        (xyzTermReadoutGates (term i)).map (trialBasisInstruction zs (Fin.castSucc i)) := by
    simp only [trialBranch,coherentXYZBranch,coherentXYZSites,xyzTermReadoutGates,List.flatMap_map,List.map_flatMap]
    apply List.flatMap_congr
    rintro ⟨q,a⟩ _
    cases a <;> rfl
  unfold CoherentPauliBranch.activeAmplitude
  change pairCircuitVector _ X (Function.update (trialBasisRow zs h x b) (trialOutput zs n)
    (xor (xor neg (pauliWordParity (trialBasisRow zs h x b) (trialBranch zs term i).sites))
      (trialBasisRow zs h x b (trialOutput zs n))))=_
  rw [ho,trialBasisRow_out,trialBasisRow_updateOut,hG,trialBasisInstructions_action]

end QMA1D
