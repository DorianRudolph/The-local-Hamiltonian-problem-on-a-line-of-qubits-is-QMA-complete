import QMA1D.ReversibleCircuitGates

/-! Controlled Hadamard in the finite verification gate alphabet. -/

namespace QMA1D

open Matrix

noncomputable section

set_option maxHeartbeats 1500000

private def boolBasisIndex (x : Bool) : Fin 2 := ⟨x.toNat,by cases x <;> decide⟩

private def localWireAction {w : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin w)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) : ℂ :=
  let i := boolBasisIndex (z j)
  U i 0*x (Function.update z j false)+U i 1*x (Function.update z j true)

private theorem localWireAction_mul {w : ℕ} (U V : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin w)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    localWireAction U j (localWireAction V j x) z=localWireAction (U*V) j x z := by
  simp only [localWireAction,Matrix.mul_apply,Fin.sum_univ_two,Function.update_self,Function.update_idem]
  have h₀ : boolBasisIndex false=0 := rfl
  have h₁ : boolBasisIndex true=1 := rfl
  rw [h₀,h₁]
  ring

private theorem localWireAction_one {w : ℕ} (j : Fin w) (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    localWireAction 1 j x z=x z := by
  unfold localWireAction
  cases h : z j
  · have hh : Function.update z j false=z := by rw [← h,Function.update_eq_self]
    rw [hh]
    change (1 : ℂ)*x z+0*x _=x z
    simp
  · have hh : Function.update z j true=z := by rw [← h,Function.update_eq_self]
    rw [hh]
    change (0 : ℂ)*x _+1*x z=x z
    simp

private theorem hadamard_as_local {w : ℕ} (i j : Fin w) (hij : i≠j)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    (circuitPairTransform (hadamardInstruction i j hij) *ᵥ x) z=localWireAction (circuitSingleGate .hadamard) i x z :=
  wirePairMatrix_left_mulVec _ i j hij x z

private theorem phase_as_local {w : ℕ} (i j : Fin w) (hij : i≠j) (inverse : Bool)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    (circuitPairTransform (phaseInstruction i j hij inverse) *ᵥ x) z=
      localWireAction (circuitSingleGate (if inverse then .phaseInv else .phase)) i x z :=
  wirePairMatrix_left_mulVec _ i j hij x z

private theorem hadamard_as_local_fun {w : ℕ} (i j : Fin w) (hij : i≠j) (x : (Fin w → Bool) → ℂ) :
    circuitPairTransform (hadamardInstruction i j hij) *ᵥ x=localWireAction (circuitSingleGate .hadamard) i x :=
  funext (hadamard_as_local i j hij x)

private theorem phase_as_local_fun {w : ℕ} (i j : Fin w) (hij : i≠j) (inverse : Bool) (x : (Fin w → Bool) → ℂ) :
    circuitPairTransform (phaseInstruction i j hij inverse) *ᵥ x=
      localWireAction (circuitSingleGate (if inverse then .phaseInv else .phase)) i x :=
  funext (phase_as_local i j hij inverse x)

private theorem localWireAction_congr_at {w : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin w)
    (x y : (Fin w → Bool) → ℂ) (z : Fin w → Bool)
    (h : ∀ b : Bool, x (Function.update z j b)=y (Function.update z j b)) :
    localWireAction U j x z=localWireAction U j y z := by
  rw [localWireAction,localWireAction,h false,h true]

private def flipMat : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]

private theorem wireCNOT_local {w : ℕ} (i j : Fin w) (hij : i≠j)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    (circuitPairTransform (cnotInstruction i j hij) *ᵥ x) z =
      localWireAction (if z i then flipMat else 1) j x z := by
  change (wirePairMatrix (circuitAdjacentGate .cnot) i j *ᵥ x) z=_
  rw [wirePairMatrix_cnot_mulVec hij]
  simp only [Function.comp_apply,circuitCNOTUpdate]
  cases hi : z i
  · rw [Bool.false_xor,Function.update_eq_self,if_neg Bool.false_ne_true,localWireAction_one]
  · rw [if_pos rfl,Bool.true_xor]
    unfold localWireAction
    cases hj : z j
    · change x _ = (0 : ℂ)*x _+1*x _
      simp
    · change x _ = (1 : ℂ)*x _+0*x _
      simp

private def phaseS : Matrix (Fin 2) (Fin 2) ℂ := circuitSingleGate .phase*circuitSingleGate .phase
private def phaseSi : Matrix (Fin 2) (Fin 2) ℂ := circuitSingleGate .phaseInv*circuitSingleGate .phaseInv

private theorem phaseS_entries : phaseS=!![1,0;0,Complex.I] := by
  have h := circuitPhaseDiagonal false
  simp only [Bool.false_eq_true,ite_false] at h
  rw [phaseS,h]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply,← pow_two,phaseValue_sq]

private theorem phaseSi_entries : phaseSi=!![1,0;0,-Complex.I] := by
  have h : (phaseValue⁻¹)^2=-Complex.I := by rw [inv_pow,phaseValue_sq,Complex.inv_I]
  have he := circuitPhaseDiagonal true
  simp only [ite_true] at he
  rw [phaseSi,he]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two,Matrix.diagonal_apply,← pow_two,h]

private def rotateYQuarter : Matrix (Fin 2) (Fin 2) ℂ :=
  phaseS*circuitSingleGate .hadamard*circuitSingleGate .phase*circuitSingleGate .hadamard*phaseSi

private def rotateYQuarterInv : Matrix (Fin 2) (Fin 2) ℂ :=
  phaseS*circuitSingleGate .hadamard*circuitSingleGate .phaseInv*circuitSingleGate .hadamard*phaseSi

private theorem rotateYQuarter_conjugates (control : Bool) :
    rotateYQuarter*circuitSingleGate .hadamard*(if control then flipMat else 1)*circuitSingleGate .hadamard*
      rotateYQuarterInv=(if control then circuitSingleGate .hadamard else 1) := by
  let r : ℂ := (Real.sqrt (1/2) : ℝ)
  have hR : r^2=(1/2 : ℂ) := by
    change ((Real.sqrt (1/2) : ℝ) : ℂ)^2=_
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have HH : circuitSingleGate .hadamard=!![r,r;r,-r] := rfl
  have HT : circuitSingleGate .phase=!![1,0;0,r+r*Complex.I] := rfl
  have HTi : circuitSingleGate .phaseInv=!![1,0;0,r-r*Complex.I] := rfl
  have h₀ (k : ℕ) : r^(2*k)=(1/2 : ℂ)^k := by rw [pow_mul,hR]
  have h₁ (k : ℕ) : r^(2*k+1)=(1/2 : ℂ)^k*r := by rw [pow_succ,h₀]
  have hi₀ (k : ℕ) : Complex.I^(2*k)=(-1 : ℂ)^k := by rw [pow_mul,Complex.I_sq]
  have hi₁ (k : ℕ) : Complex.I^(2*k+1)=(-1 : ℂ)^k*Complex.I := by rw [pow_succ,hi₀]
  cases control <;> rw [rotateYQuarter,rotateYQuarterInv,phaseS_entries,phaseSi_entries,HH,HT,HTi] <;>
    ext i j : 1 <;> fin_cases i <;> fin_cases j <;>
    simp [flipMat,Matrix.mul_apply,Fin.sum_univ_two] <;> ring_nf
  all_goals
    simp only [show r^6=(1/2 : ℂ)^3 from h₀ 3,show r^7=(1/2 : ℂ)^3*r from h₁ 3,
      show r^8=(1/2 : ℂ)^4 from h₀ 4,show Complex.I^3=(-1 : ℂ)^1*Complex.I from hi₁ 1,
      show Complex.I^4=(-1 : ℂ)^2 from hi₀ 2,show Complex.I^5=(-1 : ℂ)^2*Complex.I from hi₁ 2,
      show Complex.I^6=(-1 : ℂ)^3 from hi₀ 3,
      Complex.I_sq] <;> ring

private def rotateYQuarterCircuit {w : ℕ} (j i : Fin w) (h : j≠i) (inverse : Bool) :
    List (CircuitPairInstruction w) :=
  [phaseInstruction j i h true,phaseInstruction j i h true,hadamardInstruction j i h,
    phaseInstruction j i h inverse,hadamardInstruction j i h,phaseInstruction j i h false,phaseInstruction j i h false]

private theorem rotateYQuarterCircuit_exact {w : ℕ} (j i : Fin w) (h : j≠i) (inverse : Bool)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    pairCircuitVector (rotateYQuarterCircuit j i h inverse) x z=
      localWireAction (if inverse then rotateYQuarterInv else rotateYQuarter) j x z := by
  simp only [rotateYQuarterCircuit,pairCircuitVector,List.foldl_cons,List.foldl_nil]
  simp only [phase_as_local_fun,hadamard_as_local_fun,localWireAction_mul]
  cases inverse <;> simp [rotateYQuarter,rotateYQuarterInv,phaseS,phaseSi,Matrix.mul_assoc]

private theorem rotateYQuarterCircuit_exact_fun {w : ℕ} (j i : Fin w) (h : j≠i) (inverse : Bool)
    (x : (Fin w → Bool) → ℂ) : pairCircuitVector (rotateYQuarterCircuit j i h inverse) x=
      localWireAction (if inverse then rotateYQuarterInv else rotateYQuarter) j x :=
  funext (rotateYQuarterCircuit_exact j i h inverse x)

def controlledHadamardCircuit {w : ℕ} (i j : Fin w) (hij : i≠j) : List (CircuitPairInstruction w) :=
  rotateYQuarterCircuit j i hij.symm true ++
    [hadamardInstruction j i hij.symm,cnotInstruction i j hij,hadamardInstruction j i hij.symm] ++
    rotateYQuarterCircuit j i hij.symm false

@[simp] theorem controlledHadamardCircuit_length {w : ℕ} (i j : Fin w) (hij : i≠j) :
    (controlledHadamardCircuit i j hij).length=17 := rfl

theorem controlledHadamardCircuit_exact {w : ℕ} (i j : Fin w) (hij : i≠j)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    pairCircuitVector (controlledHadamardCircuit i j hij) x z =
      if z i then (circuitPairTransform (hadamardInstruction j i hij.symm) *ᵥ x) z else x z := by
  simp only [controlledHadamardCircuit,pairCircuitVector_append,rotateYQuarterCircuit_exact,ite_true,
    rotateYQuarterCircuit_exact_fun,Bool.false_eq_true,ite_false]
  have hMiddle : ∀ y, y i=z i → pairCircuitVector
      [hadamardInstruction j i hij.symm,cnotInstruction i j hij,hadamardInstruction j i hij.symm]
      (localWireAction rotateYQuarterInv j x) y =
        localWireAction (circuitSingleGate .hadamard*(if z i then flipMat else 1)*circuitSingleGate .hadamard*rotateYQuarterInv) j x y := by
    intro y hy
    simp only [pairCircuitVector,List.foldl_cons,List.foldl_nil,hadamard_as_local_fun]
    have he (v : Fin w → Bool) (hv : v i=z i) :
        localWireAction (if v i then flipMat else 1) j
          (localWireAction (circuitSingleGate .hadamard) j (localWireAction rotateYQuarterInv j x)) v=
        localWireAction ((if z i then flipMat else 1)*circuitSingleGate .hadamard*rotateYQuarterInv) j x v := by
      rw [hv,localWireAction_mul,localWireAction_mul,Matrix.mul_assoc]
    refine (localWireAction_congr_at _ _ _
      (localWireAction ((if z i then flipMat else 1)*circuitSingleGate .hadamard*rotateYQuarterInv) j x) y ?_).trans ?_
    · intro b
      rw [wireCNOT_local]
      exact he _ (by rw [Function.update_of_ne hij,hy])
    · simp only [localWireAction_mul,Matrix.mul_assoc]
  refine (localWireAction_congr_at _ _ _ (localWireAction
    (circuitSingleGate .hadamard*(if z i then flipMat else 1)*circuitSingleGate .hadamard*rotateYQuarterInv) j x) z ?_).trans ?_
  · intro b
    exact hMiddle _ (Function.update_of_ne hij _ _)
  rw [localWireAction_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,rotateYQuarter_conjugates]
  cases h : z i <;> simp [h,localWireAction_one,hadamard_as_local]


end
end QMA1D
