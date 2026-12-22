import QMA1D.CoherentPauliSampler
import QMA1D.DyadicSamplerBits

/-! Executable local gate and bit readout instructions for each term of an XYZ chain. -/

namespace QMA1D

open Matrix

def xyzTermReadoutSites {n : ℕ} : XYZPauliTerm n → List (Fin n × PauliAxis)
  | .inl _ => []
  | .inr (.inl (e,a)) => [(bondLeft e,a),(bondRight e,a)]
  | .inr (.inr (q,a)) => [(q,a)]

theorem xyzTermReadoutSites_length {n : ℕ} (t : XYZPauliTerm n) : (xyzTermReadoutSites t).length≤2 := by
  rcases t with _|⟨e,a⟩|⟨q,a⟩ <;> simp [xyzTermReadoutSites]

def pauliReadoutGates : PauliAxis → List CircuitSingleGate
  | .X => [.hadamard]
  | .Y => [.phaseInv,.phaseInv,.hadamard]
  | .Z => []

theorem pauliReadoutGates_exact (a : PauliAxis) :
    singleWireCircuitMatrix (pauliReadoutGates a)=(pauliMeasurementBasis a)ᴴ := by
  let r : ℂ := (Real.sqrt (1/2) : ℝ)
  have hH : (circuitSingleGate .hadamard)ᴴ=circuitSingleGate .hadamard := by
    change ( !![r,r;r,-r] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ=!![r,r;r,-r]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [r,Matrix.conjTranspose_apply,Complex.star_def]
  have hP : (circuitSingleGate .phase)ᴴ=circuitSingleGate .phaseInv := by
    change ( !![1,0;0,r+r*Complex.I] : Matrix (Fin 2) (Fin 2) ℂ)ᴴ=!![1,0;0,r-r*Complex.I]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [r,Matrix.conjTranspose_apply,Complex.star_def,sub_eq_add_neg]
  rw [← pauliBasisGates_exact a]
  cases a <;> simp [pauliReadoutGates,pauliBasisGates,singleWireCircuitMatrix,Matrix.conjTranspose_mul,hP,hH,Matrix.mul_assoc]

def xyzTermReadoutGates {n : ℕ} (t : XYZPauliTerm n) : List (Fin n × CircuitSingleGate) :=
  (xyzTermReadoutSites t).flatMap (fun (q,a) => (pauliReadoutGates a).map (fun g => (q,g)))

theorem xyzTermReadoutGates_length {n : ℕ} (t : XYZPauliTerm n) : (xyzTermReadoutGates t).length≤6 := by
  rcases t with _|⟨e,a⟩|⟨q,a⟩ <;> try cases a
  all_goals simp [xyzTermReadoutGates,xyzTermReadoutSites,pauliReadoutGates]

def xyzTermReadoutParity {n : ℕ} (t : XYZPauliTerm n) (x : SpinConfig 2 n) : Bool :=
  (xyzTermReadoutSites t).foldr (fun q b => xor (decide ((x q.1).val=1)) b) false

private theorem xyzReadoutCount_site {n : ℕ} (i : Fin n) (a : PauliAxis) (x : SpinConfig 2 n) :
    pauliReadoutCount (xyzTermWord (.inr (.inr (i,a)))) x=(x i).val := by
  unfold pauliReadoutCount
  simp only [xyzTermWord,apply_ite,Option.isSome_some,Option.isSome_none,Bool.ite_eq_true_distrib,ite_true,ite_false,
    ite_self,if_true]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · exact fun hz => (hz (Finset.mem_univ _)).elim

private theorem xyzReadoutCount_bond {n : ℕ} (e : Fin (n-1)) (a : PauliAxis) (x : SpinConfig 2 n) :
    pauliReadoutCount (xyzTermWord (.inr (.inl (e,a)))) x=(x (bondLeft e)).val+(x (bondRight e)).val := by
  let l := bondLeft e
  let r := bondRight e
  have hlr : l≠r := fun h => by have h := congrArg Fin.val h; change e.val=e.val+1 at h; omega
  have h (j : Fin n) : (if (xyzTermWord (.inr (.inl (e,a))) j).isSome then (x j).val else 0)=
      (if j=l then (x j).val else 0)+(if j=r then (x j).val else 0) := by
    by_cases hL : j=l <;> by_cases hR : j=r
    · exact (hlr (hL.symm.trans hR)).elim
    · exact by simp [xyzTermWord,l,r,hL,hR,show bondLeft e≠bondRight e from hlr]
    · exact by simp [xyzTermWord,l,r,hL,hR,show bondRight e≠bondLeft e from hlr.symm]
    · simp [xyzTermWord,l,r,hL,hR]
  unfold pauliReadoutCount
  simp only [h,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,l,r]

theorem xyzTermReadoutAccepts_exact {n : ℕ} (t : XYZPauliTerm n) (negative : Bool) (x : SpinConfig 2 n) :
    xor negative (xyzTermReadoutParity t x)=pauliReadoutAccepts (xyzTermWord t) negative x := by
  rcases t with _|⟨e,a⟩|⟨q,a⟩
  · cases negative <;> simp [xyzTermReadoutParity,xyzTermReadoutSites,xyzTermWord,pauliReadoutAccepts,pauliReadoutCount]
  · have hL : (x (bondLeft e)).val=0 ∨ (x (bondLeft e)).val=1 := by
      have h := (x (bondLeft e)).isLt
      omega
    have hR : (x (bondRight e)).val=0 ∨ (x (bondRight e)).val=1 := by
      have h := (x (bondRight e)).isLt
      omega
    simp only [pauliReadoutAccepts,xyzReadoutCount_bond,xyzTermReadoutParity,xyzTermReadoutSites,List.foldr_cons,List.foldr_nil]
    rcases hL with hL|hL <;> rcases hR with hR|hR <;> cases negative <;> rw [hL,hR] <;> decide
  · have h : (x q).val=0 ∨ (x q).val=1 := by have h := (x q).isLt; omega
    simp only [pauliReadoutAccepts,xyzReadoutCount_site,xyzTermReadoutParity,xyzTermReadoutSites,List.foldr_cons,List.foldr_nil]
    rcases h with h|h <;> cases negative <;> rw [h] <;> decide

inductive XYZMeasurementCommand (n : ℕ) where
  | fairBit
  | measure (term : XYZPauliTerm n) (negative : Bool)

def DyadicXYZChain.measurementCommand {n : ℕ} (H : DyadicXYZChain n)
    (u : Fin (2^dyadicVerifierSamplingBits H.coefficientList)) : XYZMeasurementCommand n :=
  match H.selectedTerm u with
  | none => .fairBit
  | some (t,b) => .measure t b

def XYZMeasurementCommand.quantumSteps {n : ℕ} : XYZMeasurementCommand n → ℕ
  | .fairBit => 2
  | .measure t _ => (xyzTermReadoutGates t).length+(xyzTermReadoutSites t).length

theorem XYZMeasurementCommand.quantumSteps_le {n : ℕ} (c : XYZMeasurementCommand n) : c.quantumSteps≤8 := by
  cases c with
  | fairBit => exact (by decide : 2≤8)
  | measure t b => exact (Nat.add_le_add (xyzTermReadoutGates_length t) (xyzTermReadoutSites_length t))

end QMA1D
