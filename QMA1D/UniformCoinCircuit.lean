import QMA1D.CoherentSamplerEffect
import QMA1D.ReversibleCircuitGates

/-! Hadamards on fresh coin wires prepare the exact uniform amplitudes. -/

namespace QMA1D

open Matrix

def coinBlank {w : ℕ} : List (Fin w) → (Fin w → Bool) → (Fin w → Bool)
  | [], z => z
  | i::is, z => coinBlank is (Function.update z i false)

def coinInitialization {w : ℕ} (cs : List (Fin w)) (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) : ℂ :=
  if ∀ i∈cs, z i=false then x z else 0

def coinHadamardCircuit {w : ℕ} (spare : Fin w) : (cs : List (Fin w)) →
    (∀ i∈cs, i≠spare) → List (CircuitPairInstruction w)
  | [], _ => []
  | i::is, h => coinHadamardCircuit spare is (fun j hj => h j (List.mem_cons_of_mem _ hj)) ++
      [hadamardInstruction i spare (h i (List.mem_cons_self ..))]

theorem coinHadamardCircuit_length {w : ℕ} (spare : Fin w) (cs : List (Fin w)) (h : ∀ i∈cs, i≠spare) :
    (coinHadamardCircuit spare cs h).length=cs.length := by
  induction cs with
  | nil => rfl
  | cons i cs ih => simp only [coinHadamardCircuit,List.length_append,ih,List.length_cons,List.length_nil]

private theorem coinBlank_update {w : ℕ} (z : Fin w → Bool) (cs : List (Fin w))
    (j : Fin w) (h : j∉cs) (b : Bool) :
    coinBlank cs (Function.update z j b)=Function.update (coinBlank cs z) j b := by
  induction cs generalizing z with
  | nil => rfl
  | cons i cs ih =>
    have hji : j≠i := fun e => h (e ▸ List.mem_cons_self ..)
    have hn : j∉cs := fun hm => h (List.mem_cons_of_mem _ hm)
    simp only [coinBlank,Function.update_comm hji,ih _ hn]

private theorem coinInitialization_cons {w : ℕ} (i : Fin w) (cs : List (Fin w)) (x : (Fin w → Bool) → ℂ) :
    coinInitialization (i::cs) x=coinInitialization cs (fun z => if z i=false then x z else 0) := by
  funext z
  simp only [coinInitialization,List.forall_mem_cons]
  split_ifs <;> simp_all

private theorem halfHadamardAmplitude_pow (k : ℕ) :
    uniformCoinAmplitude (2^k)=uniformCoinAmplitude 2^k := by
  have h (x : ℝ) (hx : 0≤x) (k : ℕ) : Real.sqrt (x^k)=(Real.sqrt x)^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,Real.sqrt_mul (pow_nonneg hx k),ih,pow_succ]
  simp only [uniformCoinAmplitude,← Complex.ofReal_pow,Nat.cast_pow,Nat.cast_ofNat]
  rw [← h (1/2) (by norm_num),div_pow,one_pow]

theorem coinHadamardCircuit_exact {w : ℕ} (spare : Fin w) (cs : List (Fin w)) (h : ∀ i∈cs, i≠spare)
    (hN : cs.Nodup) (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    pairCircuitVector (coinHadamardCircuit spare cs h) (coinInitialization cs x) z =
      uniformCoinAmplitude (2^cs.length)*x (coinBlank cs z) := by
  induction cs generalizing x z with
  | nil => simp [coinHadamardCircuit,pairCircuitVector,coinInitialization,coinBlank,uniformCoinAmplitude]
  | cons i cs ih =>
    obtain ⟨hi,hcs⟩ := List.nodup_cons.mp hN
    let tail := coinHadamardCircuit spare cs (fun j hj => h j (List.mem_cons_of_mem _ hj))
    let jh := h i (List.mem_cons_self ..)
    let x' := fun y : Fin w → Bool => if y i=false then x y else 0
    change pairCircuitVector (tail ++ [hadamardInstruction i spare jh]) (coinInitialization (i::cs) x) z=_
    rw [pairCircuitVector_append,coinInitialization_cons]
    change (circuitPairTransform (hadamardInstruction i spare jh) *ᵥ
      pairCircuitVector tail (coinInitialization cs x')) z=_
    have hAct := wirePairMatrix_left_mulVec (circuitSingleGate .hadamard) i spare jh
      (pairCircuitVector tail (coinInitialization cs x')) z
    change (circuitPairTransform (hadamardInstruction i spare jh) *ᵥ
      pairCircuitVector tail (coinInitialization cs x')) z=_ at hAct
    rw [hAct,ih _ hcs x' _,ih _ hcs x' _]
    change _*(uniformCoinAmplitude (2^cs.length)*x' (coinBlank cs (Function.update z i false)))+
      _*(uniformCoinAmplitude (2^cs.length)*x' (coinBlank cs (Function.update z i true)))=_
    have h0 : x' (coinBlank cs (Function.update z i false))=x (coinBlank cs (Function.update z i false)) := by
      simp [x',coinBlank_update z cs i hi false]
    have h1 : x' (coinBlank cs (Function.update z i true))=0 := by
      simp [x',coinBlank_update z cs i hi true]
    rw [h0,h1,mul_zero,mul_zero,add_zero,coinBlank,List.length_cons]
    have hH : (circuitSingleGate .hadamard) ⟨(z i).toNat,by cases z i <;> decide⟩ 0=uniformCoinAmplitude 2 := by
      cases hb : z i <;> rfl
    rw [hH,halfHadamardAmplitude_pow,halfHadamardAmplitude_pow,pow_succ]
    ring

end QMA1D
