import QMA1D.CircuitRegisterLift
import QMA1D.SiteProduct

/-! Compile disjoint repetitions into one gate list and verify the tensor action. -/

namespace QMA1D

open Matrix

abbrev repeatedRegisterWidth (w : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => w+repeatedRegisterWidth w m

theorem repeatedRegisterWidth_eq (w m : ℕ) : repeatedRegisterWidth w m=m*w := by
  induction m with
  | zero => simp [repeatedRegisterWidth]
  | succ m ih => rw [repeatedRegisterWidth,ih,Nat.succ_mul,Nat.add_comm]

def consRegisterEquiv (m : ℕ) (α : Type*) : (α × (Fin m → α)) ≃ (Fin (m+1) → α) where
  toFun x := Fin.cons x.1 x.2
  invFun x := (x 0,fun j => x j.succ)
  left_inv x := by cases x; simp
  right_inv x := by
    funext j
    exact Fin.cases (by simp) (fun i => by simp) j

def repeatedRegisterEquiv (w : ℕ) : (m : ℕ) →
    (Fin (repeatedRegisterWidth w m) → Bool) ≃ (Fin m → Fin w → Bool)
  | 0 => Equiv.ofUnique _ _
  | m+1 =>
    (pairCircuitRegisterSplit w (repeatedRegisterWidth w m)).trans
      ((Equiv.prodCongr (Equiv.refl _) (repeatedRegisterEquiv w m)).trans
        (consRegisterEquiv m (Fin w → Bool)))

def repeatedPairCircuit {w : ℕ} (g : List (CircuitPairInstruction w)) :
    (m : ℕ) → List (CircuitPairInstruction (repeatedRegisterWidth w m))
  | 0 => []
  | m+1 =>
    g.map (CircuitPairInstruction.liftLeft (repeatedRegisterWidth w m)) ++
      (repeatedPairCircuit g m).map (CircuitPairInstruction.liftRight w)

theorem repeatedPairCircuit_length {w : ℕ} (g : List (CircuitPairInstruction w)) (m : ℕ) :
    (repeatedPairCircuit g m).length=m*g.length := by
  induction m with
  | zero => simp [repeatedRegisterWidth,repeatedPairCircuit]
  | succ m ih =>
    change (g.map _ ++ (repeatedPairCircuit g m).map _).length=(m+1)*g.length
    rw [List.length_append,List.length_map,List.length_map,ih,Nat.succ_mul,Nat.add_comm]

noncomputable def pairCircuitMatrix {w : ℕ} : List (CircuitPairInstruction w) →
    Matrix (Fin w → Bool) (Fin w → Bool) ℂ
  | [] => 1
  | g::gs => pairCircuitMatrix gs * circuitPairTransform g

theorem pairCircuitMatrix_mulVec {w : ℕ} (g : List (CircuitPairInstruction w)) (x : (Fin w → Bool) → ℂ) :
    pairCircuitMatrix g *ᵥ x=pairCircuitVector g x := by
  induction g generalizing x with
  | nil => simp [pairCircuitMatrix,pairCircuitVector]
  | cons g gs ih => rw [pairCircuitMatrix,← Matrix.mulVec_mulVec,ih]; rfl

theorem repeatedPairCircuit_vector {w : ℕ} (g : List (CircuitPairInstruction w)) (m : ℕ)
    (x : (Fin (repeatedRegisterWidth w m) → Bool) → ℂ) (z : Fin m → Fin w → Bool) :
    let E := repeatedRegisterEquiv w m
    pairCircuitVector (repeatedPairCircuit g m) x (E.symm z) =
      (siteTensor (fun _ : Fin m => pairCircuitMatrix g) *ᵥ fun y => x (E.symm y)) z := by
  intro E
  induction m with
  | zero =>
    simp only [repeatedPairCircuit,pairCircuitVector,List.foldl_nil,Matrix.mulVec,dotProduct,
      siteTensor_apply,Finset.univ_eq_empty,Finset.prod_empty]
    rw [Finset.sum_eq_single z]
    · simp
    · intro y _ h
      exact (h (Subsingleton.elim _ _)).elim
    · exact fun h => (h (Finset.mem_univ _)).elim
  | succ m ih =>
    let S := pairCircuitRegisterSplit w (repeatedRegisterWidth w m)
    let e := repeatedRegisterEquiv w m
    let a := z 0
    let b : Fin m → Fin w → Bool := fun i => z i.succ
    have hE (u : Fin (m+1) → Fin w → Bool) :
        E.symm u=S.symm (u 0,e.symm (fun i => u i.succ)) := rfl
    have hZ : E.symm z=S.symm (a,e.symm b) := hE z
    rw [hZ,repeatedPairCircuit,pairCircuitVector_append,pairCircuitVector_liftRight]
    rw [ih (fun t => pairCircuitVector (List.map (CircuitPairInstruction.liftLeft (repeatedRegisterWidth w m)) g) x
      (S.symm (a,t))) b]
    have hLocal (t : Fin m → Fin w → Bool) :
        pairCircuitVector (List.map (CircuitPairInstruction.liftLeft (repeatedRegisterWidth w m)) g) x
          (S.symm (a,e.symm t)) =
        (pairCircuitMatrix g *ᵥ fun y => x (S.symm (y,e.symm t))) a := by
      rw [pairCircuitVector_liftLeft,pairCircuitMatrix_mulVec]
    simp only [Matrix.mulVec,dotProduct]
    let C := consRegisterEquiv m (Fin w → Bool)
    rw [← Fintype.sum_equiv C _ _ (fun y => rfl),Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    have ht := hLocal t
    change pairCircuitVector _ x (S.symm (a,(repeatedRegisterEquiv w m).symm t)) = _ at ht
    rw [ht]
    simp only [Matrix.mulVec,dotProduct]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    have h0 : C (y,t) 0=y := rfl
    have h1 (i : Fin m) : C (y,t) i.succ=t i := rfl
    change (∏ i : Fin m, pairCircuitMatrix g (b i) (t i)) *
      (pairCircuitMatrix g a y * x (S.symm (y,e.symm t))) =
        (∏ i : Fin (m+1), pairCircuitMatrix g (z i) (C (y,t) i)) * x (E.symm (C (y,t)))
    rw [Fin.prod_univ_succ, hE, h0]
    simp only [h1]
    change _ = (pairCircuitMatrix g a y * (∏ i : Fin m, pairCircuitMatrix g (b i) (t i))) *
      x (S.symm (y,e.symm t))
    ring

end QMA1D
