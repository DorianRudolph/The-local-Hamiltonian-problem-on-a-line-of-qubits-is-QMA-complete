import QMA1D.AdjacentCircuitRouting

/-! Computational-basis semantics of the elementary gates used for reversible control. -/

namespace QMA1D

open Matrix
open scoped Kronecker

set_option maxHeartbeats 1500000

noncomputable section

def phaseValue : ℂ := (Real.sqrt (1/2) : ℝ) + (Real.sqrt (1/2) : ℝ)*Complex.I

private theorem circuitCNOT_entry (a b c d : Bool) :
    circuitAdjacentGate .cnot (circuitBitsIndex c d) (circuitBitsIndex a b)=
      if c=a ∧ d=xor a b then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

def circuitCNOTUpdate {w : ℕ} (i j : Fin w) (x : Fin w → Bool) : Fin w → Bool :=
  Function.update x j (xor (x i) (x j))

theorem wirePairMatrix_cnot {w : ℕ} (i j : Fin w) (hij : i≠j) (y x : Fin w → Bool) :
    wirePairMatrix (circuitAdjacentGate .cnot) i j y x=if y=circuitCNOTUpdate i j x then 1 else 0 := by
  simp only [wirePairMatrix,Matrix.of_apply,circuitCNOT_entry]
  by_cases hs : ∀ k : Fin w, k≠i → k≠j → y k=x k
  · rw [if_pos hs]
    have he : y i=x i ∧ y j=xor (x i) (x j) ↔ y=circuitCNOTUpdate i j x := by
      unfold circuitCNOTUpdate
      constructor
      · rintro ⟨hi,hj⟩
        funext k
        by_cases hkj : k=j
        · subst k
          rwa [Function.update_self]
        rw [Function.update_of_ne hkj]
        by_cases hki : k=i
        · rwa [hki]
        exact hs k hki hkj
      · intro he
        rw [he,Function.update_self,Function.update_of_ne hij]
        exact ⟨rfl,rfl⟩
    simp only [he]
  · have he : y≠circuitCNOTUpdate i j x := by
      intro he
      apply hs
      intro k _ hkj
      rw [he,circuitCNOTUpdate,Function.update_of_ne hkj]
    simp only [if_neg hs,if_neg he]

@[simp] theorem circuitCNOTUpdate_involution {w : ℕ} {i j : Fin w} (hij : i≠j) (x : Fin w → Bool) :
    circuitCNOTUpdate i j (circuitCNOTUpdate i j x)=x := by
  funext k
  unfold circuitCNOTUpdate
  by_cases hkj : k=j
  · subst k
    rw [Function.update_self,Function.update_of_ne hij,Function.update_self]
    cases x i <;> cases x j <;> rfl
  · rw [Function.update_of_ne hkj,Function.update_of_ne hkj]

def circuitPairTransform {w : ℕ} (g : CircuitPairInstruction w) : Matrix (Fin w → Bool) (Fin w → Bool) ℂ :=
  wirePairMatrix (circuitAdjacentGate g.gate) g.left g.right

theorem wirePairMatrix_cnot_mulVec {w : ℕ} {i j : Fin w} (hij : i≠j) (x : (Fin w → Bool) → ℂ) :
    wirePairMatrix (circuitAdjacentGate .cnot) i j *ᵥ x=x ∘ circuitCNOTUpdate i j := by
  funext y
  unfold Matrix.mulVec dotProduct
  simp only [wirePairMatrix_cnot i j hij,Function.comp_apply]
  have he (z : Fin w → Bool) : y=circuitCNOTUpdate i j z ↔ z=circuitCNOTUpdate i j y := by
    constructor <;> intro h
    · rw [h,circuitCNOTUpdate_involution hij]
    · rw [h,circuitCNOTUpdate_involution hij]
  simp only [he,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

private theorem wirePairMatrix_leftDiagonal {w : ℕ} (f : Fin 2 → ℂ) (i j : Fin w) (hij : i≠j) :
    wirePairMatrix (Matrix.reindex finProdFinEquiv finProdFinEquiv
      (diagonal f ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))) i j =
      diagonal fun x => f ⟨(x i).toNat,by cases x i <;> decide⟩ := by
  ext y x : 1
  have hIdx (a b : Bool) : (finProdFinEquiv (m := 2) (n := 2)).symm (circuitBitsIndex a b)=
      (⟨a.toNat,by cases a <;> decide⟩,⟨b.toNat,by cases b <;> decide⟩) := by cases a <;> cases b <;> decide
  have hBool (a b : Bool) (h : a.toNat=b.toNat) : a=b := by cases a <;> cases b <;> simp_all
  simp only [wirePairMatrix,Matrix.of_apply,Matrix.reindex_apply,Matrix.submatrix_apply,
    Matrix.kroneckerMap_apply,hIdx,Matrix.one_apply,Matrix.diagonal_apply]
  by_cases he : y=x
  · subst y
    simp
  · rw [if_neg he]
    split
    · rename_i h
      by_cases hi : y i=x i
      · have hj : y j≠x j := by
          intro hj
          apply he
          funext k
          by_cases hki : k=i
          · simpa only [hki] using hi
          by_cases hkj : k=j
          · simpa only [hkj] using hj
          exact h k hki hkj
        have hj' : (⟨(y j).toNat,by cases y j <;> decide⟩ : Fin 2)≠⟨(x j).toNat,by cases x j <;> decide⟩ :=
          fun h => hj (hBool _ _ (congrArg Fin.val h))
        simp [hj']
      · have hi' : (⟨(y i).toNat,by cases y i <;> decide⟩ : Fin 2)≠⟨(x i).toNat,by cases x i <;> decide⟩ :=
          fun h => hi (hBool _ _ (congrArg Fin.val h))
        simp [hi']
    · rfl

theorem phaseValue_sq : phaseValue^2=Complex.I := by
  let r : ℂ := (Real.sqrt (1/2) : ℝ)
  have hr : r^2=(1/2 : ℂ) := by
    change ((Real.sqrt (1/2) : ℝ) : ℂ)^2=_
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change (r+r*Complex.I)^2=Complex.I
  calc
    _ = r^2+2*r^2*Complex.I+r^2*Complex.I^2 := by ring
    _ = _ := by rw [hr,Complex.I_sq]; ring

private theorem phaseValue_four : phaseValue^4=-1 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,phaseValue_sq,Complex.I_sq]

private theorem phaseValue_nonzero : phaseValue≠0 := by
  intro h
  have h₀ := phaseValue_sq
  rw [h,zero_pow (by decide : (2 : ℕ)≠0)] at h₀
  exact Complex.I_ne_zero h₀.symm

private theorem phaseValue_inv : phaseValue⁻¹=(Real.sqrt (1/2) : ℝ)-(Real.sqrt (1/2) : ℝ)*Complex.I := by
  apply inv_eq_of_mul_eq_one_right
  let r : ℂ := (Real.sqrt (1/2) : ℝ)
  have hr : r^2=(1/2 : ℂ) := by
    change ((Real.sqrt (1/2) : ℝ) : ℂ)^2=_
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  change (r+r*Complex.I)*(r-r*Complex.I)=1
  calc
    _ = r^2-r^2*Complex.I^2 := by ring
    _ = _ := by rw [hr,Complex.I_sq]; norm_num

theorem circuitPhaseDiagonal (inverse : Bool) :
    circuitSingleGate (if inverse then .phaseInv else .phase)=
      Matrix.diagonal (fun x : Fin 2 => if x=0 then 1 else if inverse then phaseValue⁻¹ else phaseValue) := by
  cases inverse <;> ext i j : 1 <;> fin_cases i <;> fin_cases j <;> first | rfl | exact phaseValue_inv.symm

def phaseInstruction {w : ℕ} (i j : Fin w) (hij : i≠j) (inverse : Bool) : CircuitPairInstruction w :=
  ⟨i,j,hij,.left (if inverse then .phaseInv else .phase)⟩

theorem phaseInstruction_mulVec {w : ℕ} (i j : Fin w) (hij : i≠j) (inverse : Bool)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    (circuitPairTransform (phaseInstruction i j hij inverse) *ᵥ x) z =
      (if z i then if inverse then phaseValue⁻¹ else phaseValue else 1)*x z := by
  unfold circuitPairTransform phaseInstruction
  rw [circuitAdjacentGate,circuitPhaseDiagonal,wirePairMatrix_leftDiagonal _ _ _ hij,Matrix.mulVec_diagonal]
  cases hz : z i <;> simp [hz]

def cnotInstruction {w : ℕ} (i j : Fin w) (hij : i≠j) : CircuitPairInstruction w := ⟨i,j,hij,.cnot⟩

def pairCircuitVector {w : ℕ} (g : List (CircuitPairInstruction w)) (x : (Fin w → Bool) → ℂ) :
    (Fin w → Bool) → ℂ := g.foldl (fun x a => circuitPairTransform a *ᵥ x) x

theorem pairCircuitVector_exact {w : ℕ} (g : List (CircuitPairInstruction w)) (x : (Fin w → Bool) → ℂ) :
    (evalPairCircuit g (WithLp.toLp 2 x)).ofLp=pairCircuitVector g x := by
  induction g generalizing x with
  | nil => rfl
  | cons g gs ih =>
    exact ih (circuitPairTransform g *ᵥ x)

theorem pairCircuitVector_append {w : ℕ} (g h : List (CircuitPairInstruction w)) (x : (Fin w → Bool) → ℂ) :
    pairCircuitVector (g++h) x=pairCircuitVector h (pairCircuitVector g x) := List.foldl_append ..

private def pairPhaseGadget {w : ℕ} (i j : Fin w) (hij : i≠j) : List (CircuitPairInstruction w) :=
  [cnotInstruction i j hij,phaseInstruction j i hij.symm true,cnotInstruction i j hij]

private theorem pairPhaseGadget_exact {w : ℕ} (i j : Fin w) (hij : i≠j)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    pairCircuitVector (pairPhaseGadget i j hij) x z=(if xor (z i) (z j) then phaseValue⁻¹ else 1)*x z := by
  simp only [pairCircuitVector,pairPhaseGadget,List.foldl_cons,List.foldl_nil]
  rw [show circuitPairTransform (cnotInstruction i j hij)=wirePairMatrix (circuitAdjacentGate .cnot) i j from rfl]
  rw [wirePairMatrix_cnot_mulVec hij,wirePairMatrix_cnot_mulVec hij]
  simp only [Function.comp_apply,phaseInstruction_mulVec,ite_true,circuitCNOTUpdate_involution hij]
  rw [circuitCNOTUpdate,Function.update_self]

private def triplePhaseGadget {w : ℕ} (i j k : Fin w) (hik : i≠k) (hjk : j≠k) :
    List (CircuitPairInstruction w) :=
  [cnotInstruction i k hik,cnotInstruction j k hjk,phaseInstruction k i hik.symm false,
    cnotInstruction j k hjk,cnotInstruction i k hik]

private theorem triplePhaseGadget_exact {w : ℕ} (i j k : Fin w) (hik : i≠k) (hjk : j≠k)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    pairCircuitVector (triplePhaseGadget i j k hik hjk) x z =
      (if xor (z j) (xor (z i) (z k)) then phaseValue else 1)*x z := by
  simp only [pairCircuitVector,triplePhaseGadget,List.foldl_cons,List.foldl_nil]
  rw [show circuitPairTransform (cnotInstruction i k hik)=wirePairMatrix (circuitAdjacentGate .cnot) i k from rfl,
    show circuitPairTransform (cnotInstruction j k hjk)=wirePairMatrix (circuitAdjacentGate .cnot) j k from rfl]
  simp only [wirePairMatrix_cnot_mulVec hik,wirePairMatrix_cnot_mulVec hjk,Function.comp_apply,phaseInstruction_mulVec,
    Bool.false_eq_true,ite_false,circuitCNOTUpdate_involution hik,circuitCNOTUpdate_involution hjk]
  rw [circuitCNOTUpdate,Function.update_self,circuitCNOTUpdate,Function.update_of_ne hjk,Function.update_self]

def controlledControlledZCircuit {w : ℕ} (i j k : Fin w) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    List (CircuitPairInstruction w) :=
  [phaseInstruction i j hij false,phaseInstruction j i hij.symm false,phaseInstruction k i hik.symm false] ++
    pairPhaseGadget i j hij ++ pairPhaseGadget i k hik ++ pairPhaseGadget j k hjk ++ triplePhaseGadget i j k hik hjk

theorem controlledControlledZCircuit_exact {w : ℕ} (i j k : Fin w) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    pairCircuitVector (controlledControlledZCircuit i j k hij hik hjk) x z =
      (if z i && z j && z k then -1 else 1)*x z := by
  simp only [controlledControlledZCircuit,pairCircuitVector_append,triplePhaseGadget_exact,pairPhaseGadget_exact]
  simp only [pairCircuitVector,List.foldl_cons,List.foldl_nil,phaseInstruction_mulVec,Bool.false_eq_true,ite_false]
  cases ha : z i <;> cases hb : z j <;> cases hc : z k <;>
    simp [ha,hb,hc,phaseValue_nonzero,← mul_assoc, mul_assoc (phaseValue⁻¹)]
  all_goals first | solve | linear_combination (x z)*phaseValue_four | field_simp [phaseValue_nonzero]

theorem wirePairMatrix_left_mulVec {w : ℕ} (U : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin w) (hij : i≠j) (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    let t (a : Bool) : Fin 2 := ⟨a.toNat,by cases a <;> decide⟩
    let M := Matrix.reindex finProdFinEquiv finProdFinEquiv (U ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
    (wirePairMatrix M i j *ᵥ x) z = U (t (z i)) 0*x (Function.update z i false)+
      U (t (z i)) 1*x (Function.update z i true) := by
  intro t M
  let u (b : Bool) := Function.update z i b
  have hIdx (a b : Bool) : (finProdFinEquiv (m := 2) (n := 2)).symm (circuitBitsIndex a b)=(t a,t b) :=
    by cases a <;> cases b <;> decide
  have hInject : Function.Injective t := by
    intro a b h
    cases a <;> cases b <;> first | rfl | cases h
  have he (y : Fin w → Bool) : wirePairMatrix M i j z y =
      (if y=u false then U (t (z i)) 0 else 0)+(if y=u true then U (t (z i)) 1 else 0) := by
    have hB (a : Bool) : u a i=a := Function.update_self _ _ _
    have hOther (b : Bool) (k : Fin w) (hk : k≠i) : u b k=z k := Function.update_of_ne hk _ _
    have hN (a b : Bool) (hn : a≠b) : u a≠u b := fun h => hn (by
      have he := congrFun h i
      simpa only [hB] using he)
    have hM : wirePairMatrix M i j z y=if (∀ k : Fin w, k≠i → k≠j → z k=y k) then
        U (t (z i)) (t (y i))*(if t (z j)=t (y j) then 1 else 0) else 0 := by
      simp only [wirePairMatrix,Matrix.of_apply,M,Matrix.reindex_apply,Matrix.submatrix_apply,
        Matrix.kroneckerMap_apply,hIdx,Matrix.one_apply]
    rw [hM]
    have hOther' (a : Bool) : ∀ k : Fin w, k≠i → k≠j → z k=u a k := fun k hi _ => (hOther a k hi).symm
    by_cases h0 : y=u false
    · subst y
      simp only [if_pos (hOther' false),hB,hOther _ _ hij.symm,if_pos rfl,ite_true,mul_one,
        if_neg (hN false true (by decide)),add_zero,t]
      rfl
    by_cases h1 : y=u true
    · subst y
      simp only [if_pos (hOther' true),hB,hOther _ _ hij.symm,if_pos rfl,ite_true,mul_one,
        if_neg (hN true false (by decide)),zero_add,t]
      rfl
    rw [if_neg h0,if_neg h1,zero_add]
    split
    · rename_i h
      have hn : t (z j)≠t (y j) := by
        intro hj
        have hy : y=u (y i) := by
          funext k
          by_cases hki : k=i
          · subst k
            rw [hB]
          rw [hOther _ _ hki]
          by_cases hkj : k=j
          · subst k
            exact (hInject hj).symm
          exact (h k hki hkj).symm
        cases hB' : y i
        · exact h0 (by simpa only [hB'] using hy)
        · exact h1 (by simpa only [hB'] using hy)
      simp only [if_neg hn,mul_zero]
    · rfl
  simp only [Matrix.mulVec,dotProduct,he,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,u]

def hadamardInstruction {w : ℕ} (i j : Fin w) (hij : i≠j) : CircuitPairInstruction w :=
  ⟨i,j,hij,.left .hadamard⟩

private theorem hadamardInstruction_mulVec {w : ℕ} (i j : Fin w) (hij : i≠j)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    let r : ℂ := (Real.sqrt (1/2) : ℝ)
    (circuitPairTransform (hadamardInstruction i j hij) *ᵥ x) z=
      r*x (Function.update z i false)+(if z i then -r else r)*x (Function.update z i true) := by
  have h := wirePairMatrix_left_mulVec (circuitSingleGate .hadamard) i j hij x z
  intro r
  change (circuitPairTransform (hadamardInstruction i j hij) *ᵥ x) z=_ at h
  rw [h]
  cases hz : z i <;> rfl

def toffoliCircuit {w : ℕ} (i j k : Fin w) (hij : i≠j) (hik : i≠k) (hjk : j≠k) : List (CircuitPairInstruction w) :=
  [hadamardInstruction k i hik.symm] ++ controlledControlledZCircuit i j k hij hik hjk ++ [hadamardInstruction k i hik.symm]

def toffoliUpdate {w : ℕ} (i j k : Fin w) (x : Fin w → Bool) : Fin w → Bool :=
  Function.update x k (xor (x i && x j) (x k))

theorem toffoliCircuit_exact {w : ℕ} (i j k : Fin w) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    pairCircuitVector (toffoliCircuit i j k hij hik hjk) x z=x (toffoliUpdate i j k z) := by
  let r : ℂ := (Real.sqrt (1/2) : ℝ)
  have hr : r^2=(1/2 : ℂ) := by
    change ((Real.sqrt (1/2) : ℝ) : ℂ)^2=_
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [toffoliCircuit,pairCircuitVector_append,pairCircuitVector_append]
  have hSingle (a : CircuitPairInstruction w) (v : (Fin w → Bool) → ℂ) :
      pairCircuitVector [a] v=circuitPairTransform a *ᵥ v := rfl
  simp only [hSingle,
    hadamardInstruction_mulVec,controlledControlledZCircuit_exact,Function.update_self,
    Function.update_of_ne hik,Function.update_of_ne hjk,Function.update_idem,toffoliUpdate,← show r = _ from rfl]
  cases ha : z i <;> cases hb : z j <;> cases hc : z k <;>
    simp only [ha,hb,hc,Bool.true_and,Bool.false_and,Bool.and_true,Bool.and_false,Bool.xor_true,
      Bool.xor_false,Bool.not_false,Bool.not_true,Bool.false_eq_true,ite_true,ite_false,one_mul,neg_mul] <;>
    ring_nf <;> rw [hr] <;> ring

def bitFlipCircuit {w : ℕ} (i j : Fin w) (hij : i≠j) : List (CircuitPairInstruction w) :=
  [hadamardInstruction i j hij,phaseInstruction i j hij false,phaseInstruction i j hij false,
    phaseInstruction i j hij false,phaseInstruction i j hij false,hadamardInstruction i j hij]

theorem bitFlipCircuit_exact {w : ℕ} (i j : Fin w) (hij : i≠j)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    pairCircuitVector (bitFlipCircuit i j hij) x z=x (Function.update z i (!z i)) := by
  let r : ℂ := (Real.sqrt (1/2) : ℝ)
  have hr : r^2=(1/2 : ℂ) := by
    change ((Real.sqrt (1/2) : ℝ) : ℂ)^2=_
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [bitFlipCircuit,pairCircuitVector,List.foldl_cons,List.foldl_nil,hadamardInstruction_mulVec,
    phaseInstruction_mulVec,Function.update_self,Function.update_idem, Bool.false_eq_true,ite_true,ite_false,
    one_mul,← show r = _ from rfl]
  cases h : z i <;> simp only [h,Bool.false_eq_true,ite_false,ite_true,Bool.not_false,Bool.not_true]
  all_goals
    have hPhase (u : ℂ) : phaseValue*(phaseValue*(phaseValue*(phaseValue*u)))=-u := by
      calc
        _ = phaseValue^4*u := by ring
        _ = _ := by rw [phaseValue_four,neg_one_mul]
    rw [hPhase]
    ring_nf
    rw [hr]
    ring

def controlledPhaseSquaredCircuit {w : ℕ} (i j : Fin w) (hij : i≠j) (inverse : Bool) :
    List (CircuitPairInstruction w) :=
  [phaseInstruction i j hij inverse,phaseInstruction j i hij.symm inverse,cnotInstruction i j hij,
    phaseInstruction j i hij.symm (!inverse),cnotInstruction i j hij]

theorem controlledPhaseSquaredCircuit_exact {w : ℕ} (i j : Fin w) (hij : i≠j) (inverse : Bool)
    (x : (Fin w → Bool) → ℂ) (z : Fin w → Bool) :
    pairCircuitVector (controlledPhaseSquaredCircuit i j hij inverse) x z =
      (if z i && z j then if inverse then -Complex.I else Complex.I else 1)*x z := by
  simp only [controlledPhaseSquaredCircuit,pairCircuitVector,List.foldl_cons,List.foldl_nil]
  rw [show circuitPairTransform (cnotInstruction i j hij)=wirePairMatrix (circuitAdjacentGate .cnot) i j from rfl]
  simp only [wirePairMatrix_cnot_mulVec hij,Function.comp_apply,phaseInstruction_mulVec,circuitCNOTUpdate_involution hij]
  rw [circuitCNOTUpdate,Function.update_self]
  have hInv : (phaseValue⁻¹)^2=-Complex.I := by rw [inv_pow,phaseValue_sq,Complex.inv_I]
  cases hi : z i <;> cases hj : z j <;> cases inverse <;>
    simp [hi,hj,phaseValue_nonzero,← mul_assoc,← pow_two,phaseValue_sq,hInv]


end
end QMA1D
