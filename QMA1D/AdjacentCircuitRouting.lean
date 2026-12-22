import QMA1D.HNNDyadicSchedule
import QMA1D.HNNWireScheduleProof
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! Move an ordered pair of circuit wires together using adjacent swaps, and undo the moves. -/

namespace QMA1D

open Matrix

def adjacentCircuitBond {w : ℕ} (j : Fin (w-1)) : Fin w :=
  ⟨j.val,by have := j.isLt; omega⟩

def adjacentCircuitRight {w : ℕ} (j : Fin (w-1)) : Fin w :=
  ⟨j.val+1,by have := j.isLt; omega⟩

def circuitBitsIndex (x y : Bool) : Fin 4 :=
  ⟨2*x.toNat+y.toNat,by cases x <;> cases y <;> decide⟩

noncomputable section

def wirePairMatrix {w : ℕ} (G : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin w) :
    Matrix (Fin w → Bool) (Fin w → Bool) ℂ :=
  Matrix.of fun y x => if ∀ k : Fin w, k≠i → k≠j → y k=x k then
    G (circuitBitsIndex (y i) (y j)) (circuitBitsIndex (x i) (x j)) else 0

private theorem adjacentCircuit_spectators {w : ℕ} (e : Fin (w-1)) (y x : Fin w → Bool) :
    (List.ofFn y).take e.val=(List.ofFn x).take e.val ∧
        (List.ofFn y).drop (e.val+2)=(List.ofFn x).drop (e.val+2) ↔
      ∀ k : Fin w, k≠adjacentCircuitBond e → k≠adjacentCircuitRight e → y k=x k := by
  constructor
  · intro ⟨hl,hr⟩ k hi hj
    have hki : k.val≠e.val := fun h => hi (Fin.ext h)
    have hkj : k.val≠e.val+1 := fun h => hj (Fin.ext h)
    by_cases h : k.val<e.val
    · have hY : k.val<((List.ofFn y).take e.val).length := by simp; omega
      have hX : k.val<((List.ofFn x).take e.val).length := by simp; omega
      have he := List.getElem_of_eq hl hY
      simpa only [List.getElem_take,List.getElem_ofFn] using he
    · have hY : k.val-(e.val+2)<((List.ofFn y).drop (e.val+2)).length := by simp; omega
      have he := List.getElem_of_eq hr hY
      simp only [List.getElem_drop,List.getElem_ofFn] at he
      convert he using 2 <;> apply Fin.ext <;> simp <;> omega
  · intro h
    constructor
    · apply List.ext_get
      · simp
      · intro k hy hx
        have hK : k<min e.val w := by simpa using hy
        simp only [List.get_eq_getElem,List.getElem_take,List.getElem_ofFn]
        exact h ⟨k,by omega⟩ (fun he => by have hh : k=e.val := congrArg Fin.val he; omega)
          (fun he => by have hh : k=e.val+1 := congrArg Fin.val he; omega)
    · apply List.ext_get
      · simp
      · intro k hy hx
        have hK : k<w-(e.val+2) := by simpa using hy
        simp only [List.get_eq_getElem,List.getElem_drop,List.getElem_ofFn]
        exact h ⟨e.val+2+k,by omega⟩ (fun he => by have hh : e.val+2+k=e.val := congrArg Fin.val he; omega)
          (fun he => by have hh : e.val+2+k=e.val+1 := congrArg Fin.val he; omega)

theorem wirePairMatrix_adjacent {w : ℕ} (G : Matrix (Fin 4) (Fin 4) ℂ) (e : Fin (w-1)) :
    wirePairMatrix G (adjacentCircuitBond e) (adjacentCircuitRight e)=hnnWireAdjacentMatrix G e.val := by
  have hIdx (x : Fin w → Bool) : hnnWireGateIndex (List.ofFn x) e.val=
      circuitBitsIndex (x (adjacentCircuitBond e)) (x (adjacentCircuitRight e)) := by
    have h₀ : e.val<w := (adjacentCircuitBond e).isLt
    have h₁ : e.val+1<w := (adjacentCircuitRight e).isLt
    apply Fin.ext
    simp only [hnnWireGateIndex,circuitBitsIndex,List.getElem?_ofFn,adjacentCircuitBond,
      adjacentCircuitRight,dif_pos h₀,dif_pos h₁,Option.getD_some]
  ext y x : 1
  simp only [wirePairMatrix,hnnWireAdjacentMatrix,Matrix.of_apply,hnnAdjacentWireGate,
    hIdx,adjacentCircuit_spectators]

theorem wirePairMatrix_one {w : ℕ} {i j : Fin w} (h : i≠j) :
    wirePairMatrix 1 i j=1 := by
  ext y x : 1
  have hi (a b c d : Bool) : circuitBitsIndex a b=circuitBitsIndex c d ↔ a=c ∧ b=d := by
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  simp only [wirePairMatrix,Matrix.of_apply,Matrix.one_apply,hi]
  by_cases hs : ∀ k : Fin w, k≠i → k≠j → y k=x k
  · have he : y i=x i ∧ y j=x j ↔ y=x := by
      constructor
      · rintro ⟨hi,hj⟩
        funext k
        by_cases hki : k=i
        · rwa [hki]
        by_cases hkj : k=j
        · rwa [hkj]
        exact hs k hki hkj
      · rintro rfl
        simp
    rw [if_pos hs]
    simp only [he]
  · have he : y≠x := fun h => hs (by subst y; simp)
    rw [if_neg hs,if_neg he]

theorem hnnWireInstructionMatrix_pair {w : ℕ} (e : Fin (w-1)) (G : Matrix (Fin 4) (Fin 4) ℂ) :
    hnnWireInstructionMatrix (e,G)=wirePairMatrix G (adjacentCircuitBond e) (adjacentCircuitRight e) := by
  unfold hnnWireInstructionMatrix
  split_ifs with h
  · change G=1 at h
    rw [h,wirePairMatrix_one (by intro h; have := congrArg Fin.val h; simp [adjacentCircuitBond,adjacentCircuitRight] at this)]
  · exact (wirePairMatrix_adjacent G e).symm

def wirePermutation {w : ℕ} (s : Equiv.Perm (Fin w)) : Equiv.Perm (Fin w → Bool) where
  toFun x := x ∘ s
  invFun x := x ∘ s.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private theorem wirePairMatrix_perm {w : ℕ} (G : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin w)
    (s : Equiv.Perm (Fin w)) (y x : Fin w → Bool) :
    wirePairMatrix G i j (wirePermutation s y) (wirePermutation s x) =
      wirePairMatrix G (s i) (s j) y x := by
  have h : (∀ k : Fin w, k≠i → k≠j → y (s k)=x (s k)) ↔
      ∀ k : Fin w, k≠s i → k≠s j → y k=x k := by
    constructor
    · intro h k hi hj
      simpa using h (s.symm k) (fun he => hi (by simp [← he])) (fun he => hj (by simp [← he]))
    · intro h k hi hj
      exact h (s k) (fun he => hi (s.injective he)) (fun he => hj (s.injective he))
  simp only [wirePairMatrix,Matrix.of_apply,wirePermutation,Equiv.coe_fn_mk,Function.comp_apply,h]

theorem wirePairMatrix_conjugation {w : ℕ} (G : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin w)
    (s : Equiv.Perm (Fin w)) (v : (Fin w → Bool) → ℂ) :
    (wirePairMatrix G i j *ᵥ (v ∘ wirePermutation s.symm)) ∘ wirePermutation s =
      wirePairMatrix G (s i) (s j) *ᵥ v := by
  funext y
  simp only [Function.comp_apply,Matrix.mulVec, dotProduct]
  refine (Fintype.sum_equiv (wirePermutation s).symm _ _ ?_)
  intro x
  have he : wirePermutation s ((wirePermutation s).symm x)=x := Equiv.apply_symm_apply _ _
  rw [← wirePairMatrix_perm G i j s y ((wirePermutation s).symm x),he]
  rfl

theorem wirePairMatrix_swap {w : ℕ} {i j : Fin w} (hij : i≠j) :
    wirePairMatrix (circuitAdjacentGate .swap) i j=(wirePermutation (Equiv.swap i j)).permMatrix ℂ := by
  ext y x : 1
  have hb (a b c d : Bool) : circuitAdjacentGate .swap (circuitBitsIndex a b) (circuitBitsIndex c d)=
      if b=c ∧ a=d then 1 else 0 := by
    cases a <;> cases b <;> cases c <;> cases d <;> rfl
  have ha : wirePermutation (Equiv.swap i j) y=x ↔
      (∀ k : Fin w, k≠i → k≠j → y k=x k) ∧ (y j=x i ∧ y i=x j) := by
    constructor
    · intro h
      constructor
      · intro k hi hj
        have hK := congrFun h k
        simpa [wirePermutation,Equiv.swap_apply_of_ne_of_ne hi hj] using hK
      · constructor
        · simpa [wirePermutation] using congrFun h i
        · simpa [wirePermutation] using congrFun h j
    · rintro ⟨h,hi,hj⟩
      funext k
      by_cases hI : k=i
      · subst k
        simpa [wirePermutation] using hi
      by_cases hJ : k=j
      · subst k
        simpa [wirePermutation] using hj
      simpa [wirePermutation,Equiv.swap_apply_of_ne_of_ne hI hJ] using h k hI hJ
  simp only [wirePairMatrix,Matrix.of_apply,hb,Equiv.Perm.permMatrix,PEquiv.toMatrix_apply,Equiv.toPEquiv_apply,
    Option.some_inj,ha]
  split <;> simp_all

end

/-- Move the right endpoint toward the left endpoint until both wires are adjacent. -/
def routeCircuitPairAux {w : ℕ} (a : CircuitAdjacentGate) (i : ℕ) :
    (d : ℕ) → i+1+d<w → FiniteAdjacentCircuit w
  | 0, h => [(⟨i,by omega⟩,a)]
  | d+1, h =>
    let s : Fin (w-1) × CircuitAdjacentGate := (⟨i+1+d,by omega⟩,.swap)
    s :: (routeCircuitPairAux a i d (by omega) ++ [s])

def routeCircuitPair {w : ℕ} (a : CircuitAdjacentGate) (i j : Fin w) (h : i<j) :
    FiniteAdjacentCircuit w :=
  routeCircuitPairAux a i.val (j.val-i.val-1) (by have := j.isLt; have : i.val<j.val := h; omega)

theorem routeCircuitPairAux_length {w : ℕ} (a : CircuitAdjacentGate) (i d : ℕ) (h : i+1+d<w) :
    (routeCircuitPairAux a i d h).length=2*d+1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [routeCircuitPairAux,List.length_cons,List.length_append,ih]
    simp
    omega

noncomputable section

private theorem hnnEvaluateExactCircuit_append {w : ℕ} (g g' : FiniteAdjacentCircuit w)
    (v : EuclideanSpace ℂ (Fin w → Bool)) :
    hnnEvaluateAdjacentCircuit (hnnExactAdjacentCircuit (g++g')) v =
      hnnEvaluateAdjacentCircuit (hnnExactAdjacentCircuit g')
        (hnnEvaluateAdjacentCircuit (hnnExactAdjacentCircuit g) v) := by
  simp only [hnnExactAdjacentCircuit,List.map_append,hnnEvaluateAdjacentCircuit,List.foldl_append]

private theorem hnnEvaluateExactCircuit_single {w : ℕ} (e : Fin (w-1)) (a : CircuitAdjacentGate)
    (v : EuclideanSpace ℂ (Fin w → Bool)) :
    (hnnEvaluateAdjacentCircuit (hnnExactAdjacentCircuit [(e,a)]) v).ofLp =
      wirePairMatrix (circuitAdjacentGate a) (adjacentCircuitBond e) (adjacentCircuitRight e) *ᵥ v.ofLp := by
  change hnnWireInstructionMatrix (e,circuitAdjacentGate a) *ᵥ v.ofLp=_
  rw [hnnWireInstructionMatrix_pair]

theorem routeCircuitPairAux_exact {w : ℕ} (a : CircuitAdjacentGate) (i d : ℕ) (h : i+1+d<w)
    (v : EuclideanSpace ℂ (Fin w → Bool)) :
    (hnnEvaluateAdjacentCircuit (hnnExactAdjacentCircuit (routeCircuitPairAux a i d h)) v).ofLp =
      wirePairMatrix (circuitAdjacentGate a) ⟨i,by omega⟩ ⟨i+1+d,h⟩ *ᵥ v.ofLp := by
  induction d generalizing v with
  | zero =>
    rw [routeCircuitPairAux,hnnEvaluateExactCircuit_single]
    rfl
  | succ d ih =>
    let e : Fin (w-1) := ⟨i+1+d,by omega⟩
    let l := adjacentCircuitBond e
    let r := adjacentCircuitRight e
    let s := Equiv.swap l r
    have hlr : l≠r := fun he => by
      have hh := congrArg Fin.val he
      change i+1+d=i+1+d+1 at hh
      omega
    have hil : (⟨i,by omega⟩ : Fin w)≠l := fun he => by
      have hh := congrArg Fin.val he
      change i=i+1+d at hh
      omega
    have hir : (⟨i,by omega⟩ : Fin w)≠r := fun he => by
      have hh := congrArg Fin.val he
      change i=i+1+d+1 at hh
      omega
    change (hnnEvaluateAdjacentCircuit (hnnExactAdjacentCircuit
      ([(e,.swap)] ++ (routeCircuitPairAux a i d (by omega)++[(e,.swap)]))) v).ofLp=_
    rw [hnnEvaluateExactCircuit_append,hnnEvaluateExactCircuit_append,hnnEvaluateExactCircuit_single,
      wirePairMatrix_swap hlr,Matrix.permMatrix_mulVec,ih (by omega),
      hnnEvaluateExactCircuit_single,wirePairMatrix_swap hlr,Matrix.permMatrix_mulVec]
    have hs : s.symm=s := by simp [s]
    change (wirePairMatrix (circuitAdjacentGate a) ⟨i,by omega⟩ l *ᵥ
      (v.ofLp ∘ wirePermutation s)) ∘ wirePermutation s =
        wirePairMatrix (circuitAdjacentGate a) ⟨i,by omega⟩ r *ᵥ v.ofLp
    conv_lhs => arg 1; arg 2; rw [← hs]
    rw [wirePairMatrix_conjugation,show s (⟨i,by omega⟩ : Fin w)=⟨i,by omega⟩
      from Equiv.swap_apply_of_ne_of_ne hil hir,show s l=r from Equiv.swap_apply_left l r]

theorem routeCircuitPair_exact {w : ℕ} (a : CircuitAdjacentGate) (i j : Fin w) (h : i<j)
    (v : EuclideanSpace ℂ (Fin w → Bool)) :
    (hnnEvaluateAdjacentCircuit (hnnExactAdjacentCircuit (routeCircuitPair a i j h)) v).ofLp =
      wirePairMatrix (circuitAdjacentGate a) i j *ᵥ v.ofLp := by
  rw [routeCircuitPair,routeCircuitPairAux_exact]
  have h' : i.val<j.val := h
  have he : i.val+1+(j.val-i.val-1)=j.val := by omega
  congr 2
  exact Fin.ext he

theorem routeCircuitPair_length {w : ℕ} (a : CircuitAdjacentGate) (i j : Fin w) (h : i<j) :
    (routeCircuitPair a i j h).length≤2*w := by
  rw [routeCircuitPair,routeCircuitPairAux_length]
  have := j.isLt
  omega

end

structure CircuitPairInstruction (w : ℕ) where
  left : Fin w
  right : Fin w
  distinct : left≠right
  gate : CircuitAdjacentGate

def CircuitPairInstruction.route {w : ℕ} (a : CircuitPairInstruction w) : FiniteAdjacentCircuit w :=
  if h : a.left<a.right then routeCircuitPair a.gate a.left a.right h
  else
    have hr : a.right<a.left := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm a.distinct)
    let swap := routeCircuitPair .swap a.right a.left hr
    swap ++ routeCircuitPair a.gate a.right a.left hr ++ swap

def routeCircuit {w : ℕ} (g : List (CircuitPairInstruction w)) : FiniteAdjacentCircuit w :=
  g.flatMap CircuitPairInstruction.route

theorem CircuitPairInstruction.route_length {w : ℕ} (a : CircuitPairInstruction w) :
    a.route.length≤6*w := by
  unfold CircuitPairInstruction.route
  split
  · exact (routeCircuitPair_length ..).trans (by omega)
  · simp only [List.length_append]
    have hs := routeCircuitPair_length .swap a.right a.left
      (lt_of_le_of_ne (le_of_not_gt ‹¬a.left<a.right›) (Ne.symm a.distinct))
    have hg := routeCircuitPair_length a.gate a.right a.left
      (lt_of_le_of_ne (le_of_not_gt ‹¬a.left<a.right›) (Ne.symm a.distinct))
    omega

theorem routeCircuit_length {w : ℕ} (g : List (CircuitPairInstruction w)) :
    (routeCircuit g).length≤(6*w)*g.length := by
  induction g with
  | nil => simp [routeCircuit]
  | cons a g ih =>
    rw [routeCircuit,List.flatMap_cons,List.length_append,← routeCircuit,List.length_cons,Nat.mul_succ]
    exact (add_le_add a.route_length ih).trans_eq (Nat.add_comm ..)

noncomputable section

def evalPairCircuit {w : ℕ} (g : List (CircuitPairInstruction w)) (v : EuclideanSpace ℂ (Fin w → Bool)) :
    EuclideanSpace ℂ (Fin w → Bool) :=
  g.foldl (fun x a => WithLp.toLp 2 (wirePairMatrix (circuitAdjacentGate a.gate) a.left a.right *ᵥ x.ofLp)) v

theorem CircuitPairInstruction.route_exact {w : ℕ} (a : CircuitPairInstruction w)
    (v : EuclideanSpace ℂ (Fin w → Bool)) :
    (hnnEvaluateAdjacentCircuit (hnnExactAdjacentCircuit a.route) v).ofLp =
      wirePairMatrix (circuitAdjacentGate a.gate) a.left a.right *ᵥ v.ofLp := by
  unfold CircuitPairInstruction.route
  split
  · exact routeCircuitPair_exact _ _ _ _ _
  · rw [hnnEvaluateExactCircuit_append,hnnEvaluateExactCircuit_append,routeCircuitPair_exact,
      wirePairMatrix_swap (Ne.symm a.distinct),Matrix.permMatrix_mulVec,routeCircuitPair_exact,
      routeCircuitPair_exact,wirePairMatrix_swap (Ne.symm a.distinct),Matrix.permMatrix_mulVec]
    let s := Equiv.swap a.right a.left
    have hs : s.symm=s := by simp [s]
    change (wirePairMatrix (circuitAdjacentGate a.gate) a.right a.left *ᵥ
      (v.ofLp ∘ wirePermutation s)) ∘ wirePermutation s = _
    conv_lhs => arg 1; arg 2; rw [← hs]
    rw [wirePairMatrix_conjugation,show s a.right=a.left from Equiv.swap_apply_left ..,
      show s a.left=a.right from Equiv.swap_apply_right ..]

theorem routeCircuit_exact {w : ℕ} (g : List (CircuitPairInstruction w)) (v : EuclideanSpace ℂ (Fin w → Bool)) :
    hnnEvaluateAdjacentCircuit (hnnExactAdjacentCircuit (routeCircuit g)) v = evalPairCircuit g v := by
  induction g generalizing v with
  | nil => rfl
  | cons a g ih =>
    rw [routeCircuit,List.flatMap_cons,← routeCircuit,hnnEvaluateExactCircuit_append,ih]
    simp only [evalPairCircuit,List.foldl_cons]
    congr 1
    exact (WithLp.ofLp_injective 2) (a.route_exact v)

end
end QMA1D
