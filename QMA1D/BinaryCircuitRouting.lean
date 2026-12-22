import QMA1D.AdjacentCircuitRouting

/-! Charge the index operations and circuit-list construction in the adjacent-wire router. -/

namespace QMA1D

def routeCircuitPairAuxWithWork {w : ℕ} (a : CircuitAdjacentGate) (i : ℕ) :
    (d : ℕ) → i+1+d<w → FiniteAdjacentCircuit w × ℕ
  | 0, h => ([(⟨i,by omega⟩,a)],w+1)
  | d+1, h =>
    let s : Fin (w-1) × CircuitAdjacentGate := (⟨i+1+d,by omega⟩,.swap)
    let R := routeCircuitPairAuxWithWork a i d (by omega)
    (s::(R.1++[s]),R.2+4*(w+1)+R.1.length)

theorem routeCircuitPairAuxWithWork_spec {w : ℕ} (a : CircuitAdjacentGate) (i d : ℕ) (h : i+1+d<w) :
    let R := routeCircuitPairAuxWithWork a i d h
    R.1=routeCircuitPairAux a i d h ∧ R.2≤6*(w+1)*(d+1) := by
  induction d with
  | zero =>
    change _ = _ ∧ w+1≤6*(w+1)*1
    exact ⟨rfl,by omega⟩
  | succ d ih =>
    obtain ⟨he,hc⟩ := ih (by omega)
    have hLen := routeCircuitPairAux_length a i d (by omega : i+1+d<w)
    simp only [routeCircuitPairAuxWithWork,routeCircuitPairAux,he,hLen]
    refine ⟨trivial,?_⟩
    conv_rhs => rw [Nat.mul_succ]
    change (routeCircuitPairAuxWithWork a i d (by omega)).2≤_ at hc
    omega

def routeCircuitPairWithWork {w : ℕ} (a : CircuitAdjacentGate) (i j : Fin w) (h : i<j) :
    FiniteAdjacentCircuit w × ℕ :=
  let R := routeCircuitPairAuxWithWork a i.val (j.val-i.val-1) (by have := j.isLt; have : i.val<j.val := h; omega)
  (R.1,R.2+2*(w+1))

theorem routeCircuitPairWithWork_spec {w : ℕ} (a : CircuitAdjacentGate) (i j : Fin w) (h : i<j) :
    let R := routeCircuitPairWithWork a i j h
    R.1=routeCircuitPair a i j h ∧ R.2≤8*(w+1)^2 := by
  have hJ := j.isLt
  have hI : i.val<j.val := h
  have hD : j.val-i.val-1+1≤w+1 := by omega
  obtain ⟨he,hc⟩ := routeCircuitPairAuxWithWork_spec (w := w) a i.val (j.val-i.val-1) (by omega)
  have hB := Nat.mul_le_mul_left (6*(w+1)) hD
  refine ⟨he,(Nat.add_le_add_right (hc.trans hB) _).trans ?_⟩
  calc
    6*(w+1)*(w+1)+2*(w+1) ≤ 6*(w+1)*(w+1)+2*(w+1)*(w+1) := Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (Nat.succ_pos w)) _
    _ = _ := by ring

def CircuitPairInstruction.routeWithWork {w : ℕ} (a : CircuitPairInstruction w) : FiniteAdjacentCircuit w × ℕ :=
  if h : a.left<a.right then
    let R := routeCircuitPairWithWork a.gate a.left a.right h
    (R.1,R.2+w+1)
  else
    have hr : a.right<a.left := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm a.distinct)
    let S := routeCircuitPairWithWork .swap a.right a.left hr
    let R := routeCircuitPairWithWork a.gate a.right a.left hr
    (S.1++R.1++S.1,S.2+R.2+2*S.1.length+R.1.length+w+1)

theorem CircuitPairInstruction.routeWithWork_spec {w : ℕ} (a : CircuitPairInstruction w) :
    a.routeWithWork.1=a.route ∧ a.routeWithWork.2≤24*(w+1)^2 := by
  unfold CircuitPairInstruction.routeWithWork CircuitPairInstruction.route
  split_ifs with h
  · obtain ⟨he,hc⟩ := routeCircuitPairWithWork_spec a.gate a.left a.right h
    refine ⟨he,?_⟩
    have hW : w+1≤(w+1)^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    exact (Nat.add_le_add_right (Nat.add_le_add_right hc _) _).trans (by omega)
  · let hr : a.right<a.left := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm a.distinct)
    obtain ⟨heS,hcS⟩ := routeCircuitPairWithWork_spec .swap a.right a.left hr
    obtain ⟨heR,hcR⟩ := routeCircuitPairWithWork_spec a.gate a.right a.left hr
    have hS := routeCircuitPair_length .swap a.right a.left hr
    have hR := routeCircuitPair_length a.gate a.right a.left hr
    have hW : w+1≤(w+1)^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    refine ⟨?_,?_⟩
    · change (routeCircuitPairWithWork .swap a.right a.left hr).1++(routeCircuitPairWithWork a.gate a.right a.left hr).1++
        (routeCircuitPairWithWork .swap a.right a.left hr).1=_
      rw [heS,heR]
    · change (routeCircuitPairWithWork .swap a.right a.left hr).2+(routeCircuitPairWithWork a.gate a.right a.left hr).2+
        2*(routeCircuitPairWithWork .swap a.right a.left hr).1.length+
        (routeCircuitPairWithWork a.gate a.right a.left hr).1.length+w+1≤_
      rw [heS,heR]
      omega

def routeCircuitWithWork {w : ℕ} : List (CircuitPairInstruction w) → FiniteAdjacentCircuit w × ℕ
  | [] => ([],1)
  | a::g =>
    let A := a.routeWithWork
    let G := routeCircuitWithWork g
    (A.1++G.1,A.2+G.2+A.1.length+1)

theorem routeCircuitWithWork_spec {w : ℕ} (g : List (CircuitPairInstruction w)) :
    (routeCircuitWithWork g).1=routeCircuit g ∧ (routeCircuitWithWork g).2≤32*(w+1)^2*(g.length+1) := by
  induction g with
  | nil =>
    change _ = _ ∧ 1≤32*(w+1)^2*1
    exact ⟨rfl,Nat.succ_le_iff.mpr (by positivity)⟩
  | cons a g ih =>
    obtain ⟨he,hc⟩ := a.routeWithWork_spec
    have hA := a.route_length
    have hW : w+1≤(w+1)^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    simp only [routeCircuitWithWork,routeCircuit,List.flatMap_cons,he,ih.1,List.length_cons]
    refine ⟨trivial,?_⟩
    conv_rhs => rw [Nat.mul_succ]
    omega

end QMA1D
