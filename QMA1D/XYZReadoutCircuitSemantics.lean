import QMA1D.XYZMeasuredVerifierSize

/-! The emitted single-site gates implement the product basis used by the measured verifier. -/

namespace QMA1D

open Matrix

noncomputable section

def xyzSingleReadoutGate {n : ℕ} (g : Fin n × CircuitSingleGate) : Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ :=
  siteTensor (fun j => if j=g.1 then circuitSingleGate g.2 else 1)

def readoutGatesAtSite {n : ℕ} (i : Fin n) (gs : List (Fin n × CircuitSingleGate)) : List CircuitSingleGate :=
  gs.filterMap fun (j,g) => if i=j then some g else none

def xyzSingleReadoutCircuit {n : ℕ} (gs : List (Fin n × CircuitSingleGate)) : Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ :=
  gs.foldl (fun V g => xyzSingleReadoutGate g*V) 1

theorem xyzSingleReadoutCircuit_product {n : ℕ} (gs : List (Fin n × CircuitSingleGate)) :
    xyzSingleReadoutCircuit gs=siteTensor (fun j => singleWireCircuitMatrix (readoutGatesAtSite j gs)) := by
  have h (A : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
      gs.foldl (fun V g => xyzSingleReadoutGate g*V) (siteTensor A)=
        siteTensor (fun j => (readoutGatesAtSite j gs).foldl (fun V g => circuitSingleGate g*V) (A j)) := by
    induction gs generalizing A with
    | nil => rfl
    | cons g gs ih =>
      rw [List.foldl_cons,xyzSingleReadoutGate,siteTensor_mul,ih]
      congr 1
      funext j
      rcases g with ⟨i,g⟩
      by_cases hj : j=i
      · simp [readoutGatesAtSite,hj]
      · simp [readoutGatesAtSite,hj]
  unfold xyzSingleReadoutCircuit singleWireCircuitMatrix
  rw [← siteTensor_one (ι := fun _ : Fin n => Fin 2)]
  exact h _

private theorem readoutGatesAtSite_append {n : ℕ} (j : Fin n) (gs hs : List (Fin n × CircuitSingleGate)) :
    readoutGatesAtSite j (gs++hs)=readoutGatesAtSite j gs++readoutGatesAtSite j hs := List.filterMap_append ..

private theorem readoutGatesAtSite_map {n : ℕ} (j i : Fin n) (gs : List CircuitSingleGate) :
    readoutGatesAtSite j (gs.map (fun g => (i,g)))=if j=i then gs else [] := by
  induction gs with
  | nil => simp [readoutGatesAtSite]
  | cons g gs ih =>
    unfold readoutGatesAtSite at ih
    simp only [List.map_cons,readoutGatesAtSite,List.filterMap_cons]
    by_cases h : j=i <;> simp [h,ih]

theorem xyzTermReadoutGates_atSite {n : ℕ} (t : XYZPauliTerm n) (j : Fin n) :
    readoutGatesAtSite j (xyzTermReadoutGates t)=(xyzTermWord t j).elim [] pauliReadoutGates := by
  rcases t with _|⟨e,a⟩|⟨i,a⟩
  · rfl
  · let l := bondLeft e
    let r := bondRight e
    have h : l≠r := fun h => by have h := congrArg Fin.val h; change e.val=e.val+1 at h; omega
    simp only [xyzTermReadoutGates,xyzTermReadoutSites,xyzTermWord,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    change readoutGatesAtSite j ((pauliReadoutGates a).map (fun g => (l,g)) ++
      (pauliReadoutGates a).map (fun g => (r,g)))=(if j=l ∨ j=r then some a else none).elim [] pauliReadoutGates
    rw [readoutGatesAtSite_append,readoutGatesAtSite_map,readoutGatesAtSite_map]
    by_cases hl : j=l <;> by_cases hr : j=r
    · exact (h (hl.symm.trans hr)).elim
    · simp [hl,hr,h]
    · simp [hl,hr,h.symm]
    · simp [hl,hr]
  · simp only [xyzTermReadoutGates,xyzTermReadoutSites,xyzTermWord,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    rw [readoutGatesAtSite_map]
    split_ifs <;> rfl

theorem xyzTermReadoutCircuit_exact {n : ℕ} (t : XYZPauliTerm n) :
    xyzSingleReadoutCircuit (xyzTermReadoutGates t)=(pauliWordReadoutBasis (xyzTermWord t))ᴴ := by
  rw [xyzSingleReadoutCircuit_product,pauliWordReadoutBasis,siteTensor_conjTranspose]
  congr 1
  funext j
  rw [xyzTermReadoutGates_atSite]
  cases h : xyzTermWord t j
  · simp [singleWireCircuitMatrix]
  · exact pauliReadoutGates_exact _

theorem xyzTermReadoutCircuit_effect {n : ℕ} (t : XYZPauliTerm n) (neg : Bool) :
    let U := xyzSingleReadoutCircuit (xyzTermReadoutGates t)
    Uᴴ*Matrix.diagonal (fun x => if xor neg (xyzTermReadoutParity t x) then 1 else 0)*U=
      (XYZMeasurementCommand.measure t neg).effect := by
  intro U
  rw [show U=(pauliWordReadoutBasis (xyzTermWord t))ᴴ from xyzTermReadoutCircuit_exact t,Matrix.conjTranspose_conjTranspose]
  rfl

end
end QMA1D
