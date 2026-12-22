import QMA1D.ReversibleThresholdRow

/-! A quadratic-size reversible threshold count for amplified measurement outcomes. -/

namespace QMA1D

def thresholdCounterValues (count : ℕ) : ℕ → ℕ → List Bool
  | _, 0 => []
  | start, n+1 => decide (start≤count)::thresholdCounterValues count (start+1) n

theorem thresholdRowValues_counter (bit : Bool) (count start n : ℕ) :
    thresholdRowValues bit (decide (start≤count)) (thresholdCounterValues count (start+1) n)=
      thresholdCounterValues (count+bit.toNat) (start+1) n := by
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [thresholdCounterValues,thresholdRowValues,ih (start+1)]
    congr 1
    cases bit <;> simp only [Bool.toNat_false,Bool.toNat_true,Nat.add_zero,Bool.false_and,Bool.true_and,Bool.or_false]
    by_cases h₀ : start≤count <;> by_cases h₁ : start+1≤count <;>
      by_cases h₂ : start+1≤count+1 <;> simp_all <;> omega

def compileThresholdCount (one : ℕ) : List ℕ → List ℕ → ℕ → ReversibleThresholdRow
  | [], row, w => ⟨[],row,w⟩
  | bit::bits, row, w =>
    let R := compileThresholdRow bit one row w
    let T := compileThresholdCount one bits R.outputs R.next
    ⟨R.gates++T.gates,T.outputs,T.next⟩

theorem compileThresholdCount_size (one : ℕ) (bits row : List ℕ) (w : ℕ) :
    let R := compileThresholdCount one bits row w
    R.next=w+5*(bits.length*row.length) ∧ R.gates.length≤15*(bits.length*row.length) ∧
      R.outputs.length=row.length := by
  induction bits generalizing row w with
  | nil => simp [compileThresholdCount]
  | cons bit bits ih =>
    let R := compileThresholdRow bit one row w
    let T := compileThresholdCount one bits R.outputs R.next
    obtain ⟨hR,hG,hO⟩ := compileThresholdRow_size bit one row w
    obtain ⟨hT,hTG,hTO⟩ := ih R.outputs R.next
    change R.next=w+5*row.length at hR
    change R.gates.length≤15*row.length at hG
    change R.outputs.length=row.length at hO
    change T.next=R.next+5*(bits.length*R.outputs.length) at hT
    change T.gates.length≤15*(bits.length*R.outputs.length) at hTG
    change T.outputs.length=R.outputs.length at hTO
    change T.next=w+5*((bits.length+1)*row.length) ∧
      (R.gates++T.gates).length≤15*((bits.length+1)*row.length) ∧ T.outputs.length=row.length
    rw [hO] at hT hTG hTO
    rw [List.length_append,Nat.add_mul,one_mul,Nat.mul_add,Nat.mul_add]
    exact ⟨by omega,by omega,hTO⟩

theorem compileThresholdCount_spec (one : ℕ) (bits row : List ℕ) (w : ℕ)
    (hOne : one<w) (hBits : ∀ i∈bits, i<w) (hRow : ∀ i∈row, i<w) :
    let P := compileThresholdCount one bits row w
    w≤P.next ∧ (∀ i∈P.outputs, i<P.next) ∧ (∀ g∈P.gates, g.valid P.next) ∧
    ∀ x : ℕ → Bool, x one=true → (∀ i≥w, x i=false) → ∀ c : ℕ,
      row.map x=thresholdCounterValues c 1 row.length →
      let y := reversibleBitCircuitRun P.gates x
      P.outputs.map y = thresholdCounterValues (c+((bits.map x).map Bool.toNat).sum) 1 row.length ∧
        (∀ i<w, y i=x i) ∧ ∀ i≥P.next, y i=x i := by
  induction bits generalizing row w with
  | nil => simpa [compileThresholdCount,reversibleBitCircuitRun] using hRow
  | cons bit bits ih =>
    let R := compileThresholdRow bit one row w
    let T := compileThresholdCount one bits R.outputs R.next
    have hBit := hBits bit (List.mem_cons_self ..)
    have hBelow (i : ℕ) (hi : i∈bits) : i<w := hBits i (List.mem_cons_of_mem _ hi)
    obtain ⟨hRN,hRO,hRG,hRS⟩ := compileThresholdRow_spec bit one row w hBit hOne hRow
    change w≤R.next at hRN
    change ∀ i : ℕ, i ∈ R.outputs → w ≤ i ∧ i < R.next at hRO
    change ∀ g∈R.gates, g.valid R.next at hRG
    obtain ⟨hTN,hTO,hTG,hTS⟩ := ih R.outputs R.next (hOne.trans_le hRN)
      (fun i hi => (hBelow i hi).trans_le hRN) (fun i hi => (hRO i hi).2)
    change R.next≤T.next at hTN
    change ∀ i∈T.outputs, i<T.next at hTO
    change ∀ g∈T.gates, g.valid T.next at hTG
    refine ⟨hRN.trans hTN,hTO,?_,?_⟩
    · change ∀ g∈R.gates++T.gates, g.valid T.next
      intro g hg
      rcases List.mem_append.mp hg with hg|hg
      · exact ReversibleBitGate.valid_mono hTN (hRG _ hg)
      · exact hTG _ hg
    · intro x hx hZero c hC
      let X := reversibleBitCircuitRun R.gates x
      let Y := reversibleBitCircuitRun T.gates X
      obtain ⟨hRX,hRL,hRH⟩ := hRS x hZero
      change R.outputs.map X=thresholdRowValues (x bit) (x one) (row.map x) at hRX
      change ∀ i<w, X i=x i at hRL
      change ∀ i≥R.next, X i=x i at hRH
      have hO : R.outputs.length=row.length := (compileThresholdRow_size bit one row w).2.2
      have hX : R.outputs.map X=thresholdCounterValues (c+(x bit).toNat) 1 R.outputs.length := by
        rw [hRX,hx,hC,hO]
        exact thresholdRowValues_counter _ _ 0 _
      have hXZ (i : ℕ) (hi : R.next ≤ i) : X i=false := (hRH i hi).trans (hZero i (hRN.trans hi))
      obtain ⟨hTY,hTL,hTH⟩ := hTS X ((hRL one hOne).trans hx) hXZ _ hX
      change T.outputs.map Y=thresholdCounterValues (c+(x bit).toNat+((bits.map X).map Bool.toNat).sum) 1 R.outputs.length at hTY
      change ∀ i<R.next, Y i=X i at hTL
      change ∀ i≥T.next, Y i=X i at hTH
      have he : reversibleBitCircuitRun (R.gates++T.gates) x=Y := List.foldl_append ..
      change T.outputs.map (reversibleBitCircuitRun (R.gates++T.gates) x) = _ ∧
        (∀ i<w, reversibleBitCircuitRun (R.gates++T.gates) x i=x i) ∧
        ∀ i≥T.next, reversibleBitCircuitRun (R.gates++T.gates) x i=x i
      rw [he]
      refine ⟨?_,fun i hi => (hTL i (hi.trans_le hRN)).trans (hRL i hi),
        fun i hi => (hTH i hi).trans (hRH i (hTN.trans hi))⟩
      have hMap : bits.map X=bits.map x := List.map_congr_left (fun i hi => hRL i (hBelow i hi))
      rw [hTY,hMap,hO,List.map_cons,List.map_cons,List.sum_cons,Nat.add_assoc]

end QMA1D
