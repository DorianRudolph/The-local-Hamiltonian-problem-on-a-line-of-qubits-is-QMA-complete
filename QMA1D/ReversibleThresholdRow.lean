import QMA1D.ReversibleBooleanFormula

/-! One update of a threshold counter, with shared Boolean registers. -/

namespace QMA1D

structure ReversibleThresholdRow where
  gates : List ReversibleBitGate
  outputs : List ℕ
  next : ℕ

def thresholdRowValues (bit : Bool) : Bool → List Bool → List Bool
  | _, [] => []
  | lo, hi::tail => (hi || (bit && lo))::thresholdRowValues bit hi tail

def thresholdRowFormula (bit lo hi : ℕ) : BooleanFormula :=
  .or (.input hi) (.and (.input bit) (.input lo))

def compileThresholdRow (bit : ℕ) : ℕ → List ℕ → ℕ → ReversibleThresholdRow
  | _, [], w => ⟨[],[],w⟩
  | lo, hi::tail, w =>
    let P := (thresholdRowFormula bit lo hi).compileReversible w
    let R := compileThresholdRow bit hi tail P.next
    ⟨P.gates++R.gates,P.result::R.outputs,R.next⟩

theorem compileThresholdRow_size (bit lo : ℕ) (row : List ℕ) (w : ℕ) :
    let R := compileThresholdRow bit lo row w
    R.next=w+5*row.length ∧ R.gates.length≤15*row.length ∧ R.outputs.length=row.length := by
  induction row generalizing lo w with
  | nil => simp [compileThresholdRow]
  | cons hi tail ih =>
    let P := (thresholdRowFormula bit lo hi).compileReversible w
    obtain ⟨hP,hG⟩ := (thresholdRowFormula bit lo hi).compileReversible_size w
    change P.next=w+5 at hP
    change P.gates.length≤15 at hG
    obtain ⟨hN,hT,hO⟩ := ih hi P.next
    change (compileThresholdRow bit hi tail P.next).next=w+5*(tail.length+1) ∧
      (P.gates++(compileThresholdRow bit hi tail P.next).gates).length≤15*(tail.length+1) ∧
      (compileThresholdRow bit hi tail P.next).outputs.length+1=tail.length+1
    rw [List.length_append]
    change (compileThresholdRow bit hi tail P.next).next=w+5*(tail.length+1) ∧
      (P.gates.length+(compileThresholdRow bit hi tail P.next).gates.length)≤15*(tail.length+1) ∧
      (compileThresholdRow bit hi tail P.next).outputs.length+1=tail.length+1
    exact ⟨by omega,by omega,congrArg (·+1) hO⟩

theorem compileThresholdRow_spec (bit lo : ℕ) (row : List ℕ) (w : ℕ)
    (hb : bit<w) (hl : lo<w) (hr : ∀ i∈row, i<w) :
    let R := compileThresholdRow bit lo row w
    w ≤ R.next ∧ (∀ i : ℕ, i ∈ R.outputs → w ≤ i ∧ i < R.next) ∧
    (∀ g ∈ R.gates, g.valid R.next) ∧
    ∀ x : ℕ → Bool, (∀ i≥w, x i=false) →
      let y := reversibleBitCircuitRun R.gates x
      R.outputs.map y = thresholdRowValues (x bit) (x lo) (row.map x) ∧
        (∀ i<w, y i=x i) ∧ ∀ i≥R.next, y i=x i := by
  induction row generalizing lo w with
  | nil => simp [compileThresholdRow,reversibleBitCircuitRun,thresholdRowValues]
  | cons hi tail ih =>
    let P := (thresholdRowFormula bit lo hi).compileReversible w
    let R := compileThresholdRow bit hi tail P.next
    have hh := hr hi (List.mem_cons_self ..)
    have hF : (thresholdRowFormula bit lo hi).inputsBelow w := ⟨hh,hb,hl⟩
    obtain ⟨hPR,hPN,hPG,hPS⟩ := (thresholdRowFormula bit lo hi).compileReversible_spec w hF
    change w≤P.result at hPR
    change P.result<P.next at hPN
    change ∀ g∈P.gates, g.valid P.next at hPG
    obtain ⟨hRN,hRO,hRG,hRS⟩ := ih hi P.next (by omega) (by omega)
      (fun i hi => (hr i (List.mem_cons_of_mem _ hi)).trans (by omega))
    change P.next≤R.next at hRN
    change ∀ i∈R.outputs, P.next ≤ i ∧ i < R.next at hRO
    change ∀ g∈R.gates, g.valid R.next at hRG
    change w ≤ R.next ∧ (∀ i : ℕ, i ∈ P.result::R.outputs → w ≤ i ∧ i < R.next) ∧
      (∀ g∈P.gates++R.gates, g.valid R.next) ∧ _
    refine ⟨by omega,?_,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hm
      · exact ⟨hPR,by omega⟩
      · obtain ⟨a,b⟩ := hRO i hm
        exact ⟨by omega,b⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg|hg
      · exact ReversibleBitGate.valid_mono hRN (hPG g hg)
      · exact hRG g hg
    · intro x hx
      let X := reversibleBitCircuitRun P.gates x
      let Y := reversibleBitCircuitRun R.gates X
      obtain ⟨hPX,hPL,hPH⟩ := hPS x hx
      change X P.result=(thresholdRowFormula bit lo hi).eval x at hPX
      change ∀ i<w, X i=x i at hPL
      change ∀ i≥P.next, X i=x i at hPH
      obtain ⟨hRX,hRL,hRH⟩ := hRS X (fun i hi => (hPH i hi).trans (hx i (by omega)))
      change ∀ i<P.next, Y i=X i at hRL
      change ∀ i≥R.next, Y i=X i at hRH
      have hY : reversibleBitCircuitRun (P.gates++R.gates) x=Y := List.foldl_append ..
      change (P.result::R.outputs).map (reversibleBitCircuitRun (P.gates++R.gates) x)=_ ∧
        (∀ i<w, reversibleBitCircuitRun (P.gates++R.gates) x i=x i) ∧
        ∀ i≥R.next, reversibleBitCircuitRun (P.gates++R.gates) x i=x i
      rw [hY,List.map_cons,List.map_cons,thresholdRowValues]
      refine ⟨?_,fun i hi => (hRL i (by omega)).trans (hPL i hi),fun i hi => (hRH i hi).trans (hPH i (by omega))⟩
      have hFirst : Y P.result=(x hi || (x bit && x lo)) := (hRL P.result hPN).trans hPX
      have hOld : tail.map X=tail.map x := List.map_congr_left (fun i hi => hPL i (hr i (List.mem_cons_of_mem _ hi)))
      change R.outputs.map Y=thresholdRowValues (X bit) (X hi) (tail.map X) at hRX
      rw [hPL bit hb,hPL hi hh,hOld] at hRX
      rw [hFirst,hRX]

end QMA1D
