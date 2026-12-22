import QMA1D.ReversibleThresholdRow

/-! Compute every interval indicator into its own coherent sampler wire. -/

namespace QMA1D

theorem BooleanFormula.inputsBelow_of_maximumInput (f : BooleanFormula) (w : ℕ) (h : f.maximumInput≤w) :
    f.inputsBelow w := by
  induction f with
  | input i => exact h
  | constant => trivial
  | neg a ih => exact ih h
  | and a b ih₁ ih₂ | or a b ih₁ ih₂ => exact ⟨ih₁ ((le_max_left ..).trans h),ih₂ ((le_max_right ..).trans h)⟩

def compileReversibleFormulaList : List BooleanFormula → ℕ → ReversibleThresholdRow
  | [], w => ⟨[],[],w⟩
  | f::fs, w =>
    let F := f.compileReversible w
    let R := compileReversibleFormulaList fs F.next
    ⟨F.gates++R.gates,F.result::R.outputs,R.next⟩

theorem compileReversibleFormulaList_size (fs : List BooleanFormula) (w : ℕ) :
    let R := compileReversibleFormulaList fs w
    R.next=w+(fs.map BooleanFormula.size).sum ∧ R.gates.length≤3*(fs.map BooleanFormula.size).sum ∧
      R.outputs.length=fs.length := by
  induction fs generalizing w with
  | nil => simp [compileReversibleFormulaList]
  | cons f fs ih =>
    let F := f.compileReversible w
    let R := compileReversibleFormulaList fs F.next
    obtain ⟨hN,hG⟩ := f.compileReversible_size w
    obtain ⟨hT,hC,hO⟩ := ih F.next
    change F.next=w+f.size at hN
    change F.gates.length≤3*f.size at hG
    change R.next=F.next+(fs.map BooleanFormula.size).sum at hT
    change R.gates.length≤3*(fs.map BooleanFormula.size).sum at hC
    change R.next=w+(f.size+(fs.map BooleanFormula.size).sum) ∧
      (F.gates++R.gates).length≤3*(f.size+(fs.map BooleanFormula.size).sum) ∧ R.outputs.length+1=fs.length+1
    rw [List.length_append]
    exact ⟨by omega,by omega,congrArg (·+1) hO⟩

theorem compileReversibleFormulaList_spec (fs : List BooleanFormula) (w : ℕ) (hf : ∀ f∈fs, f.inputsBelow w) :
    let R := compileReversibleFormulaList fs w
    w ≤ R.next ∧ (∀ i : ℕ, i ∈ R.outputs → w ≤ i ∧ i < R.next) ∧ (∀ g∈R.gates, g.valid R.next) ∧
    ∀ x : ℕ → Bool, (∀ i≥w, x i=false) →
      let y := reversibleBitCircuitRun R.gates x
      R.outputs.map y = fs.map (fun f => f.eval x) ∧ (∀ i<w, y i=x i) ∧ ∀ i≥R.next, y i=x i := by
  induction fs generalizing w with
  | nil => simp [compileReversibleFormulaList,reversibleBitCircuitRun]
  | cons f fs ih =>
    let F := f.compileReversible w
    let R := compileReversibleFormulaList fs F.next
    obtain ⟨hFR,hFN,hFG,hFS⟩ := f.compileReversible_spec w (hf f (List.mem_cons_self ..))
    change w≤F.result at hFR
    change F.result<F.next at hFN
    change ∀ g∈F.gates, g.valid F.next at hFG
    have hW : w≤F.next := by omega
    have hRest (g : BooleanFormula) (hg : g∈fs) := hf g (List.mem_cons_of_mem _ hg)
    obtain ⟨hRN,hRO,hRG,hRS⟩ := ih F.next (fun g hg => BooleanFormula.inputsBelow_mono hW (hRest g hg))
    change F.next≤R.next at hRN
    change ∀ i : ℕ, i ∈ R.outputs → F.next ≤ i ∧ i < R.next at hRO
    change ∀ g∈R.gates, g.valid R.next at hRG
    change w ≤ R.next ∧ (∀ i : ℕ, i ∈ F.result::R.outputs → w ≤ i ∧ i < R.next) ∧
      (∀ g∈F.gates++R.gates, g.valid R.next) ∧ _
    refine ⟨hW.trans hRN,?_,?_,?_⟩
    · intro i hi
      rcases List.mem_cons.mp hi with rfl|hm
      · exact ⟨hFR,hFN.trans_le hRN⟩
      · exact ⟨hW.trans (hRO i hm).1,(hRO i hm).2⟩
    · intro g hg
      rcases List.mem_append.mp hg with hg|hg
      · exact ReversibleBitGate.valid_mono hRN (hFG _ hg)
      · exact hRG _ hg
    · intro x hx
      let X := reversibleBitCircuitRun F.gates x
      let Y := reversibleBitCircuitRun R.gates X
      obtain ⟨hFX,hFL,hFH⟩ := hFS x hx
      change X F.result=f.eval x at hFX
      change ∀ i<w, X i=x i at hFL
      change ∀ i≥F.next, X i=x i at hFH
      obtain ⟨hRX,hRL,hRH⟩ := hRS X (fun i hi => (hFH i hi).trans (hx i (hW.trans hi)))
      change R.outputs.map Y=fs.map (fun g => g.eval X) at hRX
      change ∀ i<F.next, Y i=X i at hRL
      change ∀ i≥R.next, Y i=X i at hRH
      have hY : reversibleBitCircuitRun (F.gates++R.gates) x=Y := List.foldl_append ..
      change (F.result::R.outputs).map (reversibleBitCircuitRun (F.gates++R.gates) x)=_ ∧
        (∀ i<w, reversibleBitCircuitRun (F.gates++R.gates) x i=x i) ∧
        ∀ i≥R.next, reversibleBitCircuitRun (F.gates++R.gates) x i=x i
      rw [hY,List.map_cons,List.map_cons]
      refine ⟨?_,fun i hi => (hRL i (hi.trans_le hW)).trans (hFL i hi),
        fun i hi => (hRH i hi).trans (hFH i (hRN.trans hi))⟩
      have hEval : fs.map (fun g => g.eval X)=fs.map (fun g => g.eval x) :=
        List.map_congr_left (fun g hg => g.eval_congr_below w (hRest g hg) hFL)
      rw [(hRL F.result hFN).trans hFX,hRX,hEval]

def compileSamplerFlags (weights : List ℕ) (p w : ℕ) : ReversibleThresholdRow :=
  compileReversibleFormulaList ((List.range weights.length).map (weightedIntervalFormula weights (p+1))) w

theorem compileSamplerFlags_size (weights : List ℕ) (p w : ℕ) :
    let R := compileSamplerFlags weights p w
    R.next=w+weights.length*(4+6*(p+1)) ∧ R.gates.length≤3*(weights.length*(4+6*(p+1))) ∧
      R.outputs.length=weights.length := by
  let F := (List.range weights.length).map (weightedIntervalFormula weights (p+1))
  have hL : F.length=weights.length := by simp [F]
  have hS : (F.map BooleanFormula.size).sum=weights.length*(4+6*(p+1)) := by
    simp [F,List.map_map,Function.comp_def,weightedIntervalFormula_size]
  simpa only [compileSamplerFlags,hL,hS] using compileReversibleFormulaList_size F w

theorem compileSamplerFlags_exact (weights : List ℕ) (p w : ℕ) (hW : p+1≤w) (hS : weights.sum≤2^p) :
    let R := compileSamplerFlags weights p w
    w ≤ R.next ∧ (∀ i : ℕ, i ∈ R.outputs → w ≤ i ∧ i < R.next) ∧ (∀ g∈R.gates, g.valid R.next) ∧
    ∀ x : ℕ → Bool, (∀ i≥w, x i=false) →
      let y := reversibleBitCircuitRun R.gates x
      let c := binaryValueLE (indexedBoolWord x (p+1) 0)
      R.outputs.map y = (List.range weights.length).map (fun i => decide (sampleIntegerWeights weights c=some i)) ∧
        (∀ i<w, y i=x i) ∧ ∀ i≥R.next, y i=x i := by
  intro R
  let F := (List.range weights.length).map (weightedIntervalFormula weights (p+1))
  have hInput (f : BooleanFormula) (h : f∈F) : f.inputsBelow w := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact BooleanFormula.inputsBelow_of_maximumInput _ w ((weightedIntervalFormula_maximumInput weights (p+1) i).trans hW)
  obtain ⟨hN,hO,hG,hV⟩ := compileReversibleFormulaList_spec F w hInput
  refine ⟨hN,hO,hG,?_⟩
  intro x hx
  obtain ⟨he,hL,hH⟩ := hV x hx
  refine ⟨he.trans ?_,hL,hH⟩
  change ((List.range weights.length).map (weightedIntervalFormula weights (p+1))).map (fun f => f.eval x)=_
  rw [List.map_map]
  apply List.map_congr_left
  intro i hi
  have hPos : 0<(2 : ℕ)^p := by positivity
  have hs : weights.sum<2^(p+1) := hS.trans_lt (by rw [pow_succ]; omega)
  exact Bool.eq_iff_iff.mpr ((weightedIntervalFormula_exact weights (p+1) i x hs).trans (by simp))

end QMA1D
