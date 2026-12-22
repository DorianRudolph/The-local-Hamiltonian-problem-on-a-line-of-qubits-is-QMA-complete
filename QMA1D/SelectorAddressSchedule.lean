import QMA1D.CoherentTrialCompiler

/-! Address schedule shared by the selector and the controlled readout. -/

namespace QMA1D

theorem BooleanFormula.compileReversible_last (f : BooleanFormula) (w : ℕ) :
    (f.compileReversible w).result+1=(f.compileReversible w).next := by
  cases f <;> rfl

private theorem compileUniformFormulaList (f : ℕ → BooleanFormula) (s n w : ℕ)
    (hs : ∀ i, (f i).size=s) :
    let R := compileReversibleFormulaList ((List.range n).map f) w
    R.gates = (List.range n).flatMap (fun i => ((f i).compileReversible (w+i*s)).gates) ∧
    R.outputs = (List.range n).map (fun i => w+(i+1)*s-1) := by
  induction n generalizing w f with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [List.range_succ_eq_map]
    simp only [List.map_cons,List.map_map,compileReversibleFormulaList,List.flatMap_cons,List.flatMap_map,
      Function.comp_def,Nat.zero_mul,Nat.add_zero,zero_add,one_mul]
    have hn : ((f 0).compileReversible w).next=w+s := by
      rw [(f 0).compileReversible_size w |>.1,hs]
    have hr : ((f 0).compileReversible w).result=w+s-1 := by
      have h := (f 0).compileReversible_last w
      omega
    rw [hr,hn]
    obtain ⟨hg,ho⟩ := ih (f ∘ Nat.succ) (w+s) (fun i => hs i.succ)
    have h (i : ℕ) : w+s+i*s=w+i.succ*s := by rw [Nat.succ_mul]; omega
    simp only [Function.comp_def] at hg ho
    rw [hg,ho]
    simp only [h,and_self]

def samplerFlagAddress (wordLength index : ℕ) : ℕ :=
  wordLength+(index+1)*(4+6*wordLength)-1

theorem compileSamplerFlags_schedule (weights : List ℕ) (p w : ℕ) :
    let R := compileSamplerFlags weights p w
    R.gates = (List.range weights.length).flatMap (fun i =>
      ((weightedIntervalFormula weights (p+1) i).compileReversible (w+i*(4+6*(p+1)))).gates) ∧
    R.outputs = (List.range weights.length).map (fun i => w+(i+1)*(4+6*(p+1))-1) :=
  compileUniformFormulaList _ _ _ _ (weightedIntervalFormula_size weights (p+1))

/-- The selected flag address is a closed unary expression in the number of
comparison columns and the interval's position in the generated tape. -/
theorem trialFlag_address (zs : List ℤ) (i : Fin (zs.length+1)) :
    (trialFlag zs i).val=samplerFlagAddress (dyadicVerifierSamplingBits zs+1) i.val := by
  let k := dyadicVerifierSamplingBits zs
  let weights := completeSamplerWeights (zs.map Int.natAbs) (2^k)
  have he : weights.length=zs.length+1 := by simp [weights,completeSamplerWeights]
  have h := (compileSamplerFlags_schedule weights k (k+1)).2
  have hh := congrArg (fun xs : List ℕ => xs[i.val]?) h
  have hL : i.val<weights.length := he.symm ▸ i.isLt
  have hi : i.val<(compileSamplerFlags weights k (k+1)).outputs.length :=
    (compileSamplerFlags_size weights k (k+1)).2.2.symm ▸ hL
  simp only [List.getElem?_eq_getElem hi,List.getElem?_map,
    List.getElem?_eq_getElem (show i.val<(List.range weights.length).length from by simpa using hL),
    List.getElem_range,Option.map_some,Option.some.injEq] at hh
  exact hh

end QMA1D
