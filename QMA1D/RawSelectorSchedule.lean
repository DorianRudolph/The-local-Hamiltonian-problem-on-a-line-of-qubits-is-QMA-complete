import QMA1D.RawSamplerIntervalsMachine
import QMA1D.SelectorComparisonSchedule

/-! Identify the generated interval comparison tapes with the selector program. -/

namespace QMA1D

open Turing

private theorem zipLengths {A B : Type} (xs : List A) (ys : List B) (h : xs.length=ys.length) :
    (xs.zip ys).map Prod.fst=xs ∧ (xs.zip ys).map Prod.snd=ys := by
  constructor
  · rw [List.map_fst_zip]; omega
  · rw [List.map_snd_zip]; omega

private theorem generatedIntervals_eq (p : RawVerifierInstance) :
    let zs := rawCoherentNumerators p
    let k := dyadicVerifierSamplingBits zs
    let weights := completeSamplerWeights (zs.map Int.natAbs) (2^k)
    rawSamplerIntervalWords p = (List.range weights.length).map (fun i =>
      (binaryWordLE (k+1) (weights.take i).sum).zip (binaryWordLE (k+1) (weights.take (i+1)).sum)) := by
  intro zs k weights
  rw [rawSamplerIntervalWords_exact]
  let bits (i : ℕ) := binaryWordLE (k+1) (weights.take i).sum
  let xs := (List.range (weights.length+1)).map bits
  have hn : xs.length=weights.length+1 := by simp [xs]
  simp only [recordPrefixes,List.map_map,Function.comp_def]
  change List.zipWith List.zip xs.dropLast xs.tail = _
  apply List.ext_getElem
  · simp only [List.length_zipWith,List.length_dropLast,List.length_tail,hn,Nat.add_sub_cancel,
      min_self,List.length_map,List.length_range]
  · intro j hj hk
    simp only [List.getElem_zipWith,List.getElem_dropLast,List.getElem_tail,List.getElem_map,List.getElem_range,
      xs,bits]

theorem rawSelectorSchedule_exact (p : RawVerifierInstance) :
    let k := rawVerifierCoinCount p+1
    let rows := rawSamplerIntervalWords p
    (trialSelector (rawCoherentNumerators p)).gates =
      rows.zipIdx.flatMap (fun entry =>
        selectorIntervalGates (entry.1.map Prod.fst) (entry.1.map Prod.snd)
          (k+entry.2*(4+6*k))) := by
  intro k rows
  let z := rawCoherentNumerators p
  let coins := dyadicVerifierSamplingBits z
  let weights := completeSamplerWeights (z.map Int.natAbs) (2^coins)
  have he : k=coins+1 := congrArg (·+1) (rawVerifierCoinCount_matches p)
  unfold trialSelector
  rw [(compileSamplerFlags_schedule weights coins (coins+1)).1,he]
  have hr : rows = (List.range weights.length).map (fun i =>
      (binaryWordLE (coins+1) (weights.take i).sum).zip (binaryWordLE (coins+1) (weights.take (i+1)).sum)) :=
    generatedIntervals_eq p
  rw [hr]
  have hz : ((List.range weights.length).map (fun i =>
      (binaryWordLE (coins+1) (weights.take i).sum).zip (binaryWordLE (coins+1) (weights.take (i+1)).sum))).zipIdx=
      (List.range weights.length).map (fun i =>
        ((binaryWordLE (coins+1) (weights.take i).sum).zip (binaryWordLE (coins+1) (weights.take (i+1)).sum),i)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_zipIdx,List.getElem_map,List.getElem_range,Nat.zero_add]
  rw [hz,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  let lo := binaryWordLE (coins+1) (weights.take i).sum
  let hi := binaryWordLE (coins+1) (weights.take (i+1)).sum
  have hw : lo.length=hi.length := by simp [lo,hi,binaryWordLE_length]
  obtain ⟨hl,hh⟩ := zipLengths lo hi hw
  change ((weightedIntervalFormula weights (coins+1) i).compileReversible _).gates=
    selectorIntervalGates ((lo.zip hi).map Prod.fst) ((lo.zip hi).map Prod.snd) _
  rw [hl,hh]
  exact congrArg ReversibleFormulaProgram.gates (compileSelectorInterval_schedule lo hi _)

end QMA1D
