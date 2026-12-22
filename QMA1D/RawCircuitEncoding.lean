import QMA1D.RawHNNBondGeometryMachine

/-! The original circuit tape determines both wire counts and every instruction. -/

namespace QMA1D

private theorem addressColumns_counts (i j : ℕ) :
    let cs := zipWithDefaults false false (List.replicate i true) (List.replicate j true)
    (cs.filter Prod.fst).length = i ∧ (cs.filter Prod.snd).length = j := by
  induction i generalizing j with
  | zero => simp [zipWithDefaults,List.map_replicate]
  | succ i ih =>
    cases j with
    | zero => simp [zipWithDefaults,List.map_replicate]
    | succ j =>
      simpa only [List.replicate_succ,zipWithDefaults,List.filter_cons,ite_true,
        Prod.fst,Prod.snd,List.length_cons,Nat.succ.injEq] using ih j

private theorem circuitPairWord_injective (w : ℕ) : Function.Injective (circuitPairWord (w := w)) := by
  intro p q h
  have hl := congrArg (taggedLeft (β := CircuitAdjacentGate)) h
  have hr := congrArg (taggedRight (α := Bool × Bool)) h
  change _ = _ at hl hr
  simp only [circuitPairWord,show ∀ g : CircuitAdjacentGate, [Sum.inr g] =
    ([g] : List CircuitAdjacentGate).map (Sum.inr (α := Bool × Bool)) from fun _ => rfl,
    taggedLeft_concat,taggedRight_concat,List.reverse_inj,List.cons.injEq, and_true] at hl hr
  obtain ⟨hlp,hrp⟩ := addressColumns_counts p.left.val p.right.val
  obtain ⟨hlq,hrq⟩ := addressColumns_counts q.left.val q.right.val
  rw [hl] at hlp hrp
  have hL : p.left=q.left := Fin.ext (hlp.symm.trans hlq)
  have hR : p.right=q.right := Fin.ext (hrp.symm.trans hrq)
  cases p
  cases q
  cases hL
  cases hR
  cases hr
  rfl

private theorem splitGateTape {w : ℕ} (g : List (CircuitPairInstruction w)) :
    (circuitPairTape g).splitOnP Option.isNone =
      (g.map (fun q => (circuitPairWord q).map some)) ++ [[]] := by
  induction g with
  | nil => rfl
  | cons q g ih =>
    rw [show circuitPairTape (q::g) = (circuitPairWord q).map some ++ none :: circuitPairTape g by
      simp only [circuitPairTape,encodedRows,List.flatMap_cons,List.append_assoc,List.singleton_append]]
    rw [List.splitOnP_append_cons_of_forall_mem (fun _ hx => by
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
      rfl) none rfl,ih]
    rfl

private theorem circuitPairTape_injective (w : ℕ) : Function.Injective (circuitPairTape (w := w)) := by
  intro x y h
  have hs := congrArg (List.splitOnP Option.isNone) h
  rw [splitGateTape,splitGateTape] at hs
  exact List.map_injective_iff.mpr
    ((List.map_injective_iff.mpr (Option.some_injective _)).comp (circuitPairWord_injective w))
    (List.append_cancel_right hs)

private theorem pairScheduleEncoding_injective : Function.Injective hnnPairScheduleEncoding := by
  rintro ⟨w,hw,g⟩ ⟨w',hw',g'⟩ h
  have hl := congrArg (taggedLeft (β := Option CircuitPairLetter)) h
  have hr := congrArg (taggedRight (α := Unit)) h
  simp only [hnnPairScheduleEncoding,taggedLeft_concat,taggedRight_concat] at hl hr
  have hW : w=w' := by simpa only [List.length_replicate] using congrArg List.length hl
  subst w'
  have hg := circuitPairTape_injective w hr
  subst g'
  rfl

theorem rawHNNHardnessTape_injective : Function.Injective rawHNNHardnessTape := by
  rintro ⟨c,n,hn⟩ ⟨c',n',hn'⟩ h
  have hl := congrArg (taggedLeft (β := Unit ⊕ Option CircuitPairLetter)) h
  have hr := congrArg (taggedRight (α := Unit)) h
  simp only [rawHNNHardnessTape,taggedLeft_concat,taggedRight_concat] at hl hr
  have hN : n=n' := by simpa only [unaryRationalWord,List.length_replicate] using congrArg List.length hl
  have hc := pairScheduleEncoding_injective hr
  subst c'
  subst n'
  rfl

end QMA1D
