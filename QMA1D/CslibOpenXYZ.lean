import CslibFrontier.Computability.Complexity.Classes.QMA
import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
import CslibFrontier.Computability.Machines.Turing.TM2.Recoding
import QMA1D.XYZPromiseReduction
import QMA1D.RawCircuitEncoding
import QMA1D.TuringMachineFiniteAlphabet

/-! Cslib Frontier statements and the transfer of the Part I reduction. -/

namespace QMA1D.PromiseStatement

open Cslib.Complexity Turing.MultiTapeTM

/-- View the same yes and no sets as a Cslib Frontier promise problem. -/
def PromiseProblem.toCslib {α : Type} (P : PromiseProblem α) : Cslib.Complexity.PromiseProblem α :=
  ⟨P.yes,P.no,P.disjoint⟩

noncomputable def cslibOpenXYZ : Cslib.Complexity.PromiseProblem OpenXYZInput :=
  openXYZ.toCslib

noncomputable def cslibCircuitVerification : Cslib.Complexity.PromiseProblem RawHNNHardnessInput :=
  circuitVerification.toCslib

/-- CSLib's binary framing of the unchanged original circuit tape. -/
noncomputable def encCircuitVerification : RawHNNHardnessInput ↪ List Bool :=
  (⟨rawHNNHardnessTape,rawHNNHardnessTape_injective⟩ : RawHNNHardnessInput ↪ _).trans
    (encList (encFinite _))

/-- The two clauses of the completeness claim for this encoding in Cslib Frontier. -/
def OpenXYZIsPromiseQMAComplete : Prop :=
  cslibOpenXYZ ∈ PromiseQMA (fun _ => 2/3) (fun _ => 1/3) encOpenXYZBits ∧
  ∀ {α : Type} (enc : α ↪ List Bool) (P : Cslib.Complexity.PromiseProblem α),
    P ∈ PromiseQMA (fun _ => 2/3) (fun _ => 1/3) enc →
      Cslib.Complexity.PromiseProblem.PolyTimeReducible enc encOpenXYZBits P cslibOpenXYZ

/-- The existing Part I machine, transferred to CSLib's polynomial-time
multi-tape model, preserves the same promises and exact binary output. -/
theorem cslibCircuitVerification_reduces_openXYZ :
    Cslib.Complexity.PromiseProblem.PolyTimeReducible
      encCircuitVerification encOpenXYZBits cslibCircuitVerification cslibOpenXYZ := by
  obtain ⟨f,⟨M⟩,hyes,hno⟩ := openXYZ_hasCircuitReduction
  let N := M.restrictAlphabet
  let : ∀ k, Finite (N.tm.Γ k) := M.restrictAlphabet_finite
  have G := N.computableInPolyTime_encList (encA := encFinite _) (encB := encFinEnum Bool)
    rawHNNHardnessTape_injective encOpenXYZBits.injective
  obtain ⟨_,hbits⟩ := trans_encList_polyTime encOpenXYZBits (encFinEnum Bool)
  exact ⟨f,hbits.comp G,hyes,hno⟩

end QMA1D.PromiseStatement
