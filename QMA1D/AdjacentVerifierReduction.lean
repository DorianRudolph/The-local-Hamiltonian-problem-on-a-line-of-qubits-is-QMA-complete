import QMA1D.HNNWireScheduleProof
import QMA1D.HNNCompilerNormalization

/-! Spectral reduction from an ordinary adjacent-wire verifier to a normalized eight-state chain. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

def adjacentVerifierAccepts {width : ℕ} (ancillas : ℕ)
    (gates : List (Fin (width-1) × Matrix (Fin 4) (Fin 4) ℂ)) : Prop :=
  ∃ w : EuclideanSpace ℂ (Fin width → Bool), ‖w‖=1 ∧
    clockDataMask (hnnWireClean ancillas) w=w ∧
    ‖clockDataMask hnnWireReadoutRejects (hnnEvaluateAdjacentCircuit gates w)‖^2≤1/3

def adjacentVerifierRejects {width : ℕ} (ancillas : ℕ)
    (gates : List (Fin (width-1) × Matrix (Fin 4) (Fin 4) ℂ)) : Prop :=
  ∀ w : EuclideanSpace ℂ (Fin width → Bool), clockDataMask (hnnWireClean ancillas) w=w →
    (2/3 : ℝ)*‖w‖^2≤‖clockDataMask hnnWireReadoutRejects (hnnEvaluateAdjacentCircuit gates w)‖^2

theorem hnnAdjacentVerifier_reduction {width : ℕ} (hw : 2≤width) (ancillas : ℕ) (ha : ancillas≤width)
    (gates : List (Fin (width-1) × Matrix (Fin 4) (Fin 4) ℂ))
    (hGate : ∀ a∈gates, a.2ᴴ*a.2=1) :
    let rounds := gates.length+1
    let L := 2*width*rounds
    let B := hnnCompileNormalizer L ((hnnCompiledClockTrace width rounds).length+1)
    ∃ K : HNNInput, K.n=L ∧ 1/(168*(L : ℝ)^3*(B : ℝ))≤K.δ ∧
      (adjacentVerifierAccepts ancillas gates → Emin K.totalHamiltonian≤K.a) ∧
      (adjacentVerifierRejects ancillas gates → K.b≤Emin K.totalHamiltonian) := by
  let R := gates.length+1
  have hr : 0<R := by dsimp only [R]; omega
  let G := hnnScheduledGateMatrix gates
  have hU : ∀ i, (G i)ᴴ*G i=1 := hnnScheduledGateMatrix_isometry gates hGate
  have hFirst : ∀ i, i.val<2*width → G i=1 := hnnScheduledGateMatrix_first gates
  have hp := hnnCompiledVerifier_wire_promises hw hr ancillas ha G hU hFirst
  obtain ⟨K,hK,hYes,hNo,hGap⟩ := hnnCompiledVerifier_normalized hw hr ancillas G hU
  have hRun (w : EuclideanSpace ℂ (Fin width → Bool)) :
      hnnRunVerifierWires hw hr G w=hnnEvaluateAdjacentCircuit gates w :=
    hnnRunVerifierWires_schedule_exact hw gates w
  refine ⟨K,hK,hGap,fun h => hYes.mpr (hp.1 ?_),fun h => hNo.mpr (hp.2 ?_)⟩
  · obtain ⟨w,hn,hClean,hAccept⟩ := h
    exact ⟨w,hn,hClean,by rwa [hRun w]⟩
  · intro w hwClean
    change (2/3 : ℝ)*‖w‖^2≤‖clockDataMask hnnWireReadoutRejects (hnnRunVerifierWires hw hr G w)‖^2
    rw [hRun w]
    exact h w hwClean

end
end QMA1D
