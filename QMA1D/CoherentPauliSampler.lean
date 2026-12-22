import QMA1D.CoinBlockCircuit
import QMA1D.PauliWordReadout

/-! The coherently controlled Pauli measurements give the executable sampler's acceptance effect. -/

namespace QMA1D

open Matrix

noncomputable section

def sampledCoinOperation {α : Type*} (w : List ℕ) (D : ℕ) (f : Fin w.length → α) (fallback : α) : Fin D → α :=
  fun x => match sampleIntegerWeights w x.val with
  | none => fallback
  | some i => if h : i<w.length then f ⟨i,h⟩ else fallback

theorem coherentPauliSampler_effect {n : ℕ} (w : List ℕ) (D : ℕ)
    (a : Fin w.length → Fin n → Option PauliAxis) (negative : Fin w.length → Bool) :
    let U := sampledCoinOperation w D (fun i => (pauliWordReadoutBasis (a i))ᴴ) 1
    let E := sampledCoinOperation w D (fun i => pauliReadoutDiagonal (a i) (negative i)) (((1/2 : ℝ) : ℂ) • 1)
    let C := coinIndexedEffect U*uniformCoinEmbedding D (SpinConfig 2 n)
    Cᴴ*coinIndexedEffect E*C=sampledLocalEffect w D
      (fun i => signedPauliTest (if negative i then -1 else 1) (pauliWord (a i))) (((1/2 : ℝ) : ℂ) • 1) := by
  intro U E C
  rw [coherentCoinCircuit_readout U E]
  unfold sampledLocalEffect
  rw [one_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  cases h : sampleIntegerWeights w i.val with
  | none => simp [U,E,sampledCoinOperation,h]
  | some j =>
    by_cases hj : j<w.length
    · simp [U,E,sampledCoinOperation,h,hj,pauliWordReadout_exact]
    · simp [U,E,sampledCoinOperation,h,hj]

end
end QMA1D
