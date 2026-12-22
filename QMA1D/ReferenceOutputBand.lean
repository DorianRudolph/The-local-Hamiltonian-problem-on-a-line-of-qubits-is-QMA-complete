import QMA1D.PhysicalSpectrumTransport
import QMA1D.ReferenceBandGap

/-! The encoded band and its multiplicity survive physical basis changes and scalar shifts. -/

namespace QMA1D

open Matrix
open scoped ComplexOrder

noncomputable section

/-- A low band contains exactly the given number of eigenvalues. All other eigenvalues
are at least the upper band's lower endpoint. -/
def eigenvalueMultiset_band (s : Multiset ℝ) (count : ℕ) (lo hi : ℝ) : Prop :=
  haveI : DecidablePred (fun r : ℝ => r ≤ lo) := Classical.decPred _
  (s.filter (fun r => r ≤ lo)).card = count ∧ ∀ r ∈ s, r ≤ lo ∨ hi ≤ r

theorem eigenvalueMultiset_band_add_scalar {s : Multiset ℝ} {count : ℕ} {lo hi : ℝ}
    (h : eigenvalueMultiset_band s count lo hi) (c : ℝ) :
    eigenvalueMultiset_band (s.map (fun r => r + c)) count (lo + c) (hi + c) := by
  classical
  unfold eigenvalueMultiset_band at h ⊢
  constructor
  · rw [Multiset.filter_map, Multiset.card_map]
    have hPred : (fun r => r + c ≤ lo + c) = (fun r => r ≤ lo) := by
      funext r
      exact propext (add_le_add_iff_right c)
    exact (by simpa only [Function.comp_def, hPred] using h.1)
  · intro r hr
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hr
    rcases h.2 x hx with hx | hx
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

/-- The reference low band has exactly (2^{m+1}) eigenvalues counted with multiplicity. -/
theorem referenceChain_perturbed_band_multiset (m : ℕ)
    (V : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ) (hV : V.IsHermitian) {v : ℝ}
    (hv : opNorm V ≤ v) (hvGap : v < referenceChainGap / 2) :
    eigenvalueMultiset_band
      (realEigenvalueMultiset ((referenceChainH0_posSemidef m).isHermitian.add hV))
        (2^(m+1)) v (referenceChainGap - v) := by
  classical
  let hA := (referenceChainH0_posSemidef m).isHermitian.add hV
  obtain ⟨hLo, hHi⟩ := referenceChain_perturbed_band m V hV hv hvGap
  change eigenvalueMultiset_band (realEigenvalueMultiset hA) _ _ _
  unfold eigenvalueMultiset_band
  constructor
  · exact (realEigenvalueMultiset_filter_card hA (fun x => x ≤ v)).trans hLo
  · intro r hr
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hr
    exact hHi i

/-- Apply the reference spectral band bound after an arbitrary finite coordinate change,
unitary product gauge, and scalar shift. -/
theorem referenceChain_output_band {α : Type*} [Fintype α] [DecidableEq α] (m : ℕ)
    (V : Matrix (ReferenceChainState m) (ReferenceChainState m) ℂ) (hV : V.IsHermitian)
    (e : ReferenceChainState m ≃ α) (U : Matrix α α ℂ) (hU : U * Uᴴ = 1) (c v : ℝ)
    (hv : opNorm V ≤ v) (hvGap : v < referenceChainGap / 2)
    {A : Matrix α α ℂ} (hA : A.IsHermitian)
    (hAeq : A = matrixPullback U (Matrix.reindex e e (referenceChainH0 m + V)) + (c : ℂ) • 1) :
    eigenvalueMultiset_band (realEigenvalueMultiset hA)
      (2^(m+1)) (v + c) (referenceChainGap - v + c) := by
  subst A
  let H := referenceChainH0 m + V
  have hH : H.IsHermitian := (referenceChainH0_posSemidef m).isHermitian.add hV
  have hR : (Matrix.reindex e e H).IsHermitian := hH.submatrix e.symm
  have hG := matrixPullback_isHermitian U hR
  change eigenvalueMultiset_band (realEigenvalueMultiset hA) _ _ _
  rw [realEigenvalueMultiset_add_scalar hG c hA,
    realEigenvalueMultiset_pullback U (mul_eq_one_comm.mp hU) hU hR hG,
    realEigenvalueMultiset_reindex e hH hR]
  exact eigenvalueMultiset_band_add_scalar (referenceChain_perturbed_band_multiset m V hV hv hvGap) c

end

end QMA1D
