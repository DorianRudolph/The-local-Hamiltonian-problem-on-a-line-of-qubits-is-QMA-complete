import QMA1D.RationalOutputBits
import QMA1D.RationalTotalBits
import QMA1D.RationalLinearSolveBits

/-! Width arithmetic for assembling a rational XYZ chain from bounded local terms. -/

namespace QMA1D

theorem RationalXYZChain.fitsBits_mono {n v w : ℕ} {H : RationalXYZChain n} (h : H.fitsBits v) (hw : v≤w) :
    H.fitsBits w := ⟨ratFitsBits_mono hw h.1,fun e a => ratFitsBits_mono hw (h.2.1 e a),
      fun i a => ratFitsBits_mono hw (h.2.2 i a)⟩

theorem RationalXYZChain.fitsBits_add {n v w : ℕ} {H G : RationalXYZChain n} (h : H.fitsBits v) (g : G.fitsBits w) :
    (H.add G).fitsBits (v+w+1) := ⟨ratFitsBits_add h.1 g.1,fun e a => ratFitsBits_add (h.2.1 e a) (g.2.1 e a),
      fun i a => ratFitsBits_add (h.2.2 i a) (g.2.2 i a)⟩

theorem RationalXYZChain.fitsBits_scale {n v w : ℕ} {H : RationalXYZChain n} {q : ℚ}
    (h : H.fitsBits v) (hq : RatFitsBits w q) :
    (H.scale q).fitsBits (w+v) := ⟨ratFitsBits_mul hq h.1,fun e a => ratFitsBits_mul hq (h.2.1 e a),
      fun i a => ratFitsBits_mul hq (h.2.2 i a)⟩

theorem RationalXYZChain.fitsBits_sum {n w : ℕ} {ι : Type*} [Fintype ι] (H : ι → RationalXYZChain n)
    (h : ∀ i, (H i).fitsBits w) : (RationalXYZChain.sum H).fitsBits (1+Fintype.card ι*(w+1)) := by
  have hS (f : ι → ℚ) (hf : ∀ i, RatFitsBits w (f i)) : RatFitsBits (1+Fintype.card ι*(w+1)) (∑ i, f i) := by
    simpa only [Finset.card_univ] using ratFitsBits_finset_sum Finset.univ f w (fun i _ => hf i)
  exact ⟨hS _ (fun i => (h i).1),fun e a => hS _ (fun i => (h i).2.1 e a),
    fun q a => hS _ (fun i => (h i).2.2 q a)⟩

theorem RationalXYZChain.fixedFitsBits {n : ℕ} (H : RationalXYZChain n) : ∃ w, H.fitsBits w := by
  obtain ⟨a,ha⟩ := finiteRatEntryBits (fun _ : Unit => H.scalar)
  obtain ⟨b,hb⟩ := finiteRatEntryBits (fun z : Fin (n-1) × PauliAxis => H.exchange z.1 z.2)
  obtain ⟨c,hc⟩ := finiteRatEntryBits (fun z : Fin n × PauliAxis => H.field z.1 z.2)
  exact ⟨a+b+c,ratFitsBits_mono (by omega) (ha ()),fun e k => ratFitsBits_mono (by omega) (hb (e,k)),
    fun i k => ratFitsBits_mono (by omega) (hc (i,k))⟩

private theorem guarded_term_bits {p : ℕ} (hp : 0<p) (q : ℚ) (hq : RatFitsBits p q) (P : Prop) [Decidable P] :
    RatFitsBits p (if P then q else 0) := by
  split_ifs
  · exact hq
  · exact ratFitsBits_mono hp (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ))

theorem rationalXYZOfTerms_bits {N v w : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : ℚ) (bond : ι → Fin (N-1) × PauliAxis) (J : ι → ℚ) (site : κ → Fin N × PauliAxis) (h : κ → ℚ)
    (hc : RatFitsBits v c) (hJ : ∀ i, RatFitsBits w (J i)) (hh : ∀ i, RatFitsBits w (h i)) (hw : 0<w) :
    (rationalXYZOfTerms c bond J site h).fitsBits (v+1+(Fintype.card ι+Fintype.card κ)*(w+1)) := by
  have hE (e : Fin (N-1)) (a : PauliAxis) := ratFitsBits_finset_sum Finset.univ
    (fun i => if bond i=(e,a) then J i else 0) w (fun i _ => guarded_term_bits hw _ (hJ i) _)
  have hF (q : Fin N) (a : PauliAxis) := ratFitsBits_finset_sum Finset.univ
    (fun i => if site i=(q,a) then h i else 0) w (fun i _ => guarded_term_bits hw _ (hh i) _)
  simp only [Finset.card_univ] at hE hF
  refine ⟨ratFitsBits_mono (by omega) hc,fun e a => ratFitsBits_mono ?_ (hE e a),
    fun q a => ratFitsBits_mono ?_ (hF q a)⟩
  · rw [Nat.add_mul]
    omega
  · rw [Nat.add_mul]
    omega

end QMA1D
