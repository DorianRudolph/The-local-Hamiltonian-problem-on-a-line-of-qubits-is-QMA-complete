import QMA1D.RationalXYZWidthArithmetic
import QMA1D.RationalPathSitePhysical

/-! Bounded arithmetic for the fixed-width local Part I gadget placements. -/

namespace QMA1D

private theorem cliffordSign_bits (k : SubblockKind) (a : PauliAxis) : RatFitsBits 1 ((cliffordPerm k a).sign : ℚ) := by
  cases k <;> cases a <;> unfold RatFitsBits <;> decide

theorem rationalPathRotatedBlock_bits {n w : ℕ} (hn : 1≤n) (b : PathParentBlock n)
    (H : RationalXYZChain (pathParentBlockLength b)) (h : H.fitsBits w) :
    (rationalPathRotatedBlock hn b H).fitsBits (w+1+6*pathParentBlockLength b*(w+2)) := by
  let k := pathParentBlockLength b
  let rot := cliffordPerm (pathBlockKind b)
  have hJ (z : Fin (k-1) × PauliAxis) : RatFitsBits (w+1) (H.exchange z.1 z.2) :=
    ratFitsBits_mono (Nat.le_succ _) (h.2.1 z.1 z.2)
  have hF (z : Fin k × PauliAxis) : RatFitsBits (w+1) (H.field z.1 z.2*((rot z.2).sign : ℚ)) :=
    ratFitsBits_mul (h.2.2 z.1 z.2) (cliffordSign_bits _ _)
  have ht := rationalXYZOfTerms_bits H.scalar
    (fun z : Fin (k-1) × PauliAxis => (pathBlockBondRat hn b z.1,(rot z.2).axis)) (fun z => H.exchange z.1 z.2)
    (fun z : Fin k × PauliAxis => (pathBlockQubitRat hn b z.1,(rot z.2).axis))
    (fun z => H.field z.1 z.2*((rot z.2).sign : ℚ)) h.1 hJ hF (Nat.succ_pos w)
  have hCard : Fintype.card PauliAxis=3 := by decide
  simp only [Fintype.card_prod,Fintype.card_fin,hCard] at ht
  exact RationalXYZChain.fitsBits_mono ht (by
    have h : (k-1)*3+k*3≤6*k := by omega
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

theorem rationalLongitudinalXYZ_bits {q w : ℕ} (a : ℚ × (Fin q → ℚ))
    (hc : RatFitsBits w a.1) (hf : ∀ i, RatFitsBits w (a.2 i)) :
    (rationalLongitudinalXYZ a).fitsBits (w+3+q*(2*w+6)) := by
  have hHalf : RatFitsBits 2 (2 : ℚ) := by unfold RatFitsBits; decide
  have hF (i : Fin q) : RatFitsBits (w+2) (a.2 i/2) := ratFitsBits_div_total (hf i) hHalf
  have hSum := ratFitsBits_finset_sum Finset.univ _ _ (fun i _ => hF i)
  simp only [Finset.card_univ,Fintype.card_fin] at hSum
  have hC := ratFitsBits_add hc hSum
  have hT := rationalXYZOfTerms_bits _ (fun x : Empty => x.elim) (fun x => x.elim)
    (fun i : Fin q => (i,.Z)) (fun i => -(a.2 i/2)) hC (fun x => x.elim) (fun x => ratFitsBits_neg (hF x)) (by omega)
  simp only [Fintype.card_empty,Fintype.card_fin,zero_add] at hT
  exact RationalXYZChain.fitsBits_mono hT (by
    have he : w+(1+q*(w+2+1))+1+1+q*(w+2+1)=w+3+q*(2*w+6) := by ring
    exact he.le)

theorem rationalPathRotatedField_bits {n w : ℕ} (hn : 1≤n) (b : PathParentBlock n) (q : Fin (pathParentBlockLength b))
    (a : PauliAxis) (h : ℚ) (hh : RatFitsBits w h) : (rationalPathRotatedField hn b q a h).fitsBits (w+4) := by
  have h0 : RatFitsBits 1 (0:ℚ) := by unfold RatFitsBits; decide
  have hT := rationalXYZOfTerms_bits (N := nPath n) 0 (fun x : Empty => x.elim) (fun x => x.elim)
    (fun _ : Unit => (pathBlockQubitRat hn b q,(cliffordPerm (pathBlockKind b) a).axis))
    (fun _ => h*((cliffordPerm (pathBlockKind b) a).sign : ℚ)) h0 (fun x => x.elim)
    (fun _ => ratFitsBits_mul hh (cliffordSign_bits _ _)) (by omega)
  exact RationalXYZChain.fitsBits_mono hT (by simp; omega)

theorem rationalXYZBond_bits {N w : ℕ} (e : Fin (N-1)) (a : PauliAxis) (J : ℚ) (hJ : RatFitsBits w J) :
    (rationalXYZBond e a J).fitsBits (w+3) := by
  have h0 : RatFitsBits 1 (0:ℚ) := by unfold RatFitsBits; decide
  have hT := rationalXYZOfTerms_bits (N := N) 0 (fun _ : Unit => (e,a)) (fun _ => J) (fun x : Empty => x.elim)
    (fun x => x.elim) h0 (fun _ => hJ) (fun x => x.elim) (ratFitsBits_pos hJ)
  exact RationalXYZChain.fitsBits_mono hT (by simp; omega)

end QMA1D
