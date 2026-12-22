import QMA1D.ReferenceRationalOutputFields
import QMA1D.RationalTotalBits
import QMA1D.RationalLinearSolveBits
import QMA1D.GaussianRationalBits

/-! Width accounting for the sums that write the physical magnetic fields. -/

namespace QMA1D

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem rationalFieldCoefficientAt_bits {m w : ℕ} (p q : Fin (referenceChainLength m)) (a b : PauliAxis)
    {x : ℚ} (h : RatFitsBits w x) : RatFitsBits w (rationalFieldCoefficientAt p a x q b) := by
  unfold rationalFieldCoefficientAt
  split
  · exact h
  · exact ratFitsBits_mono (ratFitsBits_pos h) (by unfold RatFitsBits; decide : RatFitsBits 1 0)

private theorem responseImagSignRat_bits (i : Fin 6) : RatFitsBits 1 (responseImagSignRat i) := by
  unfold responseImagSignRat
  split <;> unfold RatFitsBits <;> decide

theorem referenceMediatorDriveRat_bits {m w : ℕ} (x : Fin m → Fin 6 → GaussianRat)
    (h : ∀ i j, GaussianRatFitsBits w (x i j)) (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    RatFitsBits (1+m*(2+6*(2*w+3))) (referenceMediatorDriveRat x q a) := by
  simp only [referenceMediatorDriveRat,Finset.sum_apply,Pi.add_apply]
  have he := ratFitsBits_finset_sum Finset.univ _ _ (fun (e : Fin m) _ =>
    ratFitsBits_finset_sum Finset.univ _ _ (fun j _ =>
      let r := referencePhysicalPosition (.inr e) (responseActiveSite j)
      ratFitsBits_add (rationalFieldCoefficientAt_bits r q (responseRealAxis j) a (h e j).1)
        (rationalFieldCoefficientAt_bits r q (responseImagAxis j) a (ratFitsBits_mul (h e j).2 (responseImagSignRat_bits j)))))
  refine ratFitsBits_mono ?_ he
  simp only [Finset.card_univ,Fintype.card_fin]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left m (by omega)) 1

private theorem referenceCoreControlRat_bits {m w : ℕ} (i : Fin (m+1)) (f : PauliAxis → ℚ)
    (h : ∀ a, RatFitsBits w (f a)) (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    RatFitsBits (1+3*(w+1)) (referenceCoreControlRat i f q a) := by
  simp only [referenceCoreControlRat,Finset.sum_apply]
  have hCard : Fintype.card PauliAxis=3 := by decide
  simpa only [Finset.card_univ,hCard] using ratFitsBits_finset_sum Finset.univ _ _
    (fun b _ => rationalFieldCoefficientAt_bits
      (referencePhysicalPosition (.inl i) (if coreControlRight b then 2 else 0)) q b a (h b))

theorem referenceCoreControlsRat_bits {m w : ℕ} (f : Fin (m+1) → PauliAxis → ℚ) (L R : Fin m → PauliAxis → ℚ)
    (hf : ∀ i a, RatFitsBits w (f i a)) (hL : ∀ i a, RatFitsBits w (L i a)) (hR : ∀ i a, RatFitsBits w (R i a))
    (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    let v := 1+3*(w+1)
    RatFitsBits (3+(m+1)*(v+1)+m*(2*v+2)) (referenceCoreControlsRat f L R q a) := by
  intro v
  have hS := ratFitsBits_finset_sum Finset.univ _ _ (fun i _ => referenceCoreControlRat_bits i _ (hf i) q a)
  have hE := ratFitsBits_finset_sum Finset.univ _ _ (fun (e : Fin m) _ =>
    ratFitsBits_add (referenceCoreControlRat_bits e.castSucc _ (hL e) q a) (referenceCoreControlRat_bits e.succ _ (hR e) q a))
  unfold referenceCoreControlsRat
  simp only [Finset.sum_apply,Pi.add_apply]
  have h := ratFitsBits_add hS hE
  simp only [Finset.card_univ,Fintype.card_fin] at h
  apply ratFitsBits_mono _ h
  change (1+(m+1)*(v+1))+(1+m*(v+v+1+1))+1≤3+(m+1)*(v+1)+m*(2*v+2)
  rw [show v+v+1+1=2*v+2 by omega]
  omega

end QMA1D
