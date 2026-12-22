import QMA1D.MediatorRationalTables
import QMA1D.RationalReadoutBits
import QMA1D.RationalTotalBits

/-! Partition and interpolation operands for the central mediator have fixed-degree widths. -/

namespace QMA1D

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem centralPartitionRat_bits (D w p : ℕ) {x : ℚ} (hx : RatFitsBits w x)
    (hP : ∀ i : Fin (D+1), RatFitsBits p (centralProductRat D i.val)) :
    RatFitsBits (1+(D+1)*(2+D*w+p)) (centralPartitionRat D x) := by
  unfold centralPartitionRat
  have hw (i : Fin (D+1)) : RatFitsBits (1+D*w+p) (x^i.val/centralProductRat D i.val) :=
    ratFitsBits_mono (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by have := i.isLt; omega)) _) _)
      (ratFitsBits_div_total (ratFitsBits_pow hx i.val) (hP i))
  refine ratFitsBits_mono ?_ (ratFitsBits_finset_sum Finset.univ _ _ (fun i _ => hw i))
  simp only [Finset.card_univ,Fintype.card_fin]
  rw [show 1+D*w+p+1=2+D*w+p by omega]

theorem mediatorTableRat_bits (β : ℚ) : ∃ c : ℕ, ∀ {τ : ℚ} (g : Fin medD → ℚ) (w : ℕ),
    RatFitsBits w τ → (∀ j, RatFitsBits w (g j)) → ∀ i,
      RatFitsBits (rationalReadoutCorrectionBits medD (c*(w+1))) (mediatorTableRat β τ g i) := by
  obtain ⟨a,ha⟩ := finiteRatEntryBits (mediatorAddressRat β)
  obtain ⟨b,hb⟩ := finiteRatEntryBits mediatorReadoutCorrectionRat
  obtain ⟨p,hp⟩ := finiteRatEntryBits (fun i : Fin (medD+1) => centralProductRat medD i.val)
  let C := 1+(medD+1)*(2+medD*(a+3)+p)+a+b+2
  refine ⟨C,?_⟩
  intro τ g w hτ hg i
  let W := C*(w+1)
  have hτ' := ratFitsBits_pow hτ 2
  have hZ j := centralPartitionRat_bits medD _ p (ratFitsBits_mul hτ' (ha j)) hp
  have hC : C≤W := Nat.le_mul_of_pos_right _ (by omega)
  have hWa : a≤W := (show a≤C by dsimp only [C]; omega).trans hC
  have hWb : b≤W := (show b≤C by dsimp only [C]; omega).trans hC
  have hWt : 1+2*w≤W := by
    have h := Nat.mul_le_mul_right (w+1) (show 2≤C by dsimp only [C]; omega)
    change 2*(w+1)≤W at h
    omega
  have hWw : w≤W := by omega
  have hWz : 1+(medD+1)*(2+medD*(1+2*w+a)+p)≤W := by
    have hA : 1+2*w+a≤(a+3)*(w+1) := by
      rw [Nat.add_mul,Nat.mul_add,Nat.mul_one]
      omega
    have hB := Nat.mul_le_mul_left medD hA
    have hC : 2+medD*(1+2*w+a)+p≤(2+medD*(a+3)+p)*(w+1) := by
      rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc]
      have hP := Nat.le_mul_of_pos_right p (show 0<w+1 by omega)
      omega
    have he := Nat.mul_le_mul_left (medD+1) hC
    refine (Nat.add_le_add_left he 1).trans ?_
    have hW : W=1+(medD+1)*((2+medD*(a+3)+p)*(w+1))+
        (w+a*(w+1)+b*(w+1)+2*(w+1)) := by unfold W C; ring
    rw [hW]
    exact Nat.le_add_right _ _
  exact rationalReadoutCorrection_bits _ _ _ _ _ W (fun j => ratFitsBits_mono hWa (ha j))
    (fun j => ratFitsBits_mono hWb (hb j)) (fun j => ratFitsBits_mono hWz (hZ j))
    (fun j => ratFitsBits_mono hWw (hg j)) (ratFitsBits_mono hWt hτ') i

end QMA1D
