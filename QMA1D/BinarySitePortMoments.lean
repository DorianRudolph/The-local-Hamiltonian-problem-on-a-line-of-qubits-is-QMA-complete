import QMA1D.BinarySiteMoments

/-! Materialized occupation tables for each Part I site port. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

attribute [local irreducible] binarySiteWeightedMoment binarySiteOneMoment

def binarySitePortMoment (p : SitePort) (q : Fin 64 → BinaryRational)
    (M : Fin 127 → Matrix (Fin 8) (Fin 8) BinaryGaussianRat) (k : Fin 64) :
    Matrix (Fin 8) (Fin 8) BinaryGaussianRat × ℕ :=
  match p with
  | .single => (M (k.castLE (by decide)),1)
  | .first | .second => binarySiteWeightedMoment q (fun l => M ⟨k.val+l.val,by omega⟩)

def binarySitePortWidth (w : ℕ) : ℕ := binarySiteWeightedMomentWidth (w+binarySiteOneMomentWidth w)

def binarySitePortBudget (w : ℕ) : ℕ := binarySiteWeightedMomentBudget (w+binarySiteOneMomentWidth w)+1

theorem binarySitePortMoment_spec (p : SitePort) (q : Fin 64 → BinaryRational)
    (M : Fin 127 → Matrix (Fin 8) (Fin 8) BinaryGaussianRat) (A : Matrix (Fin 8) (Fin 8) GaussianRat)
    (t : ℚ) (w : ℕ) (k : Fin 64)
    (hq : ∀ l, (q l).Canonical ∧ (q l).value=auxSiteOccupationWeightRat t l ∧ RatFitsBits w (q l).value)
    (hM : ∀ l, (M l).map BinaryGaussianRat.value=siteRationalOneMoment A l.val ∧ ∀ i j, (M l i j).fits (binarySiteOneMomentWidth w)) :
    let R := binarySitePortMoment p q M k
    R.1.map BinaryGaussianRat.value=(match p with
      | .single => siteRationalOneMoment A k.val
      | .first | .second => siteRationalTwoMoment A t k) ∧
      (∀ i j, (R.1 i j).fits (binarySitePortWidth w)) ∧ R.2≤binarySitePortBudget w := by
  intro R
  let V := w+binarySiteOneMomentWidth w
  have hFit {x : BinaryGaussianRat} (h : x.fits (binarySiteOneMomentWidth w)) : x.fits V :=
    BinaryGaussianRat.fits_mono h (Nat.le_add_left ..)
  let T (l : Fin 64) := M ⟨k.val+l.val,by omega⟩
  obtain ⟨hExact,hW,hC⟩ := binarySiteWeightedMoment_spec q T V
    (fun l => ⟨(hq l).1,ratFitsBits_mono (Nat.le_add_right ..) (hq l).2.2⟩)
    (fun l i j => hFit ((hM ⟨k.val+l.val,by omega⟩).2 i j))
  have hEq : (binarySiteWeightedMoment q T).1.map BinaryGaussianRat.value=siteRationalTwoMoment A t k := by
    rw [hExact,siteRationalTwoMoment]
    apply Finset.sum_congr rfl
    intro l _
    rw [(hq l).2.1,show (T l).map BinaryGaussianRat.value=_ from (hM ⟨k.val+l.val,by omega⟩).1]
  have hNonSingle : (binarySiteWeightedMoment q T).1.map BinaryGaussianRat.value=siteRationalTwoMoment A t k ∧
      (∀ i j, ((binarySiteWeightedMoment q T).1 i j).fits (binarySitePortWidth w)) ∧
      (binarySiteWeightedMoment q T).2≤binarySitePortBudget w := ⟨hEq,hW,hC.trans (Nat.le_succ _)⟩
  cases p with
  | first =>
    simp only [R,binarySitePortMoment]
    exact hNonSingle
  | second =>
    simp only [R,binarySitePortMoment]
    exact hNonSingle
  | single =>
    simp only [R,binarySitePortMoment]
    refine ⟨(hM (k.castLE (by decide))).1,fun i j => ?_,Nat.le_add_left 1 _⟩
    apply BinaryGaussianRat.fits_mono ((hM (k.castLE (by decide))).2 i j)
    unfold binarySitePortWidth binarySiteWeightedMomentWidth
    omega

def binarySitePortMoments (p : SitePort) (q : Fin 64 → BinaryRational)
    (A : Matrix (Fin 8) (Fin 8) BinaryGaussianRat) : (Fin 64 → Matrix (Fin 8) (Fin 8) BinaryGaussianRat) × ℕ :=
  let M := eagerFiniteVector (fun k : Fin 127 => binarySiteOneMoment A k.val)
  let R := eagerFiniteVector (fun k => binarySitePortMoment p q (fun l => (M l).1) k)
  ((fun k => (R k).1),(∑ k, (R k).2)+(∑ l, (M l).2)+1)

def binarySitePortMomentsBudget (w : ℕ) : ℕ := 64*binarySitePortBudget w+127*binarySiteOneMomentBudget w+1

attribute [local irreducible] binarySitePortMoment

theorem binarySitePortMoments_spec (p : SitePort) (q : Fin 64 → BinaryRational)
    (A : Matrix (Fin 8) (Fin 8) BinaryGaussianRat) (t : ℚ) (w : ℕ)
    (hq : ∀ l, (q l).Canonical ∧ (q l).value=auxSiteOccupationWeightRat t l ∧ RatFitsBits w (q l).value)
    (hA : ∀ i j, (A i j).fits w) :
    let R := binarySitePortMoments p q A
    (∀ k, (R.1 k).map BinaryGaussianRat.value=(match p with
      | .single => siteRationalOneMoment (A.map BinaryGaussianRat.value) k.val
      | .first | .second => siteRationalTwoMoment (A.map BinaryGaussianRat.value) t k) ∧
      ∀ i j, (R.1 k i j).fits (binarySitePortWidth w)) ∧ R.2≤binarySitePortMomentsBudget w := by
  intro R
  let M := eagerFiniteVector (fun k : Fin 127 => binarySiteOneMoment A k.val)
  let P := eagerFiniteVector (fun k => binarySitePortMoment p q (fun l => (M l).1) k)
  have hM (k : Fin 127) := binarySiteOneMoment_spec A k.val w (by omega) hA
  have hP (k : Fin 64) := binarySitePortMoment_spec p q (fun l => (M l).1) (A.map BinaryGaussianRat.value) t w k hq
    (fun l => by
      simp only [M,eagerFiniteVector_eq]
      exact ⟨(hM l).1,(hM l).2.1⟩)
  refine ⟨fun k => ?_,?_⟩
  · simp only [R,binarySitePortMoments,eagerFiniteVector_eq]
    dsimp only [M] at hP
    simp only [eagerFiniteVector_eq] at hP
    exact ⟨(hP k).1,(hP k).2.1⟩
  · have hRC : (∑ k : Fin 64, (P k).2)≤64*binarySitePortBudget w := by
      calc
        _ ≤ ∑ _ : Fin 64, binarySitePortBudget w := Finset.sum_le_sum (fun k _ => by
          simpa only [P,eagerFiniteVector_eq] using (hP k).2.2)
        _ = _ := by simp
    have hMC : (∑ k : Fin 127, (M k).2)≤127*binarySiteOneMomentBudget w := by
      calc
        _ ≤ ∑ _ : Fin 127, binarySiteOneMomentBudget w := Finset.sum_le_sum (fun k _ => by
          simpa only [M,eagerFiniteVector_eq] using (hM k).2.2)
        _ = _ := by simp
    change (∑ k : Fin 64, (P k).2)+(∑ l : Fin 127, (M l).2)+1≤_
    unfold binarySitePortMomentsBudget
    exact Nat.add_le_add_right (Nat.add_le_add hRC hMC) 1

end QMA1D
