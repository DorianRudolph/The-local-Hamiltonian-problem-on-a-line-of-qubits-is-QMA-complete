import QMA1D.BinarySiteTable
import QMA1D.BinaryMediatorPartition
import QMA1D.RationalPartITableBits

/-! Charged construction of every site and mediator table along the Part I path. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def binaryPathBondTarget {n : ℕ} (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat)
    (e : Fin (n-1)) : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) BinaryGaussianRat :=
  let A := Matrix.reindex finProdFinEquiv.symm finProdFinEquiv.symm (H e)
  if pathSiteIsOdd (bondLeft e) then A else Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) A

private theorem binaryPathBondTarget_exact {n : ℕ} (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat)
    (e : Fin (n-1)) :
    (binaryPathBondTarget H e).map BinaryGaussianRat.value=rationalPathBondTarget (fun j => (H j).map BinaryGaussianRat.value) e := by
  unfold binaryPathBondTarget rationalPathBondTarget
  split <;> rfl

private theorem binaryPathBondTarget_bits {n w : ℕ} (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat)
    (hH : ∀ e i j, (H e i j).fits w) (e : Fin (n-1)) (i j : Fin 8 × Fin 8) :
    (binaryPathBondTarget H e i j).fits w := by
  unfold binaryPathBondTarget
  split <;> exact hH e _ _

def binaryPathSiteTables {n : ℕ} (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat)
    (t s μ : BinaryRational) (stride extra contact p : ℕ) : (Fin (n-1) → Fin 64 × Fin 64 → BinaryRational) × ℕ :=
  let k := siteContactPrecision (p+extra) contact
  let T := eagerFiniteVector fun e => binarySiteBondTable (pathOddPort e) (pathEvenPort e) t s μ (p+extra) k (stride*p) (binaryPathBondTarget H e)
  ((fun e => (T e).1),(∑ e, (T e).2)+(n-1)*(4096+n)+1)

theorem binaryPathSiteTables_spec : ∃ a b : ℕ, ∀ {n w : ℕ} (H : Fin (n-1) → Matrix (Fin 64) (Fin 64) BinaryGaussianRat)
    (t s μ : BinaryRational) (stride extra contact p : ℕ),
    (t.Canonical ∧ RatFitsBits w t.value) → (s.Canonical ∧ RatFitsBits w s.value) →
    (μ.Canonical ∧ RatFitsBits w μ.value) → (∀ e i j, (H e i j).fits w) →
    let R := binaryPathSiteTables H t s μ stride extra contact p
    (∀ e j, (R.1 e j).Canonical ∧ (R.1 e j).value=rationalPathSiteTables (fun i => (H i).map BinaryGaussianRat.value)
      t.value s.value μ.value stride extra contact p e j) ∧
    R.2≤(n-1)*binarySiteBondTableBudget a b w (p+extra) (siteContactPrecision (p+extra) contact) (stride*p)+(n-1)*(4096+n)+1 := by
  obtain ⟨a,b,hT⟩ := binarySiteBondTable_spec
  refine ⟨a,b,?_⟩
  intro n w H t s μ stride extra contact p ht hs hμ hH R
  let k := siteContactPrecision (p+extra) contact
  let T := eagerFiniteVector fun e => binarySiteBondTable (pathOddPort e) (pathEvenPort e) t s μ (p+extra) k (stride*p) (binaryPathBondTarget H e)
  have h (e : Fin (n-1)) := hT (pathOddPort e) (pathEvenPort e) t s μ w (p+extra) k (stride*p) (binaryPathBondTarget H e)
    ht.1 ht.2 hs.1 hs.2 hμ.1 hμ.2 (binaryPathBondTarget_bits H hH e)
  refine ⟨fun e j => ?_,?_⟩
  · simp only [R,binaryPathSiteTables,eagerFiniteVector_eq]
    simpa only [k,binaryPathBondTarget_exact,rationalPathSiteTables,siteScheduledLookup] using (h e).1 j
  · have hSum : (∑ e : Fin (n-1), (T e).2)≤(n-1)*binarySiteBondTableBudget a b w (p+extra) k (stride*p) := by
      calc
        _ ≤ ∑ _ : Fin (n-1), binarySiteBondTableBudget a b w (p+extra) k (stride*p) :=
          Finset.sum_le_sum (fun e _ => by simpa only [T,eagerFiniteVector_eq] using (h e).2)
        _ = _ := by simp
    change (∑ e : Fin (n-1), (T e).2)+(n-1)*(4096+n)+1≤_
    exact Nat.add_le_add_right (Nat.add_le_add_right hSum _) _

def binaryPathMediatorTarget {n : ℕ} (Q : Fin (n-1) → Fin 64 × Fin 64 → BinaryRational)
    (e : Fin (n-1)) (k : Fin medD) : BinaryRational :=
  let a := (finProdFinEquiv : Fin 64 × Fin 64 ≃ Fin medD).symm k
  Q e (if pathSiteIsOdd (bondLeft e) then a else a.swap)

def binaryPathMediatorTables {n : ℕ} (β : ℚ) (τ : BinaryRational) (Q : Fin (n-1) → Fin 64 × Fin 64 → BinaryRational) :
    (Fin (n-1) → Fin medD → BinaryRational) × ℕ :=
  let R := eagerFiniteVector fun e => binaryMediatorTable β τ (binaryPathMediatorTarget Q e)
  ((fun e => (R e).1),(∑ e, (R e).2)+(n-1)*(medD+n)+1)

theorem binaryPathMediatorTables_spec (β : ℚ) : ∃ a c d : ℕ, ∀ {n w : ℕ} (τ : BinaryRational)
    (Q : Fin (n-1) → Fin 64 × Fin 64 → BinaryRational), (τ.Canonical ∧ RatFitsBits w τ.value) →
    (∀ e j, (Q e j).Canonical ∧ RatFitsBits w (Q e j).value) →
    let R := binaryPathMediatorTables β τ Q
    (∀ e j, (R.1 e j).Canonical ∧ (R.1 e j).value=rationalPathMediatorSolution β τ.value (fun e j => (Q e j).value) e j) ∧
      R.2≤(n-1)*binaryMediatorTableBudget a c d w+(n-1)*(medD+n)+1 := by
  obtain ⟨a,c,d,hT⟩ := binaryMediatorTable_spec β
  refine ⟨a,c,d,?_⟩
  intro n w τ Q hτ hQ R
  let T := eagerFiniteVector fun e => binaryMediatorTable β τ (binaryPathMediatorTarget Q e)
  have h (e : Fin (n-1)) := hT τ (binaryPathMediatorTarget Q e) w hτ.1 hτ.2 (fun j => hQ e _)
  refine ⟨fun e j => ?_,?_⟩
  · simp only [R,binaryPathMediatorTables,eagerFiniteVector_eq]
    have he : (fun k => (binaryPathMediatorTarget Q e k).value)=rationalPathMediatorTarget (fun e j => (Q e j).value) e := rfl
    simpa only [rationalPathMediatorSolution,he] using (h e).1 j
  · have hSum : (∑ e : Fin (n-1), (T e).2)≤(n-1)*binaryMediatorTableBudget a c d w := by
      calc
        _ ≤ ∑ _ : Fin (n-1), binaryMediatorTableBudget a c d w :=
          Finset.sum_le_sum (fun e _ => by simpa only [T,eagerFiniteVector_eq] using (h e).2)
        _ = _ := by simp
    change (∑ e : Fin (n-1), (T e).2)+(n-1)*(medD+n)+1≤_
    exact Nat.add_le_add_right (Nat.add_le_add_right hSum _) _

end QMA1D
