import QMA1D.BinaryCalibrationCoordinate
import QMA1D.ResponseIterationBits

/-! Polynomial cost of the rounded calibration iteration with materialized response forms. -/

namespace QMA1D

set_option maxHeartbeats 1500000

def binaryCalibrationRadius : BinaryRational := binaryEncodeRational (1/2^20)

def binaryCalibrationLoop (bits : ℕ) (F : Fin 9 → Fin 12 → Fin 12 → BinaryRational) (t : Fin 9 → BinaryRational) :
    ℕ → (Fin 9 → BinaryRational) × ℕ
  | 0 => (fun _ => binaryEncodeRational 0,1)
  | k+1 =>
    let old := binaryCalibrationLoop bits F t k
    let step := eagerFiniteVector (binaryCalibrationCoordinate bits binaryCalibrationRadius F t old.1)
    (fun i => (step i).1,old.2+(∑ i, (step i).2)+9)

theorem binaryCalibrationLoop_spec : ∃ c : ℕ, ∀ (p w bits k : ℕ)
    (F : Fin 9 → Fin 12 → Fin 12 → BinaryRational) (t : Fin 9 → BinaryRational)
    (_hF : ∀ a j k, (F a j k).Canonical ∧ RatFitsBits w (F a j k).value ∧
        (F a j k).value=responseRationalForms (responseSparseRationalGram responseInverseScale p) a j k)
    (_ht : ∀ a, (t a).Canonical ∧ RatFitsBits w (t a).value),
    let R := binaryCalibrationLoop bits F t k
    let T := responseRationalCalibrationMap p (fun a => (t a).value)
    (∀ i, (R.1 i).Canonical ∧ (R.1 i).value=responseRationalCalibrationIterate T (1/2^20) bits k i) ∧
      R.2≤1+k*(9*binaryCalibrationCoordinateBudget c (w+max bits 20+1) bits+9) := by
  obtain ⟨c,hC⟩ := binaryCalibrationCoordinate_spec
  refine ⟨c,?_⟩
  intro p w bits k F t hF ht R T
  let W := w+max bits 20+1
  have hr : binaryCalibrationRadius.Canonical ∧ RatFitsBits W binaryCalibrationRadius.value := by
    refine ⟨binaryEncodeRational_canonical _,?_⟩
    rw [binaryCalibrationRadius,binaryEncodeRational_exact,one_div]
    exact ratFitsBits_mono (by dsimp only [W]; have := le_max_right bits 20; omega)
      (ratFitsBits_inv_total (ratFitsBits_two_pow 20))
  have hFw (a : Fin 9) (j l : Fin 12) : (F a j l).Canonical ∧ RatFitsBits W (F a j l).value ∧
      (F a j l).value=responseRationalForms (responseSparseRationalGram responseInverseScale p) a j l :=
    ⟨(hF a j l).1,ratFitsBits_mono (q := W) (by dsimp only [W]; omega)
    (hF a j l).2.1,(hF a j l).2.2⟩
  have htw (a : Fin 9) : (t a).Canonical ∧ RatFitsBits W (t a).value :=
    ⟨(ht a).1,ratFitsBits_mono (q := W) (by dsimp only [W]; omega) (ht a).2⟩
  change (∀ i, ((binaryCalibrationLoop bits F t k).1 i).Canonical ∧
      ((binaryCalibrationLoop bits F t k).1 i).value=responseRationalCalibrationIterate T (1/2^20) bits k i) ∧
      (binaryCalibrationLoop bits F t k).2≤1+k*(9*binaryCalibrationCoordinateBudget c W bits+9)
  induction k with
  | zero =>
    refine ⟨fun i => ⟨binaryEncodeRational_canonical 0,binaryEncodeRational_exact 0⟩,?_⟩
    simp [binaryCalibrationLoop]
  | succ k ih =>
    let old := binaryCalibrationLoop bits F t k
    let next := binaryCalibrationCoordinate bits binaryCalibrationRadius F t old.1
    obtain ⟨hOld,hOldCost⟩ := ih
    have hX (i : Fin 9) : (old.1 i).Canonical ∧ RatFitsBits W (old.1 i).value := by
      refine ⟨(hOld i).1,?_⟩
      rw [show (old.1 i).value=_ from (hOld i).2]
      exact ratFitsBits_mono (by dsimp only [W]; omega) (responseRationalCalibrationIterate_bits T bits k i)
    have hStep (i : Fin 9) := hC p W bits binaryCalibrationRadius F t old.1 i hFw hr htw hX
    have hOldVal : (fun a => (old.1 a).value)=responseRationalCalibrationIterate T (1/2^20) bits k :=
      funext fun a => (hOld a).2
    refine ⟨?_,?_⟩
    · intro i
      simp only [binaryCalibrationLoop,eagerFiniteVector_eq,responseRationalCalibrationIterate]
      obtain ⟨hc,he,_⟩ := hStep i
      refine ⟨hc,?_⟩
      rw [show (next i).1.value=_ from he,show binaryCalibrationRadius.value=1/2^20 from binaryEncodeRational_exact _,
        hOldVal]
    · have hNextCost : (∑ i, (next i).2)≤9*binaryCalibrationCoordinateBudget c W bits := by
        exact (Finset.sum_le_sum (g := fun _ => binaryCalibrationCoordinateBudget c W bits) (fun i _ => (hStep i).2.2)).trans_eq (by simp)
      simp only [binaryCalibrationLoop,eagerFiniteVector_eq]
      change old.2+(∑ i, (next i).2)+9≤1+(k+1)*(9*binaryCalibrationCoordinateBudget c W bits+9)
      change old.2≤1+k*(9*binaryCalibrationCoordinateBudget c W bits+9) at hOldCost
      rw [Nat.add_mul,one_mul]
      omega

end QMA1D
