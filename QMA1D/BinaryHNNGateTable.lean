import QMA1D.HNNDyadicSchedule
import QMA1D.BinaryRationalSquareRoot
import QMA1D.BinaryGaussianRatEntries
import QMA1D.HNNGateBits

/-! Reuse a single charged dyadic square root across the entire HNN gate schedule. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def binaryGateZero : BinaryGaussianRat := binaryEncodeGaussianRat 0
def binaryGateOne : BinaryGaussianRat := binaryEncodeGaussianRat 1

def binarySingleGate (r : BinaryRational) (g : CircuitSingleGate) : Matrix (Fin 2) (Fin 2) BinaryGaussianRat :=
  let z := binaryEncodeRational 0
  match g with
  | .hadamard => !![⟨r,z⟩,⟨r,z⟩;⟨r,z⟩,⟨r.negate,z⟩]
  | .phase => !![binaryGateOne,binaryGateZero;binaryGateZero,⟨r,r⟩]
  | .phaseInv => !![binaryGateOne,binaryGateZero;binaryGateZero,⟨r,r.negate⟩]

private theorem binarySingleGate_exact (r : BinaryRational) (p : ℕ) (h : r.value=rationalHadamardFactor p)
    (g : CircuitSingleGate) :
    (binarySingleGate r g).map BinaryGaussianRat.value=dyadicCircuitSingleGate p g := by
  ext i j : 1
  cases g <;> fin_cases i <;> fin_cases j <;>
    simp [binarySingleGate,dyadicCircuitSingleGate,binaryGateOne,binaryGateZero,
      binaryEncodeGaussianRat,BinaryGaussianRat.value,binaryEncodeRational_exact,BinaryRational.negate_exact,h]

def binaryAdjacentGate (r : BinaryRational) (g : CircuitAdjacentGate) : Matrix (Fin 4) (Fin 4) BinaryGaussianRat :=
  Matrix.of fun i j =>
    let u := (finProdFinEquiv (m := 2) (n := 2)).symm i
    let v := (finProdFinEquiv (m := 2) (n := 2)).symm j
    match g with
    | .left a => if u.2=v.2 then binarySingleGate r a u.1 v.1 else binaryGateZero
    | .right a => if u.1=v.1 then binarySingleGate r a u.2 v.2 else binaryGateZero
    | .cnot => if i.val=(if j.val<2 then j.val else 5-j.val) then binaryGateOne else binaryGateZero
    | .swap => if i.val=(if j.val=1 then 2 else if j.val=2 then 1 else j.val) then binaryGateOne else binaryGateZero

private theorem binaryAdjacentGate_exact (r : BinaryRational) (p : ℕ) (h : r.value=rationalHadamardFactor p)
    (g : CircuitAdjacentGate) :
    (binaryAdjacentGate r g).map BinaryGaussianRat.value=dyadicCircuitAdjacentGate p g := by
  have h₀ : binaryGateZero.value=0 := binaryEncodeGaussianRat_value 0
  have h₁ : binaryGateOne.value=1 := binaryEncodeGaussianRat_value 1
  ext i j : 1
  cases g with
  | left a =>
    have hV (i j) := congrArg (fun M : Matrix (Fin 2) (Fin 2) GaussianRat => M i j) (binarySingleGate_exact r p h a)
    simp only [binaryAdjacentGate,dyadicCircuitAdjacentGate,Matrix.map_apply,Matrix.of_apply,Matrix.reindex_apply,
      Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply]
    split <;> simp_all only [ite_true,ite_false,mul_one,mul_zero,h₀,Matrix.map_apply]
  | right a =>
    have hV (i j) := congrArg (fun M : Matrix (Fin 2) (Fin 2) GaussianRat => M i j) (binarySingleGate_exact r p h a)
    simp only [binaryAdjacentGate,dyadicCircuitAdjacentGate,Matrix.map_apply,Matrix.of_apply,Matrix.reindex_apply,
      Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.one_apply]
    split <;> simp_all only [ite_true,ite_false,one_mul,zero_mul,h₀,Matrix.map_apply]
  | cnot => fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁
  | swap => fin_cases i <;> fin_cases j <;> first | exact h₀ | exact h₁

def binaryHNNGateTable {w : ℕ} (g : FiniteAdjacentCircuit w) (p : ℕ) :
    (Fin (2*w*(g.length+1)-1) → Matrix (Fin 4) (Fin 4) BinaryGaussianRat) × ℕ :=
  let r := binaryRationalSqrtDyadic (binaryEncodeRational (1/2)) p
  let table := eagerFiniteVector fun i : Fin (2*w*(g.length+1)-1) =>
    eagerFiniteMatrix (match hnnWireGateSlot w g i.val with
      | none => Matrix.of fun a b => if a=b then binaryGateOne else binaryGateZero
      | some a => binaryAdjacentGate r.1 a)
  (table,r.2+32*(2*w*(g.length+1))*(w+g.length+1))

theorem binaryHNNGateTable_exact {w : ℕ} (g : FiniteAdjacentCircuit w) (p : ℕ)
    (i : Fin (2*w*(g.length+1)-1)) :
    ((binaryHNNGateTable g p).1 i).map BinaryGaussianRat.value=hnnDyadicGateSchedule g p i := by
  let r := binaryRationalSqrtDyadic (binaryEncodeRational (1/2)) p
  have hr : r.1.value=rationalHadamardFactor p :=
    (binaryRationalSqrtDyadic_exact _ p (binaryEncodeRational_canonical _)).2.trans (by
      simp only [binaryEncodeRational_exact,rationalHadamardFactor])
  simp only [binaryHNNGateTable,eagerFiniteVector_eq,eagerFiniteMatrix_eq,hnnDyadicGateSchedule]
  split
  · rename_i hSlot
    rw [hSlot]
    ext a b : 1
    by_cases h : a=b <;> simp [h,Matrix.one_apply,binaryGateZero,binaryGateOne,binaryEncodeGaussianRat_value]
  · rename_i x hSlot
    rw [hSlot]
    exact binaryAdjacentGate_exact r.1 p hr x

theorem binaryHNNGateTable_cost {w : ℕ} (g : FiniteAdjacentCircuit w) (p : ℕ) :
    (binaryHNNGateTable g p).2≤binaryRationalSqrtDyadicBudget 2 p+32*(2*w*(g.length+1))*(w+g.length+1) := by
  have h : RatFitsBits 2 (binaryEncodeRational (1/2)).value := by
    rw [binaryEncodeRational_exact]
    norm_num [RatFitsBits]
  exact Nat.add_le_add_right (binaryRationalSqrtDyadic_cost _ p 2 (binaryEncodeRational_canonical _) h) _

theorem binaryHNNGateTable_bits {w : ℕ} (g : FiniteAdjacentCircuit w) (p : ℕ)
    (i : Fin (2*w*(g.length+1)-1)) (j k : Fin 4) :
    ((binaryHNNGateTable g p).1 i j k).fits (p+1) := by
  let r := binaryRationalSqrtDyadic (binaryEncodeRational (1/2)) p
  let S := (binaryHNNGateTable g p).1 i j k
  have hr : r.1.Canonical := (binaryRationalSqrtDyadic_exact _ p (binaryEncodeRational_canonical _)).1
  have hNeg : r.1.negate.Canonical := BinaryRational.negate_canonical hr
  have h₀ : (binaryEncodeRational 0).Canonical := binaryEncodeRational_canonical 0
  have hGate₀ : binaryGateZero.re.Canonical ∧ binaryGateZero.im.Canonical :=
    ⟨binaryEncodeRational_canonical _,binaryEncodeRational_canonical _⟩
  have hGate₁ : binaryGateOne.re.Canonical ∧ binaryGateOne.im.Canonical :=
    ⟨binaryEncodeRational_canonical _,binaryEncodeRational_canonical _⟩
  have hSingle (a : CircuitSingleGate) (x y : Fin 2) :
      (binarySingleGate r.1 a x y).re.Canonical ∧ (binarySingleGate r.1 a x y).im.Canonical := by
    cases a <;> fin_cases x <;> fin_cases y
    all_goals first
      | exact hGate₀
      | exact hGate₁
      | exact ⟨hr,h₀⟩
      | exact ⟨hNeg,h₀⟩
      | exact ⟨hr,hr⟩
      | exact ⟨hr,hNeg⟩
  have hAdjacent (a : CircuitAdjacentGate) :
      (binaryAdjacentGate r.1 a j k).re.Canonical ∧ (binaryAdjacentGate r.1 a j k).im.Canonical := by
    cases a <;> simp only [binaryAdjacentGate,Matrix.of_apply]
    all_goals split_ifs <;> first | exact hGate₀ | exact hGate₁ | exact hSingle ..
  have hCan : S.re.Canonical ∧ S.im.Canonical := by
    simp only [S,binaryHNNGateTable,eagerFiniteVector_eq,eagerFiniteMatrix_eq]
    cases hs : hnnWireGateSlot w g i.val with
    | none =>
      simp only [Matrix.of_apply]
      by_cases h : j=k
      · simpa only [h,ite_true] using hGate₁
      · simpa only [if_neg h] using hGate₀
    | some a => exact hAdjacent a
  have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) GaussianRat => M j k) (binaryHNNGateTable_exact g p i)
  change S.value=_ at he
  exact BinaryGaussianRat.fits_of_value hCan (he.symm ▸ hnnDyadicGateSchedule_bits g p i j k)

end QMA1D
