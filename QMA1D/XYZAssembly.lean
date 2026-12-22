import QMA1D.OrderedXYZ
import QMA1D.DataAuxBonds

/-! Assemble physical contributions through their scalar, field, and exchange coefficients. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

def xyzChainAdd {N : ℕ} (H K : XYZChain N) : XYZChain N where
  scalar := H.scalar + K.scalar
  exchange e a := H.exchange e a + K.exchange e a
  field q a := H.field q a + K.field q a

theorem xyzChainAdd_toMatrix {N : ℕ} (H K : XYZChain N) :
    (xyzChainAdd H K).toMatrix = H.toMatrix + K.toMatrix := by
  simp only [XYZChain.toMatrix, ← Matrix.coe_reindexLinearEquiv ℂ ℂ]
  rw [← map_add]
  apply congrArg (Matrix.reindexLinearEquiv ℂ ℂ (spinBasis 2 N) (spinBasis 2 N))
  simp only [xyzChainAdd, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
  abel

def xyzChainScale {N : ℕ} (c : ℝ) (H : XYZChain N) : XYZChain N where
  scalar := c * H.scalar
  exchange e a := c * H.exchange e a
  field q a := c * H.field q a

theorem xyzChainScale_toMatrix {N : ℕ} (c : ℝ) (H : XYZChain N) :
    (xyzChainScale c H).toMatrix = (c : ℂ) • H.toMatrix := by
  simp only [XYZChain.toMatrix, ← Matrix.coe_reindexLinearEquiv ℂ ℂ]
  rw [← map_smul]
  apply congrArg (Matrix.reindexLinearEquiv ℂ ℂ (spinBasis 2 N) (spinBasis 2 N))
  simp only [xyzChainScale, Complex.ofReal_mul, smul_add, Finset.smul_sum, smul_smul]

def xyzChainSum {N : ℕ} {ι : Type*} [Fintype ι] (H : ι → XYZChain N) : XYZChain N where
  scalar := ∑ i, (H i).scalar
  exchange e a := ∑ i, (H i).exchange e a
  field q a := ∑ i, (H i).field q a

private theorem sum_smul_swap {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]
    {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (c : α → β → κ → ℝ) (A : β → κ → M) :
    (∑ j, ∑ k, ((∑ i, c i j k : ℝ) : ℂ) • A j k) =
      ∑ i, ∑ j, ∑ k, (c i j k : ℂ) • A j k := by
  simp only [Complex.ofReal_sum, Finset.sum_smul]
  calc
    _ = ∑ j, ∑ i, ∑ k, (c i j k : ℂ) • A j k := by
      exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

theorem xyzChainSum_toMatrix {N : ℕ} {ι : Type*} [Fintype ι] (H : ι → XYZChain N) :
    (xyzChainSum H).toMatrix = ∑ i, (H i).toMatrix := by
  simp only [XYZChain.toMatrix, ← Matrix.coe_reindexLinearEquiv ℂ ℂ]
  rw [← map_sum]
  apply congrArg (Matrix.reindexLinearEquiv ℂ ℂ (spinBasis 2 N) (spinBasis 2 N))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hBond := sum_smul_swap (fun i e a => (H i).exchange e a)
    (fun e a => embedBond e (pauliMat a ⊗ₖ pauliMat a))
  have hField := sum_smul_swap (fun i q a => (H i).field q a) (fun q a => embedSite q (pauliMat a))
  simp only [xyzChainSum, hBond, hField]
  simp only [Complex.ofReal_sum, Finset.sum_smul]

/-- A single field address with no couplings. -/
def xyzChainField {N : ℕ} (q : Fin N) (a : PauliAxis) (h : ℝ) : XYZChain N :=
  xyzChainOfTerms 0 (fun x : Empty => x.elim) (fun x => x.elim) (fun _ : Unit => (q, a)) (fun _ => h)

theorem xyzChainField_toMatrix {N : ℕ} (q : Fin N) (a : PauliAxis) (h : ℝ) :
    (xyzChainField q a h).toMatrix =
      Matrix.reindex (spinBasis 2 N) (spinBasis 2 N) ((h : ℂ) • embedSite q (pauliMat a)) := by
  simp only [xyzChainField, xyzChainOfTerms_toMatrix, Complex.ofReal_zero, zero_smul,
    Fintype.sum_empty, zero_add, Fintype.sum_unique]

/-- A physical field keeps its address and gains the sign of the block rotation. -/
def pathRotatedFieldXYZ {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n)
    (q : Fin (pathParentBlockLength b)) (a : PauliAxis) (h : ℝ) : XYZChain (nPath n) :=
  let rot := cliffordPerm (pathBlockKind b) a
  xyzChainField (pathBlockQubit hn b q) rot.axis (h * (rot.sign : ℝ))

theorem pathRotatedFieldXYZ_toMatrix {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n)
    (q : Fin (pathParentBlockLength b)) (a : PauliAxis) (h : ℝ) :
    (pathRotatedFieldXYZ hn b q a h).toMatrix =
      pathRotatedPhysicalMatrix hn ((h : ℂ) •
        liftSite (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)) b
          (physicalQubitOperator q (pauliMat a))) := by
  rw [pathRotatedFieldXYZ, xyzChainField_toMatrix, pathRotatedPhysicalMatrix_apply]
  let e := pathPhysicalSpinEquiv hn
  change _ = Matrix.reindex (spinBasis 2 (nPath n)) (spinBasis 2 (nPath n))
    (pathCliffordConjugation (pathQubitKind hn) (Matrix.reindexLinearEquiv ℂ ℂ e e
      ((h : ℂ) • liftSite (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)) b
        (physicalQubitOperator q (pauliMat a)))))
  have hKind : pathQubitKind hn (pathBlockQubit hn b q) = pathBlockKind b := pathQubitKind_apply hn b q
  simp only [map_smul, Matrix.coe_reindexLinearEquiv, e, pathOrdered_liftSite_qubitOperator,
    pathCliffordConjugation_field, hKind, smul_smul, Complex.ofReal_mul, Complex.ofReal_intCast]

/-- A single matching-axis exchange address with no fields. -/
def xyzChainBond {N : ℕ} (e : Fin (N - 1)) (a : PauliAxis) (J : ℝ) : XYZChain N :=
  xyzChainOfTerms 0 (fun _ : Unit => (e, a)) (fun _ => J) (fun x : Empty => x.elim) (fun x => x.elim)

theorem xyzChainBond_toMatrix {N : ℕ} (e : Fin (N - 1)) (a : PauliAxis) (J : ℝ) :
    (xyzChainBond e a J).toMatrix =
      Matrix.reindex (spinBasis 2 N) (spinBasis 2 N) ((J : ℂ) • embedBond e (pauliMat a ⊗ₖ pauliMat a)) := by
  simp only [xyzChainBond, xyzChainOfTerms_toMatrix, Complex.ofReal_zero, zero_smul,
    Fintype.sum_empty, zero_add, add_zero, Fintype.sum_unique]

/-- The XYZ coefficients of an inserted physical block after the Clifford rotation. -/
def pathRotatedBlockXYZ {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n)
    (H : XYZChain (pathParentBlockLength b)) : XYZChain (nPath n) :=
  let rot := cliffordPerm (pathBlockKind b)
  xyzChainOfTerms H.scalar
    (fun z : Fin (pathParentBlockLength b - 1) × PauliAxis => (pathBlockBond hn b z.1, (rot z.2).axis))
    (fun z => H.exchange z.1 z.2)
    (fun z : Fin (pathParentBlockLength b) × PauliAxis => (pathBlockQubit hn b z.1, (rot z.2).axis))
    (fun z => H.field z.1 z.2 * ((rot z.2).sign : ℝ))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
theorem pathRotatedBlockXYZ_toMatrix {n : ℕ} (hn : 1 ≤ n) (b : PathParentBlock n)
    (H : XYZChain (pathParentBlockLength b)) :
    (pathRotatedBlockXYZ hn b H).toMatrix =
      pathRotatedPhysicalMatrix hn
        (liftSite (ι := fun d : PathParentBlock n => Fin (2 ^ pathParentBlockLength d)) b H.toMatrix) := by
  unfold pathRotatedBlockXYZ
  rw [xyzChainOfTerms_toMatrix, pathRotatedPhysicalMatrix_apply, pathCliffordConjugation_ordered_blockXYZ]
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Fintype.sum_prod_type]

/-- The scalar and Z fields of a physical longitudinal operator. -/
def longitudinalXYZ {q : ℕ} (c : ℝ × (Fin q → ℝ)) : XYZChain q :=
  xyzChainOfTerms (c.1 + ∑ p, c.2 p / 2)
    (fun x : Empty => x.elim) (fun x => x.elim)
    (fun p : Fin q => (p, .Z)) (fun p => -(c.2 p / 2))

theorem longitudinalXYZ_toMatrix {q : ℕ} (c : ℝ × (Fin q → ℝ)) :
    (longitudinalXYZ c).toMatrix = auxLongitudinalFields c.1 c.2 := by
  rw [longitudinalXYZ, xyzChainOfTerms_toMatrix, auxLongitudinalFields_pauliZ]
  simp only [Fintype.sum_empty, add_zero, Complex.ofReal_add]
  let e := spinBasis 2 q
  let L := Matrix.reindexLinearEquiv ℂ ℂ e e
  change L (_ + _) = _
  simp only [map_add, map_smul, map_sum]
  have hOne : L 1 = 1 := by
    change Matrix.reindex e e (1 : Matrix (SpinConfig 2 q) (SpinConfig 2 q) ℂ) = _
    simp only [Matrix.reindex_apply, Matrix.submatrix_one_equiv]
  rw [hOne]
  rfl

end
end QMA1D
