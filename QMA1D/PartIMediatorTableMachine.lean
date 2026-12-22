import QMA1D.RationalTableMachine
import QMA1D.BinaryMediatorPartition

/-! The Part I mediator solve from the generated target values and drive. -/

namespace QMA1D

open Turing RationalTapeArithmetic

set_option allowUnsafeReducibility true in
attribute [local irreducible] medD

set_option maxRecDepth 2000

private theorem multiplyLinear_map (c a : ℚ) (u : List ℚ) :
    rationalMultiplyLinear a (u.map (c * ·)) =
      (rationalMultiplyLinear a u).map (c * ·) := by
  induction u with
  | nil => simp [rationalMultiplyLinear]
  | cons x xs ih =>
    cases h : rationalMultiplyLinear a xs with
    | nil =>
      have hlen := rationalMultiplyLinear_length a xs
      rw [h] at hlen
      simp at hlen
    | cons y ys =>
      simp only [List.map_cons, rationalMultiplyLinear, ih, h, List.headD_cons, List.tail_cons]
      congr 1
      · ring
      · congr 1
        ring

private theorem linearProduct_map (a c : ℚ) (u : List ℚ) :
    rationalLinearProduct (c*a) u = (rationalLinearProduct a u).map (c * ·) := by
  induction u with
  | nil => rfl
  | cons x xs ih => rw [rationalLinearProduct, ih, multiplyLinear_map, rationalLinearProduct]

private theorem mappedCoefficient (u : List ℚ) (c : ℚ) (i : ℕ) :
    ((u.map (c * ·))[i]?).getD 0 = c * (u[i]?).getD 0 := by
  rw [List.getElem?_map]
  cases u[i]? <;> simp

private def interpolationRow {n : ℕ} (a : Fin n → ℚ) (i j : Fin n) : ℚ :=
  (rationalLagrangeTerm a (fun _ => 1) j)[i.val]?.getD 0

private theorem interpolationRow_solve {n : ℕ} (a v : Fin n → ℚ) (i : Fin n) :
    (∑ j, v j * interpolationRow a i j) = rationalVandermondeSolve a v i := by
  unfold rationalVandermondeSolve
  apply Finset.sum_congr rfl
  intro j _
  unfold interpolationRow rationalLagrangeTerm
  rw [div_eq_mul_inv (v j), one_div, linearProduct_map, mappedCoefficient]

private abbrev DriveTable (n : ℕ) := CanonicalTable (n + 1)

private def drive {n : ℕ} (a : DriveTable n) : ℚ := (a.val (Fin.last n)).value

private def target {n : ℕ} (a : DriveTable n) (i : Fin n) : ℚ := (a.val i.castSucc).value

private noncomputable def partitionProgram {X A : Type} [Fintype A] {word : X → List A}
    (blank : A) (D : ℕ) (x : RationalTapeArithmetic word) : RationalTapeArithmetic word :=
  sumFin blank (fun r : Fin (D+1) => (x.pow blank r.val).div blank (constant (centralProductRat D r.val)))

private theorem partitionProgram_value {X A : Type} [Fintype A] {word : X → List A}
    (blank : A) (D : ℕ) (x : RationalTapeArithmetic word) (p : X) :
    ((partitionProgram blank D x).value p).value = centralPartitionRat D (x.value p).value := by
  simp only [partitionProgram, sumFin_value, div_rat, pow_value, constant_rat, centralPartitionRat]

private noncomputable def mediatorWeightedOutput (β : ℚ) (k : Fin (medD+1)) :
    RationalTapeArithmetic (tableWord (n := medD+1)) :=
  Fin.lastCases (tableRead (Fin.last medD)) (fun j =>
    let h := (tableRead (Fin.last medD)).pow none 2
    let x := h.mul none (constant (mediatorAddressRat β j))
    (partitionProgram none medD x).mul none (tableRead j.castSucc)) k

private noncomputable def mediatorWeighted (β : ℚ) (t : DriveTable medD) : DriveTable medD :=
  ⟨fun i => (mediatorWeightedOutput β i).value t, fun i => (mediatorWeightedOutput β i).canonical t⟩

private theorem mediatorWeighted_drive (β : ℚ) (t : DriveTable medD) :
    drive (mediatorWeighted β t) = drive t := by
  simp only [drive, mediatorWeighted, mediatorWeightedOutput, Fin.lastCases_last, tableRead_value]

private theorem mediatorWeighted_target (β : ℚ) (t : DriveTable medD) (i : Fin medD) :
    target (mediatorWeighted β t) i =
      centralPartitionRat medD (drive t ^ 2 * mediatorAddressRat β i) * target t i := by
  simp only [target, drive, mediatorWeighted, mediatorWeightedOutput, Fin.lastCases_castSucc, mul_rat,
    partitionProgram_value, pow_value, constant_rat, tableRead_value]

private noncomputable def mediatorInterpolateOutput (β : ℚ) (k : Fin (medD+1)) :
    RationalTapeArithmetic (tableWord (n := medD+1)) :=
  Fin.lastCases (tableRead (Fin.last medD)) (fun i =>
    sumFin none (fun j : Fin medD =>
      (tableRead j.castSucc).mul none (constant (interpolationRow (mediatorAddressRat β) i j)))) k

private noncomputable def mediatorInterpolate (β : ℚ) (t : DriveTable medD) : DriveTable medD :=
  ⟨fun i => (mediatorInterpolateOutput β i).value t, fun i => (mediatorInterpolateOutput β i).canonical t⟩

private theorem mediatorInterpolate_drive (β : ℚ) (t : DriveTable medD) :
    drive (mediatorInterpolate β t) = drive t := by
  simp only [drive, mediatorInterpolate, mediatorInterpolateOutput, Fin.lastCases_last, tableRead_value]

private theorem mediatorInterpolate_target (β : ℚ) (t : DriveTable medD) (i : Fin medD) :
    target (mediatorInterpolate β t) i = rationalVandermondeSolve (mediatorAddressRat β) (target t) i := by
  simpa only [target, mediatorInterpolate, mediatorInterpolateOutput, Fin.lastCases_castSucc,
    sumFin_value, mul_rat, constant_rat, tableRead_value] using
    interpolationRow_solve (mediatorAddressRat β) (target t) i

private def mediatorFixedColumn (β : ℚ) : Fin medD → ℚ :=
  rationalVandermondeSolve (mediatorAddressRat β) (fun j => mediatorAddressRat β j ^ medD)

private noncomputable def mediatorLinearForm
    (v : Fin medD → RationalTapeArithmetic (tableWord (n := medD+1))) :
    RationalTapeArithmetic (tableWord (n := medD+1)) :=
  let h := (tableRead (Fin.last medD)).pow none 2
  sumFin none (fun j : Fin medD =>
    ((constant (mediatorReadoutCorrectionRat j)).mul none (h.pow none (medD-j.val))).mul none (v j))

private theorem mediatorLinearForm_value
    (v : Fin medD → RationalTapeArithmetic (tableWord (n := medD+1))) (t : DriveTable medD) :
    ((mediatorLinearForm v).value t).value =
      ∑ j : Fin medD, mediatorReadoutCorrectionRat j * (drive t ^ 2) ^ (medD-j.val) * ((v j).value t).value := by
  simp only [mediatorLinearForm, sumFin_value, mul_rat, constant_rat, pow_value, tableRead_value, drive]

private noncomputable def mediatorCorrectionOutput (β : ℚ) (i : Fin medD) :
    RationalTapeArithmetic (tableWord (n := medD+1)) :=
  let v := fun j : Fin medD => tableRead j.castSucc
  let w := fun j => constant (mediatorFixedColumn β j)
  let scale := (mediatorLinearForm v).div none ((constant 1).sub none (mediatorLinearForm w))
  (v i).add none (scale.mul none (w i))

/-- The canonical mediator table written from prepared target coefficients and drive. -/
noncomputable def mediatorTableProgram (β : ℚ) (t : CanonicalTable (medD+1)) : CanonicalTable medD :=
  let v := mediatorInterpolate β (mediatorWeighted β t)
  tableResult (mediatorCorrectionOutput β) v

set_option maxHeartbeats 1500000 in
/-- Each mediator arithmetic stage reads the table emitted by the preceding stage. -/
noncomputable def mediatorTableProgram_polytime (β : ℚ) :
    TM2ComputableInPolyTime tableWord tableWord (mediatorTableProgram β) := by
  let W := tableWrite none (mediatorWeightedOutput β)
  let V := tableWrite none (mediatorInterpolateOutput β)
  let C := tableWrite none (mediatorCorrectionOutput β)
  let F := machineComposition_polytime (machineComposition_polytime W V none) C none
  exact F

/-- The mediator tape contains the exact rational values of the rank-one-corrected solve. -/
theorem mediatorTableProgram_value (β : ℚ) (t : CanonicalTable (medD+1)) (i : Fin medD) :
    ((mediatorTableProgram β t).val i).value =
      mediatorTableRat β (t.val (Fin.last medD)).value (fun j => (t.val j.castSucc).value) i := by
  have hv (j : Fin medD) : ((tableRead j.castSucc).value (mediatorInterpolate β (mediatorWeighted β t))).value =
      rationalVandermondeSolve (mediatorAddressRat β)
        (fun k => centralPartitionRat medD (drive t ^ 2 * mediatorAddressRat β k) * target t k) j := by
    change target (mediatorInterpolate β (mediatorWeighted β t)) j = _
    rw [mediatorInterpolate_target]
    exact congrArg (fun z => rationalVandermondeSolve (mediatorAddressRat β) z j)
      (funext (mediatorWeighted_target β t))
  simp only [mediatorTableProgram, tableResult, mediatorCorrectionOutput, add_rat, mul_rat, div_rat, sub_rat,
    mediatorLinearForm_value, constant_rat, hv, mediatorInterpolate_drive, mediatorWeighted_drive,
    mediatorFixedColumn]
  rfl

end QMA1D
