import QMA1D.PartIIFieldProgram
import QMA1D.ResponseRationalByproducts
import QMA1D.CoreBisection

/-! Rational coefficient assembly for the fixed-exchange chain and its scalar offset. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def rationalMediatorOtherAxis (q : Fin 10) : PauliAxis :=
  ![.Z,.X,.Z,.Y,.X,.Z,.Y,.X,.Z,.X] q

def referenceInteriorFieldRat (q : Fin 10) (a : PauliAxis) : ℚ :=
  if q=0 ∨ q=9 then 0 else
    (if a=rationalMediatorOtherAxis q then 1 else 0)-(if a=referenceSiteAxis q then 1 else 0)

def referenceUnitFieldRat (m : ℕ) (q : Fin (referenceChainLength m)) (a : PauliAxis) : ℚ :=
  let r := q.val%13
  let c := q.val/13
  if r=0 then (if 0<c ∧ a=.X then 0 else 1)
  else if r=1 then 0
  else if r=2 then (if c<m ∧ a=.Z then 0 else -1)
  else if r=3 then (if a=.Z then -1 else 0)
  else if r=12 then (if a=.X then -1 else 0)
  else referenceInteriorFieldRat ⟨r-3,by have := Nat.mod_lt q.val (by decide : 0<13); omega⟩ a

def referenceFixedSpinSignRat (j : ℕ) (a : PauliAxis) : ℚ :=
  if a≠.Z ∧ fixedGaugeBit j=1 then -1 else 1

def referenceUnitShiftRat (m p : ℕ) : ℚ := 15*(m : ℚ)-(m+1 : ℚ)*coreGroundDyadic p

abbrev ReferenceRationalFields (m : ℕ) := Fin (referenceChainLength m) → PauliAxis → ℚ

def rationalFieldCoefficientAt {m : ℕ} (q : Fin (referenceChainLength m)) (a : PauliAxis) (c : ℚ) :
    ReferenceRationalFields m := fun j b => if j=q ∧ b=a then c else 0

def responseImagSignRat (j : Fin 6) : ℚ := if j=2 ∨ j=5 then -1 else 1

def referenceMediatorDriveRat {m : ℕ} (x : Fin m → Fin 6 → GaussianRat) : ReferenceRationalFields m :=
  ∑ e : Fin m, ∑ j : Fin 6,
    let q := referencePhysicalPosition (.inr e) (responseActiveSite j)
    rationalFieldCoefficientAt q (responseRealAxis j) (x e j).re+
      rationalFieldCoefficientAt q (responseImagAxis j) ((x e j).im*responseImagSignRat j)

def referenceCoreControlRat {m : ℕ} (i : Fin (m+1)) (f : PauliAxis → ℚ) : ReferenceRationalFields m :=
  ∑ a : PauliAxis,
    rationalFieldCoefficientAt (referencePhysicalPosition (.inl i) (if coreControlRight a then 2 else 0)) a (f a)

def referenceCoreControlsRat {m : ℕ} (f : Fin (m+1) → PauliAxis → ℚ)
    (fL fR : Fin m → PauliAxis → ℚ) : ReferenceRationalFields m :=
  (∑ i,referenceCoreControlRat i (f i))+
    ∑ e : Fin m, (referenceCoreControlRat e.castSucc (fL e)+referenceCoreControlRat e.succ (fR e))

def referenceOutputFieldsRat (m : ℕ) (ε : ℚ) (drive controls : ReferenceRationalFields m) :
    ReferenceRationalFields m :=
  fun q a => referenceFixedSpinSignRat q.val a*(referenceUnitFieldRat m q a+ε*drive q a+ε^2*controls q a)

noncomputable section

private theorem referenceInteriorFieldRat_exact (q : Fin 10) (a : PauliAxis) :
    (referenceInteriorFieldRat q a : ℝ)=referenceInteriorXYZ.field q a := by
  change (referenceInteriorFieldRat q a : ℝ)=if q=0 ∨ q=9 then 0 else
    (if a=rationalMediatorOtherAxis q then 1 else 0)-(if a=referenceSiteAxis q then 1 else 0)
  unfold referenceInteriorFieldRat
  split_ifs <;> norm_num

theorem referenceUnitFieldRat_exact (m : ℕ) (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    (referenceUnitFieldRat m q a : ℝ)=(referenceUnitXYZ m).field q a := by
  simp only [referenceUnitFieldRat,referenceUnitXYZ]
  split_ifs <;> norm_num [referenceInteriorFieldRat_exact]

theorem referenceFixedSpinSignRat_exact (j : ℕ) (a : PauliAxis) :
    (referenceFixedSpinSignRat j a : ℝ)=fixedSpinSign j a := by
  unfold referenceFixedSpinSignRat fixedSpinSign
  split_ifs <;> norm_num

theorem referenceUnitShiftRat_error (m p : ℕ) :
    |(referenceUnitShiftRat m p : ℝ)-referenceUnitShift m|≤(m+1 : ℝ)/(2 : ℝ)^p := by
  simp only [referenceUnitShiftRat,referenceUnitShift,Rat.cast_sub,Rat.cast_add,Rat.cast_mul,
    Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat]
  rw [show 15*(m : ℝ)-(m+1)*(coreGroundDyadic p : ℝ)-(15*m-(m+1)*coreGroundLevel)=
    (m+1)*((coreGroundDyadic p : ℝ)-coreGroundLevel)*(-1) by ring,abs_mul,abs_mul,abs_neg,abs_one,mul_one,
    abs_of_nonneg (by positivity : 0≤(m : ℝ)+1)]
  have hP : 0≤(m : ℝ)+1 := by positivity
  exact (mul_le_mul_of_nonneg_left (coreGroundDyadic_error p) hP).trans_eq (by ring)

private theorem rationalFieldCoefficientAt_exact {m : ℕ} (q j : Fin (referenceChainLength m))
    (a b : PauliAxis) (c : ℚ) :
    (rationalFieldCoefficientAt q a c j b : ℝ)=fieldCoefficientAt q a (c : ℝ) j b := by
  unfold rationalFieldCoefficientAt fieldCoefficientAt
  split_ifs <;> norm_num

private theorem responseImagSignRat_exact (j : Fin 6) : (responseImagSignRat j : ℝ)=(responseImagSign j).re := by
  fin_cases j <;> norm_num [responseImagSignRat,responseImagSign]

theorem referenceMediatorDriveRat_exact {m : ℕ} (x : Fin m → Fin 6 → GaussianRat)
    (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    (referenceMediatorDriveRat x q a : ℝ)=referenceMediatorDriveCoefficients (fun e j => gaussianRatComplex (x e j)) q a := by
  simp only [referenceMediatorDriveRat,referenceMediatorDriveCoefficients,Finset.sum_apply,Pi.add_apply,
    Rat.cast_sum,Rat.cast_add,Rat.cast_mul,rationalFieldCoefficientAt_exact,gaussianRatComplex_re,
    gaussianRatComplex_im,responseImagSignRat_exact]

private theorem referenceCoreControlRat_exact {m : ℕ} (i : Fin (m+1)) (f : PauliAxis → ℚ)
    (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    (referenceCoreControlRat i f q a : ℝ)=referenceCoreControlCoefficients i (fun b => (f b : ℝ)) q a := by
  simp only [referenceCoreControlRat,referenceCoreControlCoefficients,Finset.sum_apply,Rat.cast_sum,
    rationalFieldCoefficientAt_exact]

theorem referenceCoreControlsRat_exact {m : ℕ} (f : Fin (m+1) → PauliAxis → ℚ)
    (fL fR : Fin m → PauliAxis → ℚ) (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    (referenceCoreControlsRat f fL fR q a : ℝ)=referenceCoreControls (fun i b => (f i b : ℝ))
      (fun e b => (fL e b : ℝ)) (fun e b => (fR e b : ℝ)) q a := by
  simp only [referenceCoreControlsRat,referenceCoreControls,Finset.sum_apply,Pi.add_apply,Rat.cast_sum,
    Rat.cast_add,referenceCoreControlRat_exact]

theorem referenceOutputFieldsRat_exact (m : ℕ) (ε : ℚ) (D C : ReferenceRationalFields m)
    (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    (referenceOutputFieldsRat m ε D C q a : ℝ)=
      (referenceOutputXYZ m (fun j b => (ε : ℝ)*(D j b : ℝ)+(ε : ℝ)^2*(C j b : ℝ))).field q a := by
  simp only [referenceOutputFieldsRat,referenceOutputXYZ,referenceGaugedXYZ,Rat.cast_mul,Rat.cast_add,
    Rat.cast_pow,referenceFixedSpinSignRat_exact,referenceUnitFieldRat_exact]
  ring

end
end QMA1D
