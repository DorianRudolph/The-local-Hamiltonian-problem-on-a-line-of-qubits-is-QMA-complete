import QMA1D.CoherentRepeatedEffect
import QMA1D.XYZReadoutCircuitSemantics

/-! The exact two-outcome dilation of one signed-Pauli command on the witness. -/

namespace QMA1D

open Matrix

noncomputable section

def recordReadout {ι : Type*} (U : Matrix ι ι ℂ) (output : ι → Bool) : Matrix (ι × Bool) ι ℂ :=
  Matrix.of fun z x => if z.2=output z.1 then U z.1 x else 0

def fairReadout (ι : Type*) [DecidableEq ι] : Matrix (ι × Bool) ι ℂ :=
  Matrix.of fun z x => uniformCoinAmplitude 2 * (1 : Matrix ι ι ℂ) z.1 x

theorem uniformCoinAmplitude_sq (D : ℕ) :
    star (uniformCoinAmplitude D)*uniformCoinAmplitude D=1/(D : ℂ) := by
  change (starRingEnd ℂ) ((Real.sqrt (1/(D : ℝ)) : ℝ) : ℂ)*_=_
  rw [uniformCoinAmplitude,Complex.conj_ofReal,← pow_two,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
  push_cast
  rfl

theorem readout_pullback_entry {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (V : Matrix κ ι ℂ) (o : κ → Bool) (x y : ι) :
    matrixPullback V (basisReadout o) x y =
      ∑ z, if o z then star (V z x)*V z y else 0 := by
  classical
  change (Vᴴ * basisReadout o * V) x y = _
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h : (Vᴴ*basisReadout o) x z=star (V z x)*(if o z then 1 else 0) :=
    Matrix.mul_diagonal (fun z => if o z then 1 else 0) Vᴴ x z
  rw [h]
  split_ifs <;> simp

theorem recordReadout_effect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (o : ι → Bool) :
    matrixPullback (recordReadout U o) (basisReadout Prod.snd)=matrixPullback U (basisReadout o) := by
  ext x y : 1
  rw [readout_pullback_entry,readout_pullback_entry,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases hz : o z <;> simp [Fintype.sum_bool,recordReadout,hz]

theorem recordReadout_isometry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (o : ι → Bool) (hU : Uᴴ*U=1) :
    (recordReadout U o)ᴴ*recordReadout U o=1 := by
  rw [← hU]
  ext x y : 1
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases hz : o z <;> simp [Fintype.sum_bool,recordReadout,hz,Matrix.conjTranspose_apply]

theorem fairReadout_effect (ι : Type*) [Fintype ι] [DecidableEq ι] :
    matrixPullback (fairReadout ι) (basisReadout Prod.snd)=(1/2 : ℂ) • (1 : Matrix ι ι ℂ) := by
  ext x y : 1
  rw [readout_pullback_entry,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Bool.false_eq_true,ite_false,ite_true,zero_add,fairReadout,Matrix.of_apply]
  have h (z : ι) : star ((uniformCoinAmplitude 2)* (1 : Matrix ι ι ℂ) z x)*
      (uniformCoinAmplitude 2 * (1 : Matrix ι ι ℂ) z y) =
      (1/2 : ℂ) * (star ((1 : Matrix ι ι ℂ) z x)*(1 : Matrix ι ι ℂ) z y) := by
    rw [star_mul]
    have hu := uniformCoinAmplitude_sq 2
    linear_combination star ((1 : Matrix ι ι ℂ) z x)*(1 : Matrix ι ι ℂ) z y*hu
  simp only [h,Prod.fst,add_zero,← Finset.mul_sum,Matrix.smul_apply,smul_eq_mul]
  change (1/2 : ℂ) * (((1 : Matrix ι ι ℂ)ᴴ*(1 : Matrix ι ι ℂ)) : Matrix ι ι ℂ) x y=_
  simp

theorem fairReadout_isometry (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (fairReadout ι)ᴴ*fairReadout ι=1 := by
  ext x y : 1
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,fairReadout,Matrix.conjTranspose_apply,Matrix.of_apply]
  have h (z : ι) :
      let u := uniformCoinAmplitude 2
      let x' := (1 : Matrix ι ι ℂ) z x
      let y' := (1 : Matrix ι ι ℂ) z y
      star (u*x')*(u*y')+star (u*x')*(u*y')=star x'*y' := by
    intro u x' y'
    rw [star_mul]
    have hu : star u*u=(1/2 : ℂ) := uniformCoinAmplitude_sq 2
    linear_combination 2*star x'*y'*hu
  simp only [h]
  change (((1 : Matrix ι ι ℂ)ᴴ*(1 : Matrix ι ι ℂ)) : Matrix ι ι ℂ) x y=_
  simp

def XYZMeasurementCommand.dilation {n : ℕ} (cmd : XYZMeasurementCommand n) :
    Matrix (SpinConfig 2 n × Bool) (SpinConfig 2 n) ℂ :=
  match cmd with
  | .fairBit => fairReadout _
  | .measure t b =>
    recordReadout (xyzSingleReadoutCircuit (xyzTermReadoutGates t)) (fun x => xor b (xyzTermReadoutParity t x))

theorem XYZMeasurementCommand.dilation_effect {n : ℕ} (cmd : XYZMeasurementCommand n) :
    matrixPullback cmd.dilation (basisReadout Prod.snd)=cmd.effect := by
  cases cmd with
  | fairBit =>
    change matrixPullback (fairReadout (SpinConfig 2 n)) (basisReadout Prod.snd)=_
    rw [fairReadout_effect,XYZMeasurementCommand.effect]
    norm_num
  | measure t b =>
    change matrixPullback (recordReadout (xyzSingleReadoutCircuit (xyzTermReadoutGates t))
      (fun x => xor b (xyzTermReadoutParity t x))) (basisReadout Prod.snd)=_
    rw [recordReadout_effect]
    exact xyzTermReadoutCircuit_effect t b

theorem XYZMeasurementCommand.dilation_isometry {n : ℕ} (cmd : XYZMeasurementCommand n) :
    cmd.dilationᴴ*cmd.dilation=1 := by
  cases cmd with
  | fairBit => exact fairReadout_isometry _
  | measure t b =>
    apply recordReadout_isometry
    rw [xyzTermReadoutCircuit_exact, Matrix.conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp (pauliWordReadoutBasis_isometry (xyzTermWord t))

end
end QMA1D
