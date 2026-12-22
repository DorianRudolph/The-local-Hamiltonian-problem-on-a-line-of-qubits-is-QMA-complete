import QMA1D.ResponseInverseBound

/-! Projection error of an approximate two-column ground encoding. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

noncomputable section

/-- If the core has a gap of at least two above the ground projector, a small residual at
the rounded energy bounds the distance to the true ground space. -/
theorem response_projection_error {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty m] (L P : Matrix m m ℂ) (V : Matrix m n ℂ)
    (hL : L.IsHermitian) (hP : P.IsHermitian) (hPP : P * P = P) (hLP : L * P = 0)
    (hGap : (L - (2 : ℂ) • (1 - P)).PosSemidef) (s : ℝ) (hs : -1 ≤ s) :
    ‖V - P * V‖ ≤ ‖L * V + (s : ℂ) • V‖ := by
  let Q : Matrix m m ℂ := 1 - P
  let R : Matrix m m ℂ := L + (s : ℂ) • 1
  let T : Matrix m m ℂ := R + (2 : ℂ) • P
  have hPL : P * L = 0 := by
    have hh := congrArg Matrix.conjTranspose hLP
    simpa only [Matrix.conjTranspose_mul, hL.eq, hP.eq, Matrix.conjTranspose_zero] using hh
  have hQ : Q.IsHermitian := Matrix.isHermitian_one.sub hP
  have hQQ : Q * Q = Q := by
    dsimp only [Q]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hPP, sub_self, sub_zero]
  have hQNorm : ‖Q‖ ≤ 1 := by
    have hh := Matrix.l2_opNorm_conjTranspose_mul_self Q
    rw [hQ.eq, hQQ] at hh
    nlinarith [norm_nonneg Q]
  have hTI : (T - ((1 : ℝ) : ℂ) • 1).PosSemidef := by
    have hs' : 0 ≤ s + 1 := by linarith
    have hId : ((s + 1) • (1 : Matrix m m ℂ)).PosSemidef := Matrix.PosSemidef.one.smul hs'
    have hScale : (s + 1) • (1 : Matrix m m ℂ) = ((s + 1 : ℝ) : ℂ) • 1 :=
      Matrix.ext fun _ _ => Complex.real_smul
    rw [hScale] at hId
    convert hGap.add hId using 1
    dsimp only [T, R]
    simp only [Complex.ofReal_one, Complex.ofReal_add]
    module
  obtain ⟨hUnit, hInv⟩ := response_inverse_bound_of_gap T (by norm_num : (0 : ℝ) < 1) hTI
  rw [inv_one] at hInv
  have hProd : T * Q = Q * R := by
    have hPQ : P * Q = 0 := by
      dsimp only [Q]
      rw [Matrix.mul_sub, Matrix.mul_one, hPP, sub_self]
    have hLQ : L * Q = L := by
      dsimp only [Q]
      rw [Matrix.mul_sub, Matrix.mul_one, hLP, sub_zero]
    have hQL : Q * L = L := by
      dsimp only [Q]
      rw [Matrix.sub_mul, Matrix.one_mul, hPL, sub_zero]
    dsimp only [R, T]
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, hPQ, smul_zero, add_zero, hLQ, hQL, Matrix.one_mul, Matrix.mul_one]
  have hQV : Q * V = T⁻¹ * (Q * (R * V)) := by
    rw [← Matrix.mul_assoc Q R V, ← hProd, Matrix.mul_assoc T Q V, ← Matrix.mul_assoc T⁻¹ T,
      Matrix.nonsing_inv_mul T ((Matrix.isUnit_iff_isUnit_det T).1 hUnit), Matrix.one_mul]
  have hRV : R * V = L * V + (s : ℂ) • V := by
    dsimp only [R]
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
  have hDiff : Q * V = V - P * V := by
    dsimp only [Q]
    rw [Matrix.sub_mul, Matrix.one_mul]
  rw [← hRV, ← hDiff]
  calc
    _ = ‖T⁻¹ * (Q * (R * V))‖ := congrArg norm hQV
    _ ≤ ‖T⁻¹‖ * ‖Q * (R * V)‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Q * (R * V)‖ := mul_le_of_le_one_left (norm_nonneg _) hInv
    _ ≤ ‖Q‖ * ‖R * V‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖R * V‖ := mul_le_of_le_one_left (norm_nonneg _) hQNorm

end
end QMA1D
