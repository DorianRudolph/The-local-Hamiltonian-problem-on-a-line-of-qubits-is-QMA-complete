import QMA1D.CoreFieldMap

/-! Explicit eigenvectors for the traceless part of the projected longitudinal field. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

noncomputable section

def twoLevelPauliMatrix (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(z : ℂ),(x : ℂ)-(y : ℂ)*Complex.I; (x : ℂ)+(y : ℂ)*Complex.I,-(z : ℂ)]

def twoLevelAxisLength (x y z : ℝ) : ℝ := Real.sqrt (x^2+y^2+z^2)

def twoLevelAxisSeed (positiveZ : Bool) (x y z : ℝ) : ℂ × ℂ :=
  let r := twoLevelAxisLength x y z
  if positiveZ then ((r+z : ℝ), (x : ℂ)+(y : ℂ)*Complex.I)
  else ((x : ℂ)-(y : ℂ)*Complex.I, (r-z : ℝ))

def twoLevelSeedMatrix (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![u,-star v; v,star u]

def twoLevelAxisBasis (positiveZ : Bool) (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let q := twoLevelAxisSeed positiveZ x y z
  let s := Real.sqrt (Complex.normSq q.1+Complex.normSq q.2)
  ((s⁻¹ : ℝ) : ℂ) • twoLevelSeedMatrix q.1 q.2

private theorem twoLevelSeedMatrix_gram (u v : ℂ) :
    (twoLevelSeedMatrix u v)ᴴ * twoLevelSeedMatrix u v =
      ((Complex.normSq u+Complex.normSq v : ℝ) : ℂ) • 1 := by
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [twoLevelSeedMatrix,Matrix.conjTranspose_apply,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.smul_apply,Matrix.one_apply,← Complex.normSq_eq_conj_mul_self,Complex.star_def] <;> ring

private theorem twoLevelSeedMatrix_transports (u v : ℂ) (x y z r : ℝ)
    (h₀ : (z : ℂ)*u+((x : ℂ)-(y : ℂ)*Complex.I)*v=(r : ℂ)*u)
    (h₁ : ((x : ℂ)+(y : ℂ)*Complex.I)*u-(z : ℂ)*v=(r : ℂ)*v) :
    twoLevelPauliMatrix x y z * twoLevelSeedMatrix u v =
      twoLevelSeedMatrix u v * (Matrix.diagonal ![(r : ℂ),-(r : ℂ)]) := by
  have hc₀ := congrArg (star : ℂ → ℂ) h₀
  have hc₁ := congrArg (star : ℂ → ℂ) h₁
  simp only [star_add,star_sub,star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I] at hc₀ hc₁
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    simp [twoLevelPauliMatrix,twoLevelSeedMatrix,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.diagonal_apply,Complex.star_def] <;>
    first | linear_combination h₀ | linear_combination h₁ | linear_combination hc₁ | linear_combination -hc₀

theorem twoLevelAxisBasis_diagonalizes (x y z : ℝ) (hn : 0<x^2+y^2+z^2)
    (positiveZ : Bool) (hSign : if positiveZ then 0≤z else z≤0) :
    let U := twoLevelAxisBasis positiveZ x y z
    let r := twoLevelAxisLength x y z
    Uᴴ*U=1 ∧ Uᴴ*twoLevelPauliMatrix x y z*U=Matrix.diagonal ![(r : ℂ),-(r : ℂ)] := by
  let r := twoLevelAxisLength x y z
  let q := twoLevelAxisSeed positiveZ x y z
  let s := Real.sqrt (Complex.normSq q.1+Complex.normSq q.2)
  let W := twoLevelSeedMatrix q.1 q.2
  let U := twoLevelAxisBasis positiveZ x y z
  have hr : 0<r := Real.sqrt_pos.mpr hn
  have hR : r^2=x^2+y^2+z^2 := Real.sq_sqrt hn.le
  have hR' : (r : ℂ)^2=(x : ℂ)^2+(y : ℂ)^2+(z : ℂ)^2 := by exact_mod_cast hR
  have hS : 0<s := by
    unfold s
    apply Real.sqrt_pos.mpr
    cases positiveZ
    · have h : 0<r-z := sub_pos.mpr ((show z≤0 from hSign).trans_lt hr)
      exact add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr h.ne'))
    · have h : 0<r+z := add_pos_of_pos_of_nonneg hr (show 0≤z from hSign)
      exact add_pos_of_pos_of_nonneg (Complex.normSq_pos.mpr (Complex.ofReal_ne_zero.mpr h.ne'))
        (Complex.normSq_nonneg _)
  have hSq : s^2=Complex.normSq q.1+Complex.normSq q.2 :=
    Real.sq_sqrt (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  have hG : Uᴴ*U=1 := by
    change ((((s⁻¹ : ℝ) : ℂ) • W)ᴴ)*(((s⁻¹ : ℝ) : ℂ) • W)=1
    rw [Matrix.conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    change _ • (Wᴴ*W)=1
    rw [show Wᴴ*W=(((s^2 : ℝ) : ℂ)) • 1 by rw [hSq]; exact twoLevelSeedMatrix_gram _ _,
      smul_smul,← Complex.ofReal_mul,← Complex.ofReal_mul,← pow_two]
    have hCoef : s⁻¹^2*s^2=1 := by rw [← mul_pow,inv_mul_cancel₀ hS.ne',one_pow]
    rw [hCoef,Complex.ofReal_one,one_smul]
  have hProd : ((x : ℂ)-(y : ℂ)*Complex.I)*((x : ℂ)+(y : ℂ)*Complex.I) =
      (x : ℂ)^2+(y : ℂ)^2 := by
    calc
      _ = (x : ℂ)^2-(y : ℂ)^2*Complex.I^2 := by ring
      _ = _ := by rw [Complex.I_sq]; ring
  have hProd' : ((x : ℂ)+(y : ℂ)*Complex.I)*((x : ℂ)-(y : ℂ)*Complex.I) =
      (x : ℂ)^2+(y : ℂ)^2 := (mul_comm _ _).trans hProd
  have hQ0 : twoLevelAxisSeed false x y z=((x : ℂ)-(y : ℂ)*Complex.I, ((r-z : ℝ) : ℂ)) := rfl
  have hQ1 : twoLevelAxisSeed true x y z=(((r+z : ℝ) : ℂ), (x : ℂ)+(y : ℂ)*Complex.I) := rfl
  have hW : twoLevelPauliMatrix x y z * W =
      W * Matrix.diagonal ![(r : ℂ),-(r : ℂ)] := by
    apply twoLevelSeedMatrix_transports
    all_goals
      cases positiveZ <;> simp only [q,hQ0,hQ1,Complex.ofReal_add,Complex.ofReal_sub,hProd,hProd'] <;>
        ring_nf <;> linear_combination -hR'
  have hU : twoLevelPauliMatrix x y z * U =
      U * Matrix.diagonal ![(r : ℂ),-(r : ℂ)] := by
    change twoLevelPauliMatrix x y z * (((s⁻¹ : ℝ) : ℂ) • W) = _
    rw [Matrix.mul_smul,hW,← Matrix.smul_mul]
    rfl
  change Uᴴ*U=1 ∧ Uᴴ*twoLevelPauliMatrix x y z*U=_
  exact ⟨hG,by rw [Matrix.mul_assoc,hU,← Matrix.mul_assoc,hG,Matrix.one_mul]⟩

end
end QMA1D
