import QMA1D.HNNHamiltonianClockSupport

/-! Reindex the zero-penalty physical space by clock components and their data fibers. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

noncomputable section

instance hnnAllowedClock_fintype (width rounds : ℕ) : Fintype (HNNAllowedClock width rounds) :=
  Fintype.ofInjective (fun c : HNNAllowedClock width rounds => fun j : Fin (2*width*rounds) => c.val j.val)
    (by
      intro a b h
      apply Subtype.ext
      funext j
      by_cases hj : j<2*width*rounds
      · exact congrFun h ⟨j,hj⟩
      · rw [a.property.2 j (by omega),b.property.2 j (by omega)])

def hnnPhysicalClock {width rounds : ℕ} (x : HNNAllowedPhysicalBasis width (2*width*rounds)) :
    HNNAllowedClock width rounds :=
  ⟨hnnPhysicalLabel x.val,x.property,fun j hj => by simp [hnnPhysicalLabel,show ¬j<2*width*rounds by omega]⟩

def hnnAllowedPhysicalFiberEquiv (width rounds : ℕ) :
    HNNAllowedPhysicalBasis width (2*width*rounds) ≃
      (Σ c : HNNAllowedClock width rounds, HNNConfigurationFiber (2*width*rounds) c.val) where
  toFun x := ⟨hnnPhysicalClock x,⟨x.val,fun j => (hnnPhysicalLabel_in_range x.val j).symm⟩⟩
  invFun u := ⟨u.2.val,by rw [hnnPhysicalLabel_fiber u.1 u.2]; exact u.1.property.1⟩
  left_inv x := Subtype.ext rfl
  right_inv := by
    rintro ⟨c,x⟩
    have h : hnnPhysicalLabel x.val=c.val := hnnPhysicalLabel_fiber c x
    apply Sigma.ext
    · exact Subtype.ext h
    · rcases c with ⟨c,hC⟩
      rcases x with ⟨x,hX⟩
      dsimp only at h
      subst c
      exact heq_of_eq (Subtype.ext rfl)

def hnnClockPathCoordinate (width rounds : ℕ) (hw : 2 ≤ width) :=
  let g := hnnClockGraph width rounds hw
  Σ s : g.PathStart, Σ t : Fin (g.pathEndIndex s.val+1),
    HNNConfigurationFiber (2*width*rounds) (g.pathVertex s.val t.val).val

private def hnnClockPathFiberEquiv (width rounds : ℕ) (hw : 2 ≤ width) :
    hnnClockPathCoordinate width rounds hw ≃
      (Σ c : HNNAllowedClock width rounds, HNNConfigurationFiber (2*width*rounds) c.val) :=
  let g := hnnClockGraph width rounds hw
  (Equiv.sigmaAssoc (fun (s : g.PathStart) (t : Fin (g.pathEndIndex s.val+1)) =>
    HNNConfigurationFiber (2*width*rounds) (g.pathVertex s.val t.val).val)).symm.trans
      (Equiv.sigmaCongr g.componentEquiv fun _ => Equiv.refl _)

def hnnAllowedPhysicalPathEquiv (width rounds : ℕ) (hw : 2 ≤ width) :
    HNNAllowedPhysicalBasis width (2*width*rounds) ≃ hnnClockPathCoordinate width rounds hw :=
  (hnnAllowedPhysicalFiberEquiv width rounds).trans (hnnClockPathFiberEquiv width rounds hw).symm

@[simp] theorem hnnAllowedPhysicalPathEquiv_symm_val (width rounds : ℕ) (hw : 2 ≤ width)
    (s : (hnnClockGraph width rounds hw).PathStart)
    (t : Fin ((hnnClockGraph width rounds hw).pathEndIndex s.val+1))
    (x : HNNConfigurationFiber (2*width*rounds) ((hnnClockGraph width rounds hw).pathVertex s.val t.val).val) :
    ((hnnAllowedPhysicalPathEquiv width rounds hw).symm ⟨s,t,x⟩).val=x.val := rfl

instance hnnClockPathCoordinate_fintype (width rounds : ℕ) (hw : 2 ≤ width) :
    Fintype (hnnClockPathCoordinate width rounds hw) := Fintype.ofEquiv _ (hnnAllowedPhysicalPathEquiv width rounds hw)

theorem hnnAllowedBasisColumns_pullback (width length : ℕ)
    (A : Matrix (HNNPhysicalBasis length) (HNNPhysicalBasis length) ℂ) :
    matrixPullback (hnnAllowedBasisColumns width length) A = A.submatrix Subtype.val Subtype.val := by
  ext i j : 1
  simp [matrixPullback_eq_mul,hnnAllowedBasisColumns,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.submatrix_apply,apply_ite,ite_mul,mul_ite]

end
end QMA1D
