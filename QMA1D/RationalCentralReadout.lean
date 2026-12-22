import QMA1D.RationalLagrangeReadout
import QMA1D.ReadoutBounds

/-! The exact rational central readout is well-defined throughout the certified drive range. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def rationalCentralReadout {D : ℕ} (a c z : Fin D → ℚ) (h : ℚ) : Matrix (Fin D) (Fin D) ℚ :=
  Matrix.of fun j r => (a j^r.val - c r*h^(D-r.val)*a j^D)/z j

theorem rationalReadoutCorrection_den_ne_zero {D : ℕ} (a c z : Fin D → ℚ) (h : ℚ)
    (ha : Function.Injective a) (hInject : Function.Injective (rationalCentralReadout a c z h).mulVec) :
    1 - (∑ r : Fin D, c r*h^(D-r.val)*rationalVandermondeSolve a (fun j => a j^D) r)≠0 := by
  let w := rationalVandermondeSolve a (fun j => a j^D)
  let L (u : Fin D → ℚ) := ∑ r : Fin D, c r*h^(D-r.val)*u r
  change 1-L w≠0
  intro hZ
  have hL : L w=1 := (sub_eq_zero.mp hZ).symm
  have hV := rationalVandermondeSolve_exact a (fun j => a j^D) ha
  have hW : (rationalCentralReadout a c z h).mulVec w=0 := by
    funext j
    change (∑ r : Fin D, ((a j^r.val-c r*h^(D-r.val)*a j^D)/z j)*w r)=0
    simp only [div_eq_mul_inv,mul_right_comm _ ((z j)⁻¹),← Finset.sum_mul,sub_mul,Finset.sum_sub_distrib]
    have hProd (r : Fin D) : c r*h^(D-r.val)*a j^D*w r=a j^D*(c r*h^(D-r.val)*w r) := by ring
    simp only [hProd,← Finset.mul_sum]
    rw [← sub_mul]
    change (((Matrix.vandermonde a).mulVec w) j-a j^D*L w)*(z j)⁻¹=0
    rw [hV,hL,mul_one,sub_self,zero_mul]
  have hw : w=0 := hInject (hW.trans (Matrix.mulVec_zero _).symm)
  simp [hw,L] at hL

noncomputable section

theorem rationalCentralReadout_solves_of_bounded {D : ℕ} (hD : 0<D) (f : ℕ → ℂ)
    (a c z g : Fin D → ℚ) (h : ℚ) {T : ℝ} (hT : 0≤T)
    (ha : Function.Injective a) (haBound : ∀ j, 0≤(a j : ℝ) ∧ (a j : ℝ)≤T)
    (hz : ∀ j, (z j : ℝ)=centralPartition D f ((h : ℝ)*(a j : ℝ)))
    (hh : 0≤h) (hSmall : (h : ℝ)≤centralReadoutRadius (fun i => (a i : ℝ)) (fun i => (c i : ℝ)) T) :
    (rationalCentralReadout a c z h).mulVec (rationalReadoutCorrection a c z g h)=g := by
  let A := rationalCentralReadout a c z h
  let a' (j : Fin D) : ℝ := a j
  let c' (j : Fin D) : ℝ := c j
  let C := centralReadout f a' c' h
  have hhR : 0≤(h : ℝ) := by exact_mod_cast hh
  have hAz : ∀ j, z j≠0 := by
    intro j he
    have hh := centralPartition_ge_one D f (x := (h : ℝ)*(a j : ℝ))
      (mul_nonneg hhR (haBound j).1)
    rw [← hz j,he,Rat.cast_zero] at hh
    norm_num at hh
  have hInj : Function.Injective a' := fun i j he => ha (Rat.cast_injective he)
  have hc : A.map (fun q : ℚ => (q : ℝ))=C := by
    ext j r : 1
    simp [A,C,a',c',rationalCentralReadout,centralReadout,hz]
  have hSurj : Function.Surjective C.mulVecLin := by
    intro b
    obtain ⟨u,hu,_⟩ := centralReadout_bounded_synthesis hD f a' c' hInj hT haBound hhR hSmall b
    exact ⟨u,hu.1⟩
  have hOp : Function.Injective C.mulVecLin := LinearMap.injective_iff_surjective.mpr hSurj
  have hInject : Function.Injective A.mulVec := by
    intro u v he
    have hCast (w : Fin D → ℚ) : C.mulVec (fun i => (w i : ℝ))=fun i => (A.mulVec w i : ℝ) := by
      rw [← hc]
      ext i
      simp [Matrix.mulVec,dotProduct]
    have hh := hOp (show C.mulVec (fun i => (u i : ℝ))=C.mulVec (fun i => (v i : ℝ)) by rw [hCast,hCast,he])
    exact funext fun i => Rat.cast_injective (congrFun hh i)
  exact rationalReadoutCorrection_solves a c z g h ha hAz (rationalReadoutCorrection_den_ne_zero a c z h ha hInject)

end
end QMA1D
