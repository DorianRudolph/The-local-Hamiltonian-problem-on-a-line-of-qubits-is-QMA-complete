import QMA1D.HNNProjectedSoundness
import QMA1D.HNNDataCircuitCoordinates

/-! Connect the clock-subspace bounds to the unprojected nearest-neighbor Hamiltonian. -/

namespace QMA1D

open Matrix
open scoped Classical

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

def hnnReadoutMatrixAt (length : ℕ) (hl : 2≤length) :
    Matrix (HNNPhysicalBasis length) (HNNPhysicalBasis length) ℂ :=
  liftSite (ι := fun _ => HNNBasis) ⟨length-1,by omega⟩ hnnRejectProjector

theorem hnnReadoutMatrixAt_diagonal (length : ℕ) (hl : 2≤length) :
    hnnReadoutMatrixAt length hl=Matrix.diagonal (fun x => ((hnnLateReject x).toNat : ℂ)) := by
  obtain ⟨n,rfl⟩ : ∃ n, length=n+2 := ⟨length-2,by omega⟩
  change hnnReadoutMatrix n=_
  rw [hnnReadoutMatrix_diagonal]
  exact congrArg Matrix.diagonal (funext fun x => congrArg (fun b : Bool => (b.toNat:ℂ)) (hnnLateReject_at_last x).symm)

def hnnVerifierPerturbationAt (width ancillas length : ℕ) (hl : 2≤length) (J : ℝ)
    (gate : Fin (length-1) → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (HNNPhysicalBasis length) (HNNPhysicalBasis length) ℂ :=
  (J : ℂ) • hnnPhysicalPropagationMatrix width length gate +
    (J : ℂ) • hnnInitializationMatrix length ancillas + hnnReadoutMatrixAt length hl

def hnnRawHamiltonianAt (width ancillas length : ℕ) (hl : 2≤length) (Jpen J a b : ℝ) (hab : a<b)
    (gate : Fin (length-1) → Matrix (Fin 4) (Fin 4) ℂ) : RawHNNBondInput :=
  let n := length-2
  have hh : n+2-1=length-1 := by dsimp only [n]; omega
  hnnRawHamiltonian width ancillas n Jpen J J a b hab (fun i => gate (Fin.cast hh i))

theorem hnnRawHamiltonianAt_succSucc (width ancillas n : ℕ) (hl : 2≤n+2) (Jpen J a b : ℝ)
    (hab : a<b) (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) ℂ) :
    hnnRawHamiltonianAt width ancillas (n+2) hl Jpen J a b hab gate =
      hnnRawHamiltonian width ancillas n Jpen J J a b hab gate := rfl

theorem hnnVerifierPerturbationAt_succSucc (width ancillas n : ℕ) (hl : 2≤n+2) (J : ℝ)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) ℂ) :
    hnnVerifierPerturbationAt width ancillas (n+2) hl J gate=hnnVerifierPerturbation width ancillas n J gate := rfl

attribute [local irreducible] hnnRawHamiltonianAt hnnVerifierPerturbationAt parentPenaltyScale

theorem hnnVerifier_parentProjectionAt (width ancillas length : ℕ) (hl : 2≤length) (a b : ℝ) (hab : a<b)
    [Nonempty (HNNPhysicalBasis length)] [Nonempty (HNNAllowedPhysicalBasis width length)]
    (J : ℝ) (hJ : 0≤J) (gate : Fin (length-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hGate : ∀ i, (gate i)ᴴ*gate i=1) (η : ℝ) (hη : 0<η) :
    let V := hnnVerifierPerturbationAt width ancillas length hl J gate
    let W := hnnAllowedBasisColumns width length
    let Δ := parentPenaltyScale 1 (114691*J*length+1) η
    let H := hnnRawHamiltonianAt width ancillas length hl Δ J a b hab gate
    Emin (matrixPullback W V)-η≤Emin H.toMatrix ∧
      Emin H.toMatrix≤Emin (matrixPullback W V) := by
  obtain ⟨n,rfl⟩ : ∃ n, length=n+2 := ⟨length-2,by omega⟩
  dsimp only
  have hB : 114691*J*((n+2 : ℕ) : ℝ)+1=hnnVerifierPerturbationBudget n J := by
    simp only [hnnVerifierPerturbationBudget,Nat.cast_add,Nat.cast_ofNat]
  rw [hB,hnnRawHamiltonianAt_succSucc,hnnVerifierPerturbationAt_succSucc]
  exact hnnVerifier_parentProjection width ancillas n a b hab hJ hη gate hGate

theorem hnnAllowedVerifier_compression {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (ancillas : ℕ) (J : ℝ) (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ) :
    let length := 2*width*rounds
    let hl : 2≤length := (by omega : 2≤2*width).trans (Nat.le_mul_of_pos_right _ hr)
    Matrix.reindex (hnnAllowedPhysicalFiberEquiv width rounds) (hnnAllowedPhysicalFiberEquiv width rounds)
      (matrixPullback (hnnAllowedBasisColumns width length) (hnnVerifierPerturbationAt width ancillas length hl J gate)) =
      hnnAllowedVerifierMatrix ancillas J gate := by
  dsimp only
  rw [hnnAllowedBasisColumns_pullback,Matrix.reindex_apply,Matrix.submatrix_submatrix]
  change (hnnVerifierPerturbationAt width ancillas (2*width*rounds) _ J gate).submatrix
    (hnnAllowedFiberInclusion width rounds) (hnnAllowedFiberInclusion width rounds)=_
  rw [hnnVerifierPerturbationAt,hnnReadoutMatrixAt_diagonal,hnnInitializationMatrix_diagonal]
  let f := hnnAllowedFiberInclusion width rounds
  have h (d : HNNPhysicalBasis (2*width*rounds) → ℂ) :
      (Matrix.diagonal d).submatrix f f=Matrix.diagonal (d ∘ f) :=
    Matrix.submatrix_diagonal _ _ (hnnAllowedFiberInclusion_injective width rounds)
  calc
    _ = (J : ℂ) • (hnnPhysicalPropagationMatrix width (2*width*rounds) gate).submatrix f f +
        (J : ℂ) • ((Matrix.diagonal fun x => (hnnInvalidAncillaCount ancillas x : ℂ)).submatrix f f) +
        ((Matrix.diagonal fun x => ((hnnLateReject x).toNat : ℂ)).submatrix f f) := rfl
    _ = _ := by
      rw [h,h,← Matrix.diagonal_smul]
      unfold hnnAllowedVerifierMatrix
      congr 2

theorem hnnAllowedVerifier_emin_lower {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds) (ancillas : ℕ)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hGate : ∀ i, (gate i)ᴴ*gate i=1) (s : (hnnClockGraph width rounds hw).PathStart)
    (hS : s.val.val=hnnInitialConfiguration width) (hReject : hnnVerifierPathRejected hw ancillas gate hGate s)
    {J : ℝ} (hJ : 10000*((hnnClockGraph width rounds hw).rankLimit+1 : ℝ)^2≤J) :
    1/(2*((hnnClockGraph width rounds hw).pathEndIndex s.val+1 : ℝ)) ≤ Emin (hnnAllowedVerifierMatrix ancillas J gate) := by
  let d : HNNDataFiber width rounds s.val :=
    ⟨fun i => hnnBasisWithBit (s.val.val i.val) false,fun i => hnnBasisWithBit_label _ _⟩
  let e : HNNAllowedState width rounds := ⟨s.val,d⟩
  let v : HNNAllowedState width rounds → ℂ := Pi.single e 1
  unfold Emin
  apply le_csInf
  · refine ⟨_,v,?_,rfl⟩
    unfold vecNormSq innerVec
    rw [Finset.sum_eq_single e]
    · simp [v]
    · intro i _ hi
      simp [v,hi]
    · simp
  · rintro r ⟨x,hx,rfl⟩
    simpa only [hx] using hnnAllowedVerifier_rayleigh_lower hw hr ancillas gate hGate s hS hReject x hJ

end
end QMA1D
