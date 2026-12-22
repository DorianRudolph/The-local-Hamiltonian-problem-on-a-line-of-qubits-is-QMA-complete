import QMA1D.HNNProjectedCompleteness

/-! Spectral promises for the explicit eight-state nearest-neighbor compiler. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

def hnnVerifierPathStart {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds) :
    (hnnClockGraph width rounds hw).PathStart :=
  ⟨(hnnClockGraph_legalPath hw hr).choose, (hnnClockGraph_legalPath hw hr).choose_spec.2.1⟩

theorem hnnVerifierPathStart_initial {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds) :
    (hnnVerifierPathStart hw hr).val.val=hnnInitialConfiguration width :=
  (hnnClockGraph_legalPath hw hr).choose_spec.1

theorem hnnVerifierPathStart_final {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds) :
    let g := hnnClockGraph width rounds hw
    let s := hnnVerifierPathStart hw hr
    hnnFinalFree (g.pathVertex s.val (g.pathEndIndex s.val)) :=
  (hnnClockGraph_legalPath hw hr).choose_spec.2.2

private theorem compilerThresholds_order {N : ℝ} (hN : 0<N) : 1/(3*N)<5/(12*N) := by
  calc
    _ = (1/3)/N := by field_simp
    _ < (5/12)/N := div_lt_div_of_pos_right (by norm_num) hN
    _ = _ := by field_simp

def hnnCompiledVerifier {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds) (ancillas : ℕ)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ) : RawHNNBondInput :=
  let L := 2*width*rounds
  have hL : 2≤L := (by omega : 2≤2*width).trans (Nat.le_mul_of_pos_right _ hr)
  let g := hnnClockGraph width rounds hw
  let N := (g.pathEndIndex (hnnVerifierPathStart hw hr).val : ℝ)+1
  let J := 10000*((g.rankLimit : ℝ)+1)^2
  let D := parentPenaltyScale 1 (114691*J*L+1) (1/(24*N))
  hnnRawHamiltonianAt width ancillas L hL D J (1/(3*N)) (5/(12*N))
    (compilerThresholds_order (by positivity)) gate

attribute [local irreducible] hnnClockGraph hnnRawHamiltonianAt hnnVerifierPerturbationAt

theorem hnnCompiledVerifier_promises {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds) (ancillas : ℕ)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hGate : ∀ i, (gate i)ᴴ*gate i=1) :
    let s := hnnVerifierPathStart hw hr
    let H := hnnCompiledVerifier hw hr ancillas gate
    (hnnVerifierPathAccepted hw ancillas gate hGate s → Emin H.toMatrix≤H.a) ∧
    (hnnVerifierPathRejected hw ancillas gate hGate s → H.b≤Emin H.toMatrix) := by
  let L := 2*width*rounds
  have hL : 2≤L := (by omega : 2≤2*width).trans (Nat.le_mul_of_pos_right _ hr)
  let g := hnnClockGraph width rounds hw
  let s := hnnVerifierPathStart hw hr
  let N := (g.pathEndIndex s.val : ℝ)+1
  let J := 10000*((g.rankLimit : ℝ)+1)^2
  let V := hnnVerifierPerturbationAt width ancillas L hL J gate
  let W := hnnAllowedBasisColumns width L
  let H := hnnCompiledVerifier hw hr ancillas gate
  have hN : 0<N := by dsimp only [N]; positivity
  have hJ : 0≤J := by dsimp only [J]; positivity
  have hS := hnnVerifierPathStart_initial hw hr
  have hFree : hnnInitialFree s.val := by simp [hnnInitialFree,s,hS,hnnInitialConfiguration]
  have hEnd := hnnVerifierPathStart_final hw hr
  let x : HNNDataFiber width rounds s.val :=
    ⟨fun i => hnnBasisWithBit (s.val.val i.val) false,fun i => hnnBasisWithBit_label _ _⟩
  letI : Nonempty (HNNPhysicalBasis L) := ⟨x.val⟩
  letI : Nonempty (HNNAllowedPhysicalBasis width L) :=
    ⟨(hnnAllowedPhysicalFiberEquiv width rounds).symm ⟨s.val,x⟩⟩
  have hCompression : Emin (matrixPullback W V)=Emin (hnnAllowedVerifierMatrix ancillas J gate) := by
    rw [← emin_reindex (hnnAllowedPhysicalFiberEquiv width rounds), hnnAllowedVerifier_compression hw hr]
  have hProjection : Emin (matrixPullback W V)-1/(24*N)≤Emin H.toMatrix ∧
      Emin H.toMatrix≤Emin (matrixPullback W V) :=
    hnnVerifier_parentProjectionAt width ancillas L hL (1/(3*N)) (5/(12*N))
      (compilerThresholds_order hN) J hJ gate hGate (1/(24*N)) (by positivity)
  have hThresholds : H.a=1/(3*N) ∧ H.b=5/(12*N) := by
    unfold H hnnCompiledVerifier hnnRawHamiltonianAt
    exact ⟨rfl,rfl⟩
  change (_ → Emin H.toMatrix≤H.a) ∧ (_ → H.b≤Emin H.toMatrix)
  rw [hCompression] at hProjection
  rw [hThresholds.1,hThresholds.2]
  constructor
  · intro h
    exact hProjection.2.trans (hnnAllowedVerifier_emin_upper hw hr ancillas gate hGate s hFree hEnd h J)
  · intro h
    have hLower : 1/(2*N)≤Emin (hnnAllowedVerifierMatrix ancillas J gate) :=
      hnnAllowedVerifier_emin_lower hw hr ancillas gate hGate s hS h (by rfl)
    calc
      _ ≤ 1/(2*N)-1/(24*N) := by
        have h : 0≤1/N := one_div_nonneg.mpr hN.le
        have hRearrange : 1/(2*N)-1/(24*N)-5/(12*N)=(1/24)*(1/N) := by
          field_simp
          <;> ring
        linarith only [mul_nonneg (by norm_num : (0 : ℝ)≤1/24) h,hRearrange]
      _ ≤ _ := (sub_le_sub_right hLower _).trans hProjection.1

end
end QMA1D
