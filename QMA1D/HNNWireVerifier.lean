import QMA1D.HNNWireCircuit
import QMA1D.HNNWireReadout
import QMA1D.HNNIdentitySweep
import QMA1D.HNNCompiler

/-! The compiled Hamiltonian distinguishes accepting and rejecting ordered-wire circuits. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def hnnWireClean {width : ℕ} (ancillas : ℕ) (u : Fin width → Bool) : Bool :=
  (List.range ancillas).all (fun j => (List.ofFn u)[j]? != some true)

def hnnWireReadoutRejects {width : ℕ} (u : Fin width → Bool) : Bool :=
  (List.ofFn u)[width-1]? == some false

noncomputable section

attribute [local irreducible] hnnClockGraph

private theorem clockDataMask_reindex {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (f : α → Bool) (g : β → Bool) (he : ∀ a, g (e a)=f a) (v : EuclideanSpace ℂ α) :
    let T := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
    clockDataMask g (T v)=T (clockDataMask f v) := by
  let T := LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ e
  ext i
  change (clockDataMask g (T v)) i=(clockDataMask f v) (e.symm i)
  rw [clockDataMask_apply,clockDataMask_apply,← he,Equiv.apply_symm_apply]
  rfl

def hnnVerifierWireCoordinates {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (t : ℕ) (ht : t≤(hnnClockGraph width rounds hw).pathEndIndex (hnnVerifierPathStart hw hr).val) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (hnnLegalPathWireEquiv hw hr (hnnVerifierPathStart hw hr) (hnnVerifierPathStart_initial hw hr) t ht)

theorem hnnVerifierWireCoordinates_initial_mask {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (ancillas : ℕ) (ha : ancillas≤width)
    (w : EuclideanSpace ℂ (HNNDataFiber width rounds (hnnVerifierPathStart hw hr).val)) :
    let s := hnnVerifierPathStart hw hr
    let V := hnnVerifierWireCoordinates hw hr 0 (Nat.zero_le _)
    clockDataMask (hnnWireClean ancillas) (V w)=V (hnnAllowedInputMask ancillas s.val w) := by
  let s := hnnVerifierPathStart hw hr
  have hs := hnnVerifierPathStart_initial hw hr
  let e := hnnLegalPathWireEquiv hw hr s hs 0 (Nat.zero_le _)
  have he (x : HNNDataFiber width rounds s.val) :
      hnnWireClean ancillas (e x)=(hnnInvalidAncillaCount ancillas x.val==0) := by
    have hX : ∀ i, (x.val i).label=hnnInitialConfiguration width i.val := by
      intro i
      exact (x.property i).trans (congrFun hs i.val)
    have hTest := hnnInitialAncillaTest_exact (by omega : 0<width) (Nat.le_mul_of_pos_right (2*width) hr)
      ha ⟨x.val,hX⟩
    rw [hnnWireClean]
    change ((List.range ancillas).all (fun j => (List.ofFn (e x))[j]? != some true))=_
    have hWord : List.ofFn (e x)=hnnConfigurationData x.val :=
      hnnWireBasisEquiv_word _ _ x
    rw [hWord]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.mem_range,bne_iff_ne,beq_iff_eq]
    exact ⟨fun h => by
      by_contra hb
      obtain ⟨j,hj,hJ⟩ := hTest.mp hb
      exact h j hj hJ,fun h j hj hJ => hTest.mpr ⟨j,hj,hJ⟩ h⟩
  exact clockDataMask_reindex e _ _ he w

theorem hnnVerifierWireCoordinates_final_mask {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (v : let g := hnnClockGraph width rounds hw
      let s := hnnVerifierPathStart hw hr
      EuclideanSpace ℂ (HNNDataFiber width rounds (g.pathVertex s.val (g.pathEndIndex s.val)))) :
    let g := hnnClockGraph width rounds hw
    let s := hnnVerifierPathStart hw hr
    let n := g.pathEndIndex s.val
    let V := hnnVerifierWireCoordinates hw hr n le_rfl
    clockDataMask hnnWireReadoutRejects (V v)=V (hnnAllowedOutputMask (g.pathVertex s.val n) v) := by
  let g := hnnClockGraph width rounds hw
  let s := hnnVerifierPathStart hw hr
  let n := g.pathEndIndex s.val
  let c := g.pathVertex s.val n
  have hs := hnnVerifierPathStart_initial hw hr
  let e := hnnLegalPathWireEquiv hw hr s hs n le_rfl
  have he (x : HNNDataFiber width rounds c) :
      hnnWireReadoutRejects (e x)=hnnLateReject x.val := by
    have hLast : c.val (2*width*rounds-1)=.active := hnnVerifierPathStart_final hw hr
    have hCount : hnnDataCount c.val 0 (2*width*rounds)=width :=
      hnnLegalPath_data_count hw hr s hs n le_rfl
    have hL : 0<2*width*rounds := Nat.mul_pos (by omega) hr
    have hTest := hnnTerminalReadout_exact hL hLast hCount x
    have hWord : List.ofFn (e x)=hnnConfigurationData x.val :=
      hnnWireBasisEquiv_word _ _ x
    rw [hnnWireReadoutRejects,hWord]
    apply Bool.eq_iff_iff.mpr
    simpa only [beq_iff_eq] using hTest.symm
  exact clockDataMask_reindex e _ _ he v

def hnnRunVerifierWires {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (w : EuclideanSpace ℂ (Fin width → Bool)) : EuclideanSpace ℂ (Fin width → Bool) :=
  let s := hnnVerifierPathStart hw hr
  hnnLegalPathWireEvaluation hw hr gate s (hnnVerifierPathStart_initial hw hr) w
    ((hnnClockGraph width rounds hw).pathEndIndex s.val) le_rfl

theorem hnnCompiledVerifier_wire_promises {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (ancillas : ℕ) (ha : ancillas≤width)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hGate : ∀ i, (gate i)ᴴ*gate i=1) (hFirst : ∀ i, i.val<2*width → gate i=1) :
    let H := hnnCompiledVerifier hw hr ancillas gate
    let Input := clockDataMask (hnnWireClean (width := width) ancillas)
    let Reject := clockDataMask (hnnWireReadoutRejects (width := width))
    let Run := hnnRunVerifierWires hw hr gate
    ((∃ w, ‖w‖=1 ∧ Input w=w ∧ ‖Reject (Run w)‖^2≤1/3) → Emin H.toMatrix≤H.a) ∧
    ((∀ w, Input w=w → (2/3 : ℝ)*‖w‖^2≤‖Reject (Run w)‖^2) → H.b≤Emin H.toMatrix) := by
  let g := hnnClockGraph width rounds hw
  let s := hnnVerifierPathStart hw hr
  have hs := hnnVerifierPathStart_initial hw hr
  let n := g.pathEndIndex s.val
  let c := g.pathVertex s.val n
  let U := g.pathPrefixUnitary s (hnnClockEdgeMatrix hw gate) (hnnClockEdgeMatrix_isometries hw gate hGate) n le_rfl
  let V₀ : EuclideanSpace ℂ (HNNDataFiber width rounds s.val) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin width → Bool) := hnnVerifierWireCoordinates hw hr 0 (Nat.zero_le _)
  let V₁ : EuclideanSpace ℂ (HNNDataFiber width rounds c) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin width → Bool) := hnnVerifierWireCoordinates hw hr n le_rfl
  let Run := hnnRunVerifierWires hw hr gate
  let Input := clockDataMask (hnnWireClean (width := width) ancillas)
  let Reject := clockDataMask (hnnWireReadoutRejects (width := width))
  have hRun (w : EuclideanSpace ℂ (HNNDataFiber width rounds s.val)) : Run (V₀ w)=V₁ (U w) :=
    hnnLegalPathWireEvaluation_exact hw hr gate hGate s hs w n le_rfl
  have hInput (w : EuclideanSpace ℂ (HNNDataFiber width rounds s.val)) : Input (V₀ w)=V₀ (hnnAllowedInputMask ancillas s.val w) :=
    hnnVerifierWireCoordinates_initial_mask hw hr ancillas ha w
  have hReject (w : EuclideanSpace ℂ (HNNDataFiber width rounds s.val)) : ‖Reject (Run (V₀ w))‖=‖hnnAllowedOutputMask c (U w)‖ := by
    have hMask : Reject (V₁ (U w))=V₁ (hnnAllowedOutputMask c (U w)) :=
      hnnVerifierWireCoordinates_final_mask hw hr (U w)
    rw [hRun w,hMask]
    exact V₁.norm_map _
  have hPromise := hnnCompiledVerifier_promises hw hr ancillas gate hGate
  constructor
  · intro h
    obtain ⟨u,hu,hInputU,hAccept⟩ := h
    let w := V₀.symm u
    have hV : V₀ w=u := V₀.apply_symm_apply u
    have hwNorm : ‖w‖=1 := (V₀.symm.norm_map u).trans hu
    have hwClean : hnnAllowedInputMask ancillas s.val w=w :=
      V₀.injective (by rw [← hInput,hV,hInputU])
    apply hPromise.1
    refine ⟨w,hwNorm,?_ ,?_⟩
    · apply hnnFirstIdentitySweep_clean_history hw hr ancillas ha gate hFirst hGate s hs w
      intro x hx
      have hBad := (hnnInitialAncillaTest_exact (by omega : 0<width) (Nat.le_mul_of_pos_right (2*width) hr)
        ha ⟨x.val,fun i => (x.property i).trans (congrFun hs i.val)⟩).mpr hx
      have hW := congrArg (fun v : EuclideanSpace ℂ (HNNDataFiber width rounds s.val) => v x) hwClean
      change (clockDataMask (fun y : HNNDataFiber width rounds s.val =>
        hnnInvalidAncillaCount ancillas y.val==0) w) x=w x at hW
      rw [clockDataMask_apply,ite_eq_right (fun he => hBad (beq_iff_eq.mp he))] at hW
      exact hW.symm
    · change ‖hnnAllowedOutputMask c (U w)‖^2≤_
      rwa [← hReject,hV]
  · intro h
    apply hPromise.2
    intro w hwClean
    change (4/5 : ℝ)*‖w‖≤‖hnnAllowedOutputMask c (U w)‖
    have hh := h (V₀ w) (by change Input (V₀ w)=V₀ w; rw [hInput w,hwClean])
    change (2/3 : ℝ)*‖V₀ w‖^2≤‖Reject (Run (V₀ w))‖^2 at hh
    rw [V₀.norm_map w,hReject w] at hh
    apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (by norm_num : (4/5 : ℝ)^2≤2/3) (sq_nonneg _)).trans hh

end
end QMA1D
