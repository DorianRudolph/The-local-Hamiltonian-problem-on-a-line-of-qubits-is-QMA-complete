import QMA1D.HNNVerifierEnergy
import QMA1D.ClockPathHistoryState

/-! A clean accepting witness produces a history vector with a small readout energy. -/

namespace QMA1D

open Matrix
open scoped Classical

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

attribute [local irreducible] hnnClockGraph

def hnnVerifierPathAccepted {width rounds : ℕ} (hw : 2≤width) (ancillas : ℕ)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hGate : ∀ i, (gate i)ᴴ*gate i=1) (s : (hnnClockGraph width rounds hw).PathStart) : Prop :=
  let g := hnnClockGraph width rounds hw
  let n := g.pathEndIndex s.val
  let c := g.pathVertex s.val n
  let U := hnnClockEdgeMatrix hw gate
  let hU := hnnClockEdgeMatrix_isometries hw gate hGate
  ∃ w : EuclideanSpace ℂ (HNNDataFiber width rounds s.val), ‖w‖=1 ∧
    (∀ t (ht : t≤n) (x : HNNDataFiber width rounds (g.pathVertex s.val t)),
      hnnInvalidAncillaCount ancillas x.val≠0 → (g.pathPrefixUnitary s U hU t ht w) x=0) ∧
    ‖hnnAllowedOutputMask c (g.pathPrefixUnitary s U hU n le_rfl w)‖^2≤1/3

private theorem hnnLateReject_label_active {length : ℕ} (x : HNNPhysicalBasis length)
    (h : hnnLateReject x) : hnnPhysicalLabel x (length-1)=.active := by
  have hh : hnnPhysicalWord x (length-1)=.active false := of_decide_eq_true h
  rw [← hnnPhysicalWord_label,hh]
  rfl

theorem hnnAllowedVerifier_emin_upper {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds) (ancillas : ℕ)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hGate : ∀ i, (gate i)ᴴ*gate i=1) (s : (hnnClockGraph width rounds hw).PathStart)
    (hS : hnnInitialFree s.val)
    (hE : hnnFinalFree ((hnnClockGraph width rounds hw).pathVertex s.val
      ((hnnClockGraph width rounds hw).pathEndIndex s.val)))
    (hAccept : hnnVerifierPathAccepted hw ancillas gate hGate s) (J : ℝ) :
    Emin (hnnAllowedVerifierMatrix ancillas J gate) ≤ 1/(3*((hnnClockGraph width rounds hw).pathEndIndex s.val+1 : ℝ)) := by
  let g := hnnClockGraph width rounds hw
  let n := g.pathEndIndex s.val
  let c := g.pathVertex s.val n
  let U := hnnClockEdgeMatrix hw gate
  let hU := hnnClockEdgeMatrix_isometries hw gate hGate
  obtain ⟨w,hwN,hClean,hOut⟩ := hAccept
  let N := (n+1 : ℝ)
  let r := (Real.sqrt N)⁻¹
  let z : EuclideanSpace ℂ (HNNDataFiber width rounds s.val) := (r : ℂ) • w
  let v := g.pathHistoryState s U hU z
  have hN : 0<N := by unfold N; positivity
  have hr' : 0≤r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hrSquare : r^2=N⁻¹ := by unfold r; rw [inv_pow,Real.sq_sqrt hN.le]
  have hNorm : vecNormSq v=1 := by
    rw [g.pathHistoryState_mass]
    change N*‖(r : ℂ) • w‖^2=1
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr',hwN,mul_one,hrSquare,mul_inv_cancel₀ hN.ne']
  have hP : rayleigh (g.pathPropagation U hnnInitialFree hnnFinalFree) v=0 :=
    g.pathHistoryState_propagation s U hU hnnInitialFree hnnFinalFree
      (hnnClockGraph_prev_none_at_initial hw hr) (hnnClockGraph_next_none_at_final hw) hS hE z
  have hI : (∑ x : HNNAllowedState width rounds,
      (hnnInvalidAncillaCount ancillas x.2.val : ℝ)*Complex.normSq (v x))=0 := by
    rw [g.pathHistoryState_weighted s U hU z]
    apply Finset.sum_eq_zero
    intro t _
    apply Finset.sum_eq_zero
    intro x _
    by_cases h : hnnInvalidAncillaCount ancillas x.val=0
    · simp [h]
    · have hClean' := hClean t.val (Nat.le_of_lt_succ t.isLt) x h
      dsimp only [z]
      rw [map_smul,PiLp.smul_apply,hClean',smul_zero]
      simp
  have hO : (∑ x : HNNAllowedState width rounds, ((hnnLateReject x.2.val).toNat : ℝ)*Complex.normSq (v x)) =
      ‖hnnAllowedOutputMask c (g.pathPrefixUnitary s U hU n le_rfl z)‖^2 := by
    rw [g.pathHistoryState_weighted s U hU z,Finset.sum_eq_single (Fin.last n)]
    · change _=‖clockDataMask _ _‖^2
      rw [clockDataMask_norm_sq]
      apply Finset.sum_congr rfl
      intro x _
      have hB (b : Bool) (a : ℂ) : (b.toNat : ℝ)*Complex.normSq a =
          if b then Complex.normSq a else 0 := by cases b <;> simp
      exact hB _ _
    · intro t _ ht
      apply Finset.sum_eq_zero
      intro x _
      have hN' : t.val<n := by
        exact lt_of_le_of_ne (Nat.le_of_lt_succ t.isLt)
          (fun h => ht (Fin.ext (show t.val=(Fin.last n).val from h)))
      have hNo : hnnLateReject x.val=false := Bool.eq_false_iff.mpr (fun hh => by
        have hLabel := hnnLateReject_label_active x.val hh
        rw [hnnPhysicalLabel_fiber (g.pathVertex s.val t.val) x] at hLabel
        have hNext := g.pathVertex_next s.val t.val hN'
        rw [hnnClockGraph_next_none_at_final hw _ hLabel] at hNext
        cases hNext)
      simp [hNo]
    · simp
  have hSmall : ‖hnnAllowedOutputMask c (g.pathPrefixUnitary s U hU n le_rfl z)‖^2≤1/(3*N) := by
    have h' : ‖hnnAllowedOutputMask c (g.pathPrefixUnitary s U hU n le_rfl w)‖^2≤(1/3 : ℝ) := hOut
    dsimp only [z]
    rw [map_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg hr',mul_pow,hrSquare]
    exact (mul_le_mul_of_nonneg_left h' (inv_nonneg.mpr hN.le)).trans_eq (by field_simp)
  have hVal : rayleigh (hnnAllowedVerifierMatrix ancillas J gate) v≤1/(3*N) := by
    rw [hnnAllowedVerifier_rayleigh_formula hw hr ancillas gate J v, hP,hI,hO]
    simpa only [mul_zero,add_zero,zero_add] using hSmall
  exact (csInf_le (rayleigh_bddBelow _) ⟨v,hNorm,rfl⟩).trans hVal

end
end QMA1D
