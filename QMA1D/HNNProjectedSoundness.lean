import QMA1D.ClockGlobalSoundness
import QMA1D.HNNFinitePenalty
import QMA1D.HNNOrderedData

/-! The projected eight-state verifier energy is bounded below by the circuit's rejection promise. -/

namespace QMA1D

open Matrix
open scoped Classical

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

attribute [local irreducible] hnnClockGraph

def hnnLateReject {length : ℕ} (x : HNNPhysicalBasis length) : Bool :=
  hnnPhysicalWord x (length-1) == HNNBasis.active false

theorem hnnLateReject_at_last {n : ℕ} (x : HNNPhysicalBasis (n+2)) :
    hnnLateReject x=hnnReadoutRejects x := by
  change (hnnPhysicalWord x (Fin.last (n+1)).val == _) = _
  rw [hnnPhysicalWord_in_range]
  rfl

def hnnAllowedInputMask {width rounds : ℕ} (ancillas : ℕ) (c : HNNAllowedClock width rounds) :
    EuclideanSpace ℂ (HNNDataFiber width rounds c) →L[ℂ] EuclideanSpace ℂ (HNNDataFiber width rounds c) :=
  clockDataMask (fun x => hnnInvalidAncillaCount ancillas x.val==0)

def hnnAllowedOutputMask {width rounds : ℕ} (c : HNNAllowedClock width rounds) :
    EuclideanSpace ℂ (HNNDataFiber width rounds c) →L[ℂ] EuclideanSpace ℂ (HNNDataFiber width rounds c) :=
  clockDataMask (fun x => hnnLateReject x.val)

abbrev HNNAllowedState (width rounds : ℕ) :=
  Σ c : HNNAllowedClock width rounds, HNNDataFiber width rounds c

def hnnAllowedVerifierMatrix {width rounds : ℕ} (ancillas : ℕ) (J : ℝ)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (HNNAllowedState width rounds) (HNNAllowedState width rounds) ℂ :=
  (J : ℂ) • (hnnPhysicalPropagationMatrix width (2*width*rounds) gate).submatrix
    (hnnAllowedFiberInclusion width rounds) (hnnAllowedFiberInclusion width rounds) +
  Matrix.diagonal (fun x => ((J*(hnnInvalidAncillaCount ancillas x.2.val : ℝ)) : ℂ)) +
  Matrix.diagonal (fun x => ((hnnLateReject x.2.val).toNat : ℂ))

def hnnVerifierPathRejected {width rounds : ℕ} (hw : 2≤width) (ancillas : ℕ)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hGate : ∀ i, (gate i)ᴴ*gate i=1) (s : (hnnClockGraph width rounds hw).PathStart) : Prop :=
  let g := hnnClockGraph width rounds hw
  let T := g.pathEndIndex s.val
  let c := g.pathVertex s.val T
  let U := g.pathPrefixUnitary s (hnnClockEdgeMatrix hw gate) (hnnClockEdgeMatrix_isometries hw gate hGate) T le_rfl
  ∀ v, hnnAllowedInputMask ancillas s.val v=v → (4/5 : ℝ)*‖v‖ ≤ ‖hnnAllowedOutputMask c (U v)‖

private theorem hnn_rayleigh_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    rayleigh (A+B) v=rayleigh A v+rayleigh B v := by
  simp [rayleigh,Matrix.add_mulVec,innerVec,Pi.add_apply,mul_add,Finset.sum_add_distrib,Complex.add_re]

theorem hnnAllowedVerifier_rayleigh_formula {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds) (ancillas : ℕ)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ) (J : ℝ) (v : HNNAllowedState width rounds → ℂ) :
    rayleigh (hnnAllowedVerifierMatrix ancillas J gate) v =
    J*rayleigh ((hnnClockGraph width rounds hw).pathPropagation (hnnClockEdgeMatrix hw gate) hnnInitialFree hnnFinalFree) v+
    J*(∑ x, (hnnInvalidAncillaCount ancillas x.2.val : ℝ)*Complex.normSq (v x))+
    (∑ x, ((hnnLateReject x.2.val).toNat : ℝ)*Complex.normSq (v x)) := by
  rw [hnnAllowedVerifierMatrix,hnn_rayleigh_add,hnn_rayleigh_add,rayleigh_real_smul,
    hnnAllowedPropagation_eq hw hr]
  have hDiag₁ := rayleigh_diagonal_real (fun x : HNNAllowedState width rounds =>
    J*(hnnInvalidAncillaCount ancillas x.2.val : ℝ)) v
  have hDiag₂ := rayleigh_diagonal_real (fun x : HNNAllowedState width rounds =>
    ((hnnLateReject x.2.val).toNat : ℝ)) v
  simp only [← Complex.ofReal_mul]
  push_cast at hDiag₂
  rw [hDiag₁,hDiag₂]
  simp only [Finset.mul_sum,mul_assoc]

theorem hnnAllowedVerifier_rayleigh_lower {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds) (ancillas : ℕ)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (hGate : ∀ i, (gate i)ᴴ*gate i=1) (s : (hnnClockGraph width rounds hw).PathStart)
    (hS : s.val.val=hnnInitialConfiguration width) (hReject : hnnVerifierPathRejected hw ancillas gate hGate s)
    (v : HNNAllowedState width rounds → ℂ)
    {J : ℝ} (hJ : 10000*((hnnClockGraph width rounds hw).rankLimit+1 : ℝ)^2≤J) :
    vecNormSq v/(2*((hnnClockGraph width rounds hw).pathEndIndex s.val+1 : ℝ)) ≤
      rayleigh (hnnAllowedVerifierMatrix ancillas J gate) v := by
  let g := hnnClockGraph width rounds hw
  let n := g.pathEndIndex s.val
  let c := g.pathVertex s.val n
  let U := hnnClockEdgeMatrix hw gate
  let hU := hnnClockEdgeMatrix_isometries hw gate hGate
  let S := g.pathPrefixUnitary s U hU n le_rfl
  let P := hnnAllowedInputMask ancillas s.val
  let T := fun (x : HNNDataFiber width rounds c) => hnnLateReject x.val
  let Q := clockDataMaskInBasis S T
  let f := g.pathTransportedVector s U hU v
  have hP (w : EuclideanSpace ℂ (HNNDataFiber width rounds s.val)) : P (P w)=P w :=
    clockDataMask_idempotent _ _
  have hQ : ‖Q‖≤1 := clockDataMaskInBasis_norm_le S T
  have hReject' (w : EuclideanSpace ℂ (HNNDataFiber width rounds s.val)) (hwP : P w=w) :
      (4/5 : ℝ)*‖w‖≤‖Q w‖ := by
    change (4/5 : ℝ)*‖w‖≤‖clockDataMaskInBasis S T w‖
    rw [clockDataMaskInBasis_norm_map]
    exact hReject w hwP
  have hBad (t : g.PathStart) (ht : t≠s) :
      ¬hnnInitialFree t.val ∨ ¬hnnFinalFree (g.pathVertex t.val (g.pathEndIndex t.val)) := by
    by_contra! h
    exact ht (Subtype.ext (Subtype.ext ((hnnClockGraph_two_free_ends hw hr t.val h.1 h.2).trans hS.symm)))
  have hEnergy := g.globalPathEnergy_soundness U hU hnnInitialFree hnnFinalFree
    (hnnClockGraph_prev_none_at_initial hw hr) (hnnClockGraph_next_none_at_final hw) s hBad P Q hP hQ hReject' v hJ
  let I := ∑ x : HNNAllowedState width rounds, (hnnInvalidAncillaCount ancillas x.2.val : ℝ)*Complex.normSq (v x)
  let O := ∑ x : HNNAllowedState width rounds, ((hnnLateReject x.2.val).toNat : ℝ)*Complex.normSq (v x)
  have hI : ‖f 0-P (f 0)‖^2≤I := by
    have hF : f 0=WithLp.toLp 2 (fun j => v ⟨s.val,j⟩) :=
      g.pathTransportedVector_zero s U hU v
    rw [hF]
    change ‖WithLp.toLp 2 _ - clockDataMask _ (WithLp.toLp 2 _)‖^2≤_
    rw [clockDataMask_complement,clockDataMask_norm_sq,show I=∑ a, ∑ j : HNNDataFiber width rounds a,
      (hnnInvalidAncillaCount ancillas j.val : ℝ)*Complex.normSq (v ⟨a,j⟩) from Fintype.sum_sigma _]
    refine le_trans ?_ (Finset.single_le_sum (f := fun a => ∑ j : HNNDataFiber width rounds a,
      (hnnInvalidAncillaCount ancillas j.val : ℝ)*Complex.normSq (v ⟨a,j⟩)) (fun a _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))
      (Finset.mem_univ s.val))
    apply Finset.sum_le_sum
    intro j _
    have hBit (b : Bool) : (if b then Complex.normSq (v ⟨s.val,j⟩) else 0)=
        (b.toNat : ℝ)*Complex.normSq (v ⟨s.val,j⟩) := by cases b <;> simp
    rw [hBit]
    by_cases h : hnnInvalidAncillaCount ancillas j.val=0
    · simp [h,Complex.normSq_nonneg]
    · have hCount : 1≤(hnnInvalidAncillaCount ancillas j.val : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
      simp only [beq_eq_false_iff_ne.mpr h,Bool.not_false,Bool.toNat_true,Nat.cast_one,one_mul]
      exact le_mul_of_one_le_left (Complex.normSq_nonneg _) hCount
  have hO : ‖Q (f n)‖^2≤O := by
    have hF : S (f n)=WithLp.toLp 2 (fun j => v ⟨c,j⟩) := by
      change S (g.pathTransportedVector s U hU v n)=_
      rw [ClockPathGraph.pathTransportedVector,dite_eq_left le_rfl]
      exact S.apply_symm_apply _
    change ‖clockDataMaskInBasis S T (f n)‖^2≤_
    rw [clockDataMaskInBasis_norm_map,hF,clockDataMask_norm_sq]
    have hBit (b : Bool) (x : ℂ) : (if b then Complex.normSq x else 0)=(b.toNat : ℝ)*Complex.normSq x := by
      cases b <;> simp
    simp only [T,hBit]
    rw [show O=∑ a, ∑ j : HNNDataFiber width rounds a,
      ((hnnLateReject j.val).toNat : ℝ)*Complex.normSq (v ⟨a,j⟩) from Fintype.sum_sigma _]
    exact Finset.single_le_sum (f := fun a => ∑ j : HNNDataFiber width rounds a,
      ((hnnLateReject j.val).toNat : ℝ)*Complex.normSq (v ⟨a,j⟩)) (fun a _ =>
        Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _))
      (Finset.mem_univ c)
  have hJ' : (0:ℝ)≤J := (mul_nonneg (by norm_num) (sq_nonneg _)).trans hJ
  have hMat : rayleigh (hnnAllowedVerifierMatrix ancillas J gate) v =
      J*rayleigh (g.pathPropagation U hnnInitialFree hnnFinalFree) v+J*I+O :=
    hnnAllowedVerifier_rayleigh_formula hw hr ancillas gate J v
  rw [hMat]
  exact hEnergy.trans (by linarith [mul_le_mul_of_nonneg_left hI hJ',hO])

end
end QMA1D
