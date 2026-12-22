import QMA1D.HNNScheduledTrace
import QMA1D.HNNIdentityTransport
import Mathlib.Data.List.OfFn

/-! Legal clock transport is an ordinary circuit on a fixed-width data register. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

noncomputable section

def hnnWireBasisEquiv {length width : ℕ} (c : ℕ → HNNLabel) (h : hnnDataCount c 0 length=width) :
    HNNConfigurationFiber length c ≃ (Fin width → Bool) :=
  (hnnConfigurationDataListEquiv c).trans (Equiv.ofBijective
    (fun u i => u.val[i.val]'(u.property.trans h ▸ i.isLt))
    (by
      constructor
      · intro u v he
        apply Subtype.ext
        apply List.ext_get
        · exact u.property.trans v.property.symm
        · intro j hu hv
          exact congrFun he ⟨j,by omega⟩
      · intro f
        refine ⟨⟨List.ofFn f,List.length_ofFn.trans h.symm⟩,?_⟩
        funext i
        change (List.ofFn f)[i.val]'(by simp) = f i
        rw [List.getElem_ofFn]))

@[simp] theorem hnnWireBasisEquiv_word {length width : ℕ} (c : ℕ → HNNLabel)
    (h : hnnDataCount c 0 length=width) (x : HNNConfigurationFiber length c) :
    List.ofFn (hnnWireBasisEquiv c h x)=hnnConfigurationData x.val := by
  apply List.ext_get
  · rw [List.length_ofFn,hnnConfigurationData_length,h]
  · intro j hJ hX
    change (List.ofFn (hnnWireBasisEquiv c h x))[j]'hJ=(hnnConfigurationData x.val)[j]'hX
    rw [List.getElem_ofFn]
    rfl

def hnnWireAdjacentMatrix {width : ℕ} (G : Matrix (Fin 4) (Fin 4) ℂ) (k : ℕ) :
    Matrix (Fin width → Bool) (Fin width → Bool) ℂ :=
  Matrix.of (fun y x => hnnAdjacentWireGate G k (List.ofFn y) (List.ofFn x))

theorem hnnClockEdge_wire_matrix {width rounds : ℕ} (hw : 2≤width)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (e : (hnnClockGraph width rounds hw).Edge)
    (hSource : hnnDataCount e.source.val 0 (2*width*rounds)=width)
    (hTarget : hnnDataCount e.target.val 0 (2*width*rounds)=width)
    (h : hnnScheduledClockStep e.source e.target) :
    let A := Matrix.reindex (hnnWireBasisEquiv e.target.val hTarget)
      (hnnWireBasisEquiv e.source.val hSource) (hnnClockEdgeMatrix hw gate e)
    A=1 ∨ ∃ (i : Fin (2*width*rounds-1)) (k : ℕ), k+1<width ∧ A=hnnWireAdjacentMatrix (gate i) k := by
  let S := hnnWireBasisEquiv e.source.val hSource
  let T := hnnWireBasisEquiv e.target.val hTarget
  obtain ⟨i,r,hA,hR,hr⟩ | ⟨round,t,_,ht,hOdd,hSweep,hA,hR⟩ := h
  · let j : Fin (2*width*rounds-1) := ⟨i,by have := hA.1; omega⟩
    left
    ext y x : 1
    change hnnClockEdgeMatrix hw gate e (T.symm y) (S.symm x)=(1 : Matrix _ _ ℂ) y x
    rw [hnnClockEdgeMatrix_ordered_identity hw gate e j r hA hR (Or.inl hr),Matrix.one_apply]
    have hY : hnnConfigurationData (T.symm y).val=List.ofFn y := by
      exact (hnnWireBasisEquiv_word e.target.val hTarget (T.symm y)).symm.trans
        (congrArg List.ofFn (T.apply_symm_apply y))
    have hX : hnnConfigurationData (S.symm x).val=List.ofFn x := by
      exact (hnnWireBasisEquiv_word e.source.val hSource (S.symm x)).symm.trans
        (congrArg List.ofFn (S.apply_symm_apply x))
    simp only [hY,hX,List.ofFn_inj]
  · let j : Fin (2*width*rounds-1) := ⟨2*width*round+t,by have := hA.1; omega⟩
    right
    refine ⟨j,t/2,by omega,?_⟩
    ext y x : 1
    change hnnClockEdgeMatrix hw gate e (T.symm y) (S.symm x)=
      hnnAdjacentWireGate (gate j) (t/2) (List.ofFn y) (List.ofFn x)
    rw [hnnClockGateSweep_edge_adjacentGate hw gate e t hOdd hSweep hA hR]
    have hY : hnnConfigurationData (T.symm y).val=List.ofFn y := by
      exact (hnnWireBasisEquiv_word e.target.val hTarget (T.symm y)).symm.trans
        (congrArg List.ofFn (T.apply_symm_apply y))
    have hX : hnnConfigurationData (S.symm x).val=List.ofFn x := by
      exact (hnnWireBasisEquiv_word e.source.val hSource (S.symm x)).symm.trans
        (congrArg List.ofFn (S.apply_symm_apply x))
    rw [hY,hX]

theorem hnnCircuitTransport_step {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]
    [DecidableEq α] [DecidableEq β] [DecidableEq κ]
    (M : Matrix β α ℂ) (hM : Mᴴ*M=1) (hM' : M*Mᴴ=1)
    (s : α ≃ κ) (t : β ≃ κ) (v : EuclideanSpace ℂ α) :
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ t (rectangularMatrixUnitary M hM hM' v) =
      WithLp.toLp 2 ((Matrix.reindex t s M).mulVec
        (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ s v).ofLp) := by
  ext i
  change (∑ j, M (t.symm i) j * v j) = ∑ j, M (t.symm i) (s.symm j) * v (s.symm j)
  exact (Fintype.sum_equiv s.symm _ _ fun _ => rfl).symm

attribute [local irreducible] hnnClockGraph

def hnnLegalPathWireEquiv {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (s : (hnnClockGraph width rounds hw).PathStart) (hs : s.val.val=hnnInitialConfiguration width)
    (t : ℕ) (ht : t≤(hnnClockGraph width rounds hw).pathEndIndex s.val) :
    HNNDataFiber width rounds ((hnnClockGraph width rounds hw).pathVertex s.val t) ≃ (Fin width → Bool) :=
  hnnWireBasisEquiv _ (hnnLegalPath_data_count hw hr s hs t ht)

def hnnLegalPathWireStep {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (s : (hnnClockGraph width rounds hw).PathStart) (hs : s.val.val=hnnInitialConfiguration width)
    (t : Fin ((hnnClockGraph width rounds hw).pathEndIndex s.val)) :
    Matrix (Fin width → Bool) (Fin width → Bool) ℂ :=
  let g := hnnClockGraph width rounds hw
  Matrix.reindex (hnnLegalPathWireEquiv hw hr s hs (t.val+1) (Nat.succ_le_of_lt t.isLt))
    (hnnLegalPathWireEquiv hw hr s hs t.val t.isLt.le) (hnnClockEdgeMatrix hw gate (g.componentEdge s t))

theorem hnnLegalPathWireStep_is_gate_or_identity {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (s : (hnnClockGraph width rounds hw).PathStart) (hs : s.val.val=hnnInitialConfiguration width)
    (t : Fin ((hnnClockGraph width rounds hw).pathEndIndex s.val)) :
    let A := hnnLegalPathWireStep hw hr gate s hs t
    A=1 ∨ ∃ (i : Fin (2*width*rounds-1)) (k : ℕ), k+1<width ∧ A=hnnWireAdjacentMatrix (gate i) k :=
  hnnClockEdge_wire_matrix hw gate _ _ _ (hnnLegalPath_edge_scheduled hw hr s hs t)

def hnnLegalPathWireEvaluation {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ)
    (s : (hnnClockGraph width rounds hw).PathStart) (hs : s.val.val=hnnInitialConfiguration width)
    (w : EuclideanSpace ℂ (Fin width → Bool)) :
    (t : ℕ) → t≤(hnnClockGraph width rounds hw).pathEndIndex s.val → EuclideanSpace ℂ (Fin width → Bool)
  | 0, _ => w
  | t+1, ht => WithLp.toLp 2
    ((hnnLegalPathWireStep hw hr gate s hs ⟨t,Nat.lt_of_succ_le ht⟩).mulVec
      (hnnLegalPathWireEvaluation hw hr gate s hs w t (Nat.le_of_succ_le ht)).ofLp)

theorem hnnLegalPathWireEvaluation_exact {width rounds : ℕ} (hw : 2≤width) (hr : 0<rounds)
    (gate : Fin (2*width*rounds-1) → Matrix (Fin 4) (Fin 4) ℂ) (hGate : ∀ i, (gate i)ᴴ*gate i=1)
    (s : (hnnClockGraph width rounds hw).PathStart) (hs : s.val.val=hnnInitialConfiguration width)
    (w : EuclideanSpace ℂ (HNNDataFiber width rounds s.val)) (t : ℕ)
    (ht : t≤(hnnClockGraph width rounds hw).pathEndIndex s.val) :
    let g := hnnClockGraph width rounds hw
    let V (t : ℕ) (ht : t≤g.pathEndIndex s.val) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hnnLegalPathWireEquiv hw hr s hs t ht)
    hnnLegalPathWireEvaluation hw hr gate s hs (V 0 (Nat.zero_le _) w) t ht =
      V t ht (g.pathPrefixUnitary s (hnnClockEdgeMatrix hw gate) (hnnClockEdgeMatrix_isometries hw gate hGate) t ht w) := by
  let g := hnnClockGraph width rounds hw
  let U := hnnClockEdgeMatrix hw gate
  let hU := hnnClockEdgeMatrix_isometries hw gate hGate
  let V (k : ℕ) (hk : k≤g.pathEndIndex s.val) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (hnnLegalPathWireEquiv hw hr s hs k hk)
  induction t with
  | zero => rfl
  | succ k ih =>
    let e := g.componentEdge s ⟨k,Nat.lt_of_succ_le ht⟩
    let v := g.pathPrefixUnitary s U hU k (Nat.le_of_succ_le ht) w
    change WithLp.toLp 2 ((hnnLegalPathWireStep hw hr gate s hs ⟨k,Nat.lt_of_succ_le ht⟩).mulVec
      (hnnLegalPathWireEvaluation hw hr gate s hs (V 0 (Nat.zero_le _) w) k (Nat.le_of_succ_le ht)).ofLp) =
      V (k+1) ht (rectangularMatrixUnitary (U e) (hU e).1 (hU e).2 v)
    rw [ih (Nat.le_of_succ_le ht)]
    exact (hnnCircuitTransport_step (U e) (hU e).1 (hU e).2 _ _ v).symm

end
end QMA1D
