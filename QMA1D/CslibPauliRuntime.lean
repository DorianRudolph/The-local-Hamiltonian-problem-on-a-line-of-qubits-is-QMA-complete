import CslibFrontier.Computability.Circuit.Quantum.PhaseCode
import CslibFrontier.Computability.Circuit.Quantum.Classical
import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Computability.Circuit.Quantum.PhaseCode.Relabel
import QMA1D.PauliMeasurement

/-! Phase-gate implementations for the runtime-selected Pauli readout. -/

namespace QMA1D

open Cslib.Quantum Cslib.Quantum.GateCode Turing.MultiTapeTM

private def monomial (g : PhaseGateCode) : Prop := g.1=true ∨ g.2.1=false

private noncomputable def phaseStep {m : ℕ} (g : PhaseGateCode) (x : Fin m → Bool) :
    ℂ × (Fin m → Bool) :=
  if g.1 then
    (if (g.2.2.1::g.2.2.2).all (readBit x) then (bif g.2.1 then -Complex.I else Complex.I) else 1,x)
  else (1,classicalStep g.2 x)

private noncomputable def phaseRun {m : ℕ} :
    List PhaseGateCode → (Fin m → Bool) → ℂ × (Fin m → Bool)
  | [], x => (1,x)
  | g::gs, x =>
    let a := phaseStep g x
    let b := phaseRun gs a.2
    (a.1*b.1,b.2)

private theorem eval_phaseStep {m : ℕ} (g : PhaseGateCode) (hg : g.WellFormed m)
    (hm : monomial g) (x : Fin m → Bool) :
    (Circuit.ofPhaseCodes m [g]).eval (ket x) = (phaseStep g x).1 • ket (phaseStep g x).2 := by
  obtain ⟨p,⟨inv,t,cs⟩⟩ := g
  cases p
  · have hi : inv=false := by simpa [monomial] using hm
    subst inv
    have hcl : IsClassical m [(false,t,cs)] := fun g' h' => by
      obtain rfl := List.mem_singleton.mp h'
      exact ⟨rfl,hg⟩
    rw [show [(false,false,t,cs)] = [(false,t,cs)].map (fun c => ((false,c) : PhaseGateCode)) from rfl,
      Circuit.ofPhaseCodes_map,Circuit.eval_ofCodes_ket hcl]
    simp [phaseStep,classicalRun]
  · obtain ⟨k,e,he,hall⟩ := PhaseGateCode.exists_toPlacedGate?_eq_ctrlPhase hg
    have hall' : (t::cs).all (readBit x)=decide (∀ i, x (e i)=true) := by
      have h := hall (Fin.snoc x false)
      simp only [Fin.init_snoc] at h
      rw [← h]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      apply forall₂_congr
      intro c hc
      have hc' : c<m := hg.2.2 c hc
      change (readBit x c = true) ↔ (readBit (Fin.snoc x false) c = true)
      rw [readBit_of_lt _ hc',readBit_of_lt _ (Nat.lt_succ_of_lt hc')]
      change (x ⟨c,hc'⟩ = true) ↔
        (Fin.snoc (α := fun _ => Bool) x false (Fin.castSucc ⟨c,hc'⟩) = true)
      rw [Fin.snoc_castSucc]
    simp only [Circuit.ofPhaseCodes,List.filterMap_cons,List.filterMap_nil,he,Circuit.eval_cons,
      Circuit.eval_nil,PlacedGate.eval_ctrlPhase_ket,phaseStep,ite_true,hall',decide_eq_true_eq]

private theorem eval_phaseRun {m : ℕ} (gs : List PhaseGateCode)
    (h : ∀ g∈gs, g.WellFormed m ∧ monomial g) (x : Fin m → Bool) :
    (Circuit.ofPhaseCodes m gs).eval (ket x) = (phaseRun gs x).1 • ket (phaseRun gs x).2 := by
  induction gs generalizing x with
  | nil => simp [phaseRun,Circuit.ofPhaseCodes]
  | cons g gs ih =>
    rw [Circuit.ofPhaseCodes_cons,Circuit.eval_append,
      eval_phaseStep g (h g (by simp)).1 (h g (by simp)).2,map_smul,
      ih (fun c hc => h c (List.mem_cons_of_mem _ hc)),smul_smul]
    rfl

private def nativeCNOT (c t : ℕ) : PhaseGateCode := (false,false,t,[c])

private def nativePhase (t : ℕ) (cs : List ℕ) : PhaseGateCode :=
  (true,false,t,cs)

private def nativeCZ (c t : ℕ) : List PhaseGateCode :=
  [nativePhase c [t],nativePhase c [t]]

/-- Controlled Pauli gates. The Y circuit uses Y = i X Z. -/
def phaseControlledPauli (axis : PauliAxis) (control target : ℕ) : List PhaseGateCode :=
  match axis with
  | .X => [nativeCNOT control target]
  | .Y => nativePhase control [] :: nativeCZ control target ++ [nativeCNOT control target]
  | .Z => nativeCZ control target

theorem phaseControlledPauli_relabel (ρ : ℕ → ℕ) (p : PauliAxis) (c t : ℕ) :
    (phaseControlledPauli p c t).map (PhaseGateCode.relabel ρ) =
      phaseControlledPauli p (ρ c) (ρ t) := by
  cases p <;> simp [phaseControlledPauli,nativeCZ,nativeCNOT,nativePhase,PhaseGateCode.relabel]

theorem phaseControlledPauli_target_mem {c t : ℕ} (axis : PauliAxis) :
    ∀ g∈phaseControlledPauli axis c t, g.2.2.1=c ∨ g.2.2.1=t := by
  intro g hg
  cases axis <;>
    simp [phaseControlledPauli,nativeCZ,nativeCNOT,nativePhase] at hg
  · subst g
    exact Or.inr rfl
  · rcases hg with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · subst g
    exact Or.inl rfl

private theorem phaseControlledPauli_valid {m c t : ℕ} (hc : c<m) (ht : t<m) (hne : c≠t) (axis : PauliAxis) :
    ∀ g∈phaseControlledPauli axis c t, g.WellFormed m ∧ monomial g := by
  have h (g : PhaseGateCode)
      (hg : g∈[nativeCNOT c t,nativePhase c [],nativePhase c [t]]) : g.WellFormed m ∧ monomial g := by
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hg
    rcases hg with rfl | rfl | rfl <;>
      simp [nativeCNOT,nativePhase,monomial,PhaseGateCode.WellFormed,GateCode.WellFormed,hc,ht,hne,hne.symm]
  intro g hg
  apply h
  cases axis <;> simp [phaseControlledPauli,nativeCZ] at hg ⊢ <;> tauto

theorem phaseControlledPauli_wellFormed {m c t : ℕ} (hc : c<m) (ht : t<m) (hne : c≠t) (axis : PauliAxis) :
    ∀ g∈phaseControlledPauli axis c t, g.WellFormed m :=
  fun g hg => (phaseControlledPauli_valid hc ht hne axis g hg).1

theorem phaseControlledPauli_polytime {α : Type} {e : α ↪ List Bool} {c t : α → ℕ}
    (hc : ComputableInPolyTime c e encUnary) (ht : ComputableInPolyTime t e encUnary)
    (p : PauliAxis) :
    ComputableInPolyTime (fun x => phaseControlledPauli p (c x) (t x)) e (encList encPhaseGateCode) := by
  cases p <;> simp only [phaseControlledPauli,nativeCZ,nativeCNOT,nativePhase] <;> fun_prop

/-- The native gate sequence applies precisely the selected Pauli to a
computational-basis input when the control is set. -/
theorem phaseControlledPauli_ket {m : ℕ} (c t : Fin m) (hne : c≠t) (p : PauliAxis)
    (x : Fin m → Bool) :
    let f := if x c then (match p with
      | .X => (1 : ℂ)
      | .Y => if x t then -Complex.I else Complex.I
      | .Z => if x t then -1 else 1) else 1
    let y := if x c && (p==.X || p==.Y) then Function.update x t (!x t) else x
    (Circuit.ofPhaseCodes m (phaseControlledPauli p c.val t.val)).eval (ket x) = f • ket y := by
  intro f y
  rw [eval_phaseRun _ (phaseControlledPauli_valid c.isLt t.isLt (fun h => hne (Fin.ext h)) p)]
  have ht := t.isLt
  have hc := c.isLt
  have hn : c.val≠t.val := fun h => hne (Fin.ext h)
  cases p <;> cases hx : x c <;> cases hy : x t <;> (
    have hUpdate := Function.update_eq_self t x
    rw [hy] at hUpdate
    simp [f,y,phaseControlledPauli,nativeCZ,nativeCNOT,nativePhase,phaseRun,phaseStep,
      classicalStep,readBit_of_lt,hc,ht,hx,hy,hUpdate])

/-- The monomial action of a controlled single-qubit Pauli. -/
noncomputable def phasePauliAction {m : ℕ} (c t : Fin m) (p : PauliAxis) (x : Fin m → Bool) :
    ℂ × (Fin m → Bool) :=
  (if x c then (match p with
      | .X => 1
      | .Y => if x t then -Complex.I else Complex.I
      | .Z => if x t then -1 else 1) else 1,
    if x c && (p==.X || p==.Y) then Function.update x t (!x t) else x)

noncomputable def phasePauliWordAction {m : ℕ} (c : Fin m) (p : PauliAxis) :
    List (Fin m) → (Fin m → Bool) → ℂ × (Fin m → Bool)
  | [], x => (1,x)
  | t::ts, x =>
    let a := phasePauliAction c t p x
    let b := phasePauliWordAction c p ts a.2
    (a.1*b.1,b.2)

theorem ofPhaseCodes_append {m : ℕ} (a b : List PhaseGateCode) :
    Circuit.ofPhaseCodes m (a++b)=Circuit.ofPhaseCodes m a++Circuit.ofPhaseCodes m b := by
  simp only [Circuit.ofPhaseCodes,List.filterMap_append]

theorem phasePauliWord_ket {m : ℕ} (c : Fin m) (p : PauliAxis) (ts : List (Fin m))
    (ht : c∉ts) (x : Fin m → Bool) :
    (Circuit.ofPhaseCodes m (ts.flatMap (fun t => phaseControlledPauli p c.val t.val))).eval (ket x) =
      (phasePauliWordAction c p ts x).1 • ket (phasePauliWordAction c p ts x).2 := by
  induction ts generalizing x with
  | nil => simp [phasePauliWordAction,Circuit.ofPhaseCodes]
  | cons t ts ih =>
    have hne : c≠t := fun h => ht (by simp [h])
    have ht' : c∉ts := fun h => ht (List.mem_cons_of_mem _ h)
    rw [List.flatMap_cons,ofPhaseCodes_append,Circuit.eval_append,
      show (Circuit.ofPhaseCodes m (phaseControlledPauli p c.val t.val)).eval (ket x) =
        (phasePauliAction c t p x).1 • ket (phasePauliAction c t p x).2 from phaseControlledPauli_ket c t hne p x]
    rw [map_smul,ih ht',smul_smul]
    rfl

theorem phasePauliWord_off {m : ℕ} (c q : Fin m) (p : PauliAxis) (ts : List (Fin m))
    (hq : q∉ts) (x : Fin m → Bool) :
    (phasePauliWordAction c p ts x).2 q=x q := by
  induction ts generalizing x with
  | nil => rfl
  | cons t ts ih =>
    have hne : q≠t := fun h => hq (by simp [h])
    have ht : q∉ts := fun h => hq (List.mem_cons_of_mem _ h)
    simp only [phasePauliWordAction,ih ht,phasePauliAction]
    split
    · rw [Function.update_of_ne hne]
    · rfl

theorem phasePauliWord_disabled {m : ℕ} (c : Fin m) (p : PauliAxis) (ts : List (Fin m))
    (x : Fin m → Bool) (hc : x c=false) :
    phasePauliWordAction c p ts x=(1,x) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp [phasePauliWordAction,phasePauliAction,hc,ih]

private def enableCode (e flag sel : ℕ) : PhaseGateCode := (false,false,e,[flag,sel])

private theorem enableCode_eval {m : ℕ} (e flag sel : Fin m)
    (hef : e≠flag) (hes : e≠sel) (hfs : flag≠sel) (x : Fin m → Bool) :
    (Circuit.ofPhaseCodes m [enableCode e.val flag.val sel.val]).eval (ket x) =
      ket (Function.update x e (x e ^^ (x flag && x sel))) := by
  have h : IsClassical m [(false,e.val,[flag.val,sel.val])] := by
    intro g hg
    obtain rfl := List.mem_singleton.mp hg
    refine ⟨rfl,by simp,?_ ,?_⟩
    · have h₁ : e.val≠flag.val := fun h => hef (Fin.ext h)
      have h₂ : e.val≠sel.val := fun h => hes (Fin.ext h)
      have h₃ : flag.val≠sel.val := fun h => hfs (Fin.ext h)
      simp [h₁,h₂,h₃]
    · intro j hj
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at hj
      rcases hj with rfl | rfl | rfl
      · exact e.isLt
      · exact flag.isLt
      · exact sel.isLt
  rw [show [enableCode e.val flag.val sel.val] =
    [(false,e.val,[flag.val,sel.val])].map (fun c => ((false,c) : PhaseGateCode)) from rfl,
    Circuit.ofPhaseCodes_map,Circuit.eval_ofCodes_ket h]
  simp [classicalRun,classicalStep,readBit_of_lt,e.isLt,flag.isLt,sel.isLt]

private def signCodes (en : ℕ) (neg : Bool) : List PhaseGateCode :=
  if neg then [nativePhase en [],nativePhase en []] else []

private theorem signCodes_eval {m : ℕ} (e : Fin m) (neg : Bool) (x : Fin m → Bool) :
    (Circuit.ofPhaseCodes m (signCodes e.val neg)).eval (ket x) =
      (if neg && x e then (-1 : ℂ) else 1) • ket x := by
  cases neg
  · simp [signCodes,Circuit.ofPhaseCodes]
  · have h : ∀ g∈signCodes e.val true, g.WellFormed m ∧ monomial g := by
      intro g hg
      have he := e.isLt
      have hg' : g=nativePhase e.val [] := by simpa [signCodes] using hg
      subst g
      simp [nativePhase,monomial,PhaseGateCode.WellFormed,he]
    rw [eval_phaseRun _ h]
    cases hx : x e <;> simp [signCodes,nativePhase,phaseRun,phaseStep,readBit_of_lt,e.isLt,hx]

/-- The native selected branch, including its sign and the uncomputation of
the scratch control. -/
def phasePauliBranchCodes {m : ℕ} (e flag sel : Fin m) (p : PauliAxis)
    (ts : List (Fin m)) (neg : Bool) : List PhaseGateCode :=
  [enableCode e.val flag.val sel.val] ++ signCodes e.val neg ++
    ts.flatMap (fun t => phaseControlledPauli p e.val t.val) ++ [enableCode e.val flag.val sel.val]

theorem phasePauliBranchCodes_expand {m : ℕ} (e flag sel : Fin m) (p : PauliAxis)
    (ts : List (Fin m)) (neg : Bool) :
    phasePauliBranchCodes e flag sel p ts neg =
      [(false,false,e.val,[flag.val,sel.val])] ++
        (if neg then [(true,false,e.val,[]),(true,false,e.val,[])] else []) ++
        ts.flatMap (fun t => phaseControlledPauli p e.val t.val) ++
        [(false,false,e.val,[flag.val,sel.val])] := rfl

theorem phasePauliBranch_ket {m : ℕ} (e flag sel : Fin m) (p : PauliAxis)
    (ts : List (Fin m)) (neg : Bool) (x : Fin m → Bool)
    (hef : e≠flag) (hes : e≠sel) (hfs : flag≠sel)
    (he : e∉ts) (hf : flag∉ts) (hs : sel∉ts) (hz : x e=false) :
    let b := x flag && x sel
    let z := phasePauliWordAction e p ts (Function.update x e b)
    (Circuit.ofPhaseCodes m (phasePauliBranchCodes e flag sel p ts neg)).eval (ket x) =
      ((if neg && b then -1 else 1)*z.1) • ket (Function.update z.2 e false) := by
  intro b z
  have hb : (x e ^^ (x flag && x sel))=b := by simp [hz,b]
  unfold phasePauliBranchCodes
  simp only [ofPhaseCodes_append,Circuit.eval_append]
  rw [enableCode_eval e flag sel hef hes hfs,hb,signCodes_eval,map_smul,phasePauliWord_ket e p ts he]
  simp only [map_smul]
  rw [enableCode_eval e flag sel hef hes hfs]
  have hZ : (phasePauliWordAction e p ts (Function.update x e b)).2 e=b := by
    rw [phasePauliWord_off e e p ts he,Function.update_self]
  have hF : (phasePauliWordAction e p ts (Function.update x e b)).2 flag=x flag := by
    rw [phasePauliWord_off e flag p ts hf,Function.update_of_ne hef.symm]
  have hS : (phasePauliWordAction e p ts (Function.update x e b)).2 sel=x sel := by
    rw [phasePauliWord_off e sel p ts hs,Function.update_of_ne hes.symm]
  have hx : (b ^^ (x flag && x sel))=false := by
    change (b ^^ b)=false
    simp
  rw [hZ,hF,hS,hx,Function.update_self,smul_smul]

/-- An unselected branch preserves the entire state on each basis vector with
its enable scratch wire cleared. -/
theorem phasePauliBranch_disabled {m : ℕ} (e flag sel : Fin m) (p : PauliAxis)
    (ts : List (Fin m)) (neg : Bool) (x : Fin m → Bool)
    (hef : e≠flag) (hes : e≠sel) (hfs : flag≠sel)
    (he : e∉ts) (hf : flag∉ts) (hs : sel∉ts) (hz : x e=false)
    (hb : (x flag && x sel)=false) :
    (Circuit.ofPhaseCodes m (phasePauliBranchCodes e flag sel p ts neg)).eval (ket x)=ket x := by
  have hr := phasePauliBranch_ket e flag sel p ts neg x hef hes hfs he hf hs hz
  dsimp only at hr
  rw [hb] at hr
  have heq : Function.update x e false=x := by simp [hz]
  rw [heq,phasePauliWord_disabled e p ts x hz] at hr
  simpa [heq] using hr

/-- Every branch leaves the classical label on every non-target, non-enable
wire intact. -/
theorem phasePauliBranch_basis_preserves {m : ℕ} (e flag sel j : Fin m) (p : PauliAxis)
    (ts : List (Fin m)) (neg : Bool) (x : Fin m → Bool)
    (hef : e≠flag) (hes : e≠sel) (hfs : flag≠sel)
    (he : e∉ts) (hf : flag∉ts) (hs : sel∉ts) (hz : x e=false)
    (hj : j∉ts) (hne : j≠e) :
    ∃ (z : ℂ) (y : Fin m → Bool), y j=x j ∧ y e=false ∧
      (Circuit.ofPhaseCodes m (phasePauliBranchCodes e flag sel p ts neg)).eval (ket x)=z • ket y := by
  have h := phasePauliBranch_ket e flag sel p ts neg x hef hes hfs he hf hs hz
  dsimp only at h
  refine ⟨_,_,?_,Function.update_self ..,h⟩
  rw [Function.update_of_ne hne,phasePauliWord_off _ _ _ _ hj,Function.update_of_ne hne]

private noncomputable def flagHadamard {m : ℕ} (t : Fin m) : Circuit m :=
  Circuit.ofCodes m [(true,t.val,[])]

theorem ofPhaseCodes_flagHadamard {m : ℕ} (t : Fin m) :
    Circuit.ofPhaseCodes m [(false,true,t.val,[])]=flagHadamard t := rfl

private noncomputable def flagRoot : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)

private theorem flagRoot_mul : flagRoot*flagRoot=1/2 := by
  have hr : (0 : ℝ)≤2 := by norm_num
  unfold flagRoot
  rw [← Complex.ofReal_mul,← mul_inv,Real.mul_self_sqrt hr]
  norm_num

private theorem flagHadamard_ket {m : ℕ} (t : Fin m) (x : Fin m → Bool) :
    (flagHadamard t).eval (ket x) =
      flagRoot • ket (Function.update x t false) +
        (if x t then -flagRoot else flagRoot) • ket (Function.update x t true) := by
  obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr
    (show GateCode.WellFormed m (true,t.val,[]) from ⟨t.isLt,rfl⟩))
  simp only [flagHadamard,Circuit.ofCodes,List.filterMap_cons,List.filterMap_nil,hg,
    Circuit.eval_cons,Circuit.eval_nil]
  rw [eval_toPlacedGate_hadamard_ket hg t.isLt,Fintype.sum_bool]
  cases x t <;> simp [flagRoot,add_comm]

/-- The basis columns of a two-Hadamard readout with a controlled
monomial operation, allowing separate classical records for the two branches. -/
theorem flagHadamard_readout_ket {m : ℕ} (t : Fin m) (U : Circuit m)
    {x y₀ y₁ : Fin m → Bool} (hx : x t=false) (hy₀ : y₀ t=false) (hy₁ : y₁ t=true) (s : ℂ)
    (h0 : U.eval (ket x)=ket y₀) (h1 : U.eval (ket (Function.update x t true))=s • ket y₁) :
    ((flagHadamard t ++ U ++ flagHadamard t).eval (ket x)) =
      (1/2 : ℂ) • (ket y₀ + ket (Function.update y₀ t true) +
        s • (ket (Function.update y₁ t false) - ket y₁)) := by
  have hx0 : Function.update x t false=x := by simp [hx]
  have hy0 : Function.update y₀ t false=y₀ := by simp [hy₀]
  have hy1 : Function.update y₁ t true=y₁ := by simp [hy₁]
  rw [Circuit.eval_append,Circuit.eval_append,flagHadamard_ket,hx0,hx,ite_eq_right (by decide : ¬false=true)]
  simp only [map_add,map_smul,h0,h1,flagHadamard_ket,hy0,hy₀,hy1,hy₁,
    Bool.false_eq_true,ite_true,ite_false,
    smul_add,smul_sub,smul_smul,flagRoot_mul]
  have h1' : flagRoot*s*flagRoot=(1/2 : ℂ)*s := by
    rw [mul_right_comm,flagRoot_mul]
  simp [h1',neg_smul,sub_eq_add_neg,add_assoc]

/-- Exact basis columns of the Hadamard test used by the native readout.
The controlled circuit fixes the zero branch and implements a signed
permutation in the one branch. -/
theorem flagHadamard_test_ket {m : ℕ} (t : Fin m) (U : Circuit m)
    {x y : Fin m → Bool} (hx : x t=false) (hy : y t=true) (s : ℂ)
    (h0 : U.eval (ket x)=ket x) (h1 : U.eval (ket (Function.update x t true))=s • ket y) :
    ((flagHadamard t ++ U ++ flagHadamard t).eval (ket x)) =
      (1/2 : ℂ) • (ket x + ket (Function.update x t true) +
        s • (ket (Function.update y t false) - ket y)) :=
  flagHadamard_readout_ket t U hx hx hy s h0 h1

/-- States supported on the specified values of protected bits. -/
def supportedOnBits {m : ℕ} (mask : Fin m → Prop) (b : Fin m → Bool) (v : Qubits m) : Prop :=
  ∀ y, v.ofLp y≠0 → ∀ i, mask i → y i=b i

private theorem supportedOnBits_ket {m : ℕ} {y b : Fin m → Bool} {P : Fin m → Prop}
    (h : ∀ i, P i → y i=b i) : supportedOnBits P b (ket y) := by
  intro z hz
  have he : z=y := by
    by_contra hn
    exact hz (by simp [ket_apply,hn])
  subst z
  exact h

private theorem supportedOnBits_smul {m : ℕ} {b : Fin m → Bool} {P : Fin m → Prop}
    {v : Qubits m} (h : supportedOnBits P b v) (a : ℂ) : supportedOnBits P b (a • v) := by
  intro y hy i hi
  apply h y _ i hi
  intro hz
  exact hy (by simp [hz])

private theorem supportedOnBits_sum {m : ℕ} {b : Fin m → Bool} {P : Fin m → Prop}
    {ι : Type*} (I : Finset ι) (V : ι → Qubits m) (h : ∀ j ∈ I, supportedOnBits P b (V j)) :
    supportedOnBits P b (∑ j ∈ I, V j) := by
  classical
  intro y hy i hi
  by_contra hne
  apply hy
  rw [WithLp.ofLp_sum,Finset.sum_apply]
  exact Finset.sum_eq_zero fun j hj => by
    by_contra hz
    exact hne (h j hj y hz i hi)

private theorem protected_update {m : ℕ} {P : Fin m → Prop} {x b : Fin m → Bool}
    (h : ∀ i, P i → x i=b i) (t : Fin m) (ht : ¬P t) (v : Bool) :
    ∀ i, P i → Function.update x t v i=b i := by
  intro i hi
  have hne : i≠t := fun he => ht (he ▸ hi)
  rw [Function.update_of_ne hne]
  exact h i hi

private theorem protected_gate {m : ℕ} {P : Fin m → Prop} {x b : Fin m → Bool}
    (h : ∀ i, P i → x i=b i) (g : PhaseGateCode) (hg : g.WellFormed m)
    (ht : ∀ i, P i → i.val≠g.2.2.1) :
    supportedOnBits P b ((Circuit.ofPhaseCodes m [g]).eval (ket x)) := by
  obtain ⟨p,⟨kind,t,cs⟩⟩ := g
  cases p
  · cases kind
    · rw [eval_phaseStep _ hg (Or.inr rfl)]
      apply supportedOnBits_smul
      apply supportedOnBits_ket
      intro i hi
      have hne := ht i hi
      change (classicalStep (false,t,cs) x) i=b i
      rw [classicalStep]
      split
      next hh => rw [Function.update_of_ne (fun he => hne (congrArg Fin.val he))]; exact h i hi
      next => exact h i hi
    · obtain ⟨hlt,rfl⟩ := hg
      let a : Fin m := ⟨t,hlt⟩
      change supportedOnBits P b ((flagHadamard a).eval (ket x))
      rw [flagHadamard_ket]
      have ha : ¬P a := fun hp => ht a hp rfl
      have h₀ := supportedOnBits_smul
        (supportedOnBits_ket (protected_update h a ha false)) flagRoot
      have h₁ := supportedOnBits_smul
        (supportedOnBits_ket (protected_update h a ha true)) (if x a then -flagRoot else flagRoot)
      intro y hy i hi
      by_cases he : y i=b i
      · exact he
      · exfalso
        apply hy
        have hL : (flagRoot • ket (Function.update x a false) : Qubits m).ofLp y=0 := by
          by_contra hn
          exact he (h₀ y hn i hi)
        have hR : ((if x a then -flagRoot else flagRoot) • ket (Function.update x a true) : Qubits m).ofLp y=0 := by
          by_contra hn
          exact he (h₁ y hn i hi)
        rw [WithLp.ofLp_add,Pi.add_apply,hL,hR,add_zero]
  · rw [eval_phaseStep _ hg (Or.inl rfl)]
    apply supportedOnBits_smul
    simpa [phaseStep] using supportedOnBits_ket h

/-- Phase gates preserve the classical contents of all protected wires
provided the list never targets those wires. -/
theorem protected_phaseCodes {m : ℕ} {P : Fin m → Prop} {b : Fin m → Bool}
    (gs : List PhaseGateCode) (h : ∀ g∈gs, g.WellFormed m ∧ ∀ i, P i → i.val≠g.2.2.1)
    (v : Qubits m) (hv : supportedOnBits P b v) :
    supportedOnBits P b ((Circuit.ofPhaseCodes m gs).eval v) := by
  classical
  induction gs generalizing v with
  | nil => simpa [Circuit.ofPhaseCodes] using hv
  | cons g gs ih =>
    rw [Circuit.ofPhaseCodes_cons,Circuit.eval_append]
    apply ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
    rw [← sum_smul_ket v,map_sum]
    apply supportedOnBits_sum
    intro x _
    rw [map_smul]
    by_cases hx : v.ofLp x=0
    · simp [hx,supportedOnBits]
    · exact supportedOnBits_smul
        (protected_gate (hv x hx) g (h g (by simp)).1 (h g (by simp)).2) _

private theorem measureProb_sum_of_labels {ι κ : Type*} [Fintype κ]
    (label : ι → κ) (V : κ → EuclideanSpace ℂ ι) (S : Finset ι)
    (h : ∀ k j, label j≠k → (V k).ofLp j=0) :
    measureProb (∑ k, V k) S = ∑ k, measureProb (V k) S := by
  classical
  unfold measureProb
  simp only [WithLp.ofLp_sum,Finset.sum_apply]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.sum_eq_single (label j)]
  · symm
    apply Finset.sum_eq_single (label j)
    · intro k _ hne
      rw [h k j hne.symm,norm_zero,zero_pow two_ne_zero]
    · simp
  · intro k _ hne
    exact h k j hne.symm
  · simp

/-- Measuring after a coherent Hadamard coin layer gives the uniform mixture
over its coin seeds when the subsequent phase codes preserve those wires. -/
theorem measureProb_phaseCodes_after_coins {N o p : ℕ} (h : o+p≤N)
    (x : Fin N → Bool) (hx : ∀ i : Fin p, x (blockEmb o h i)=false)
    (gs : List PhaseGateCode) (hg : ∀ g∈gs, g.WellFormed N ∧
      ∀ i : Fin p, (blockEmb o h i).val≠g.2.2.1) (S : Finset (Fin N → Bool)) :
    measureProb ((Circuit.ofCodes N (hadamardCodes o p) ++ Circuit.ofPhaseCodes N gs).eval (ket x)) S =
      ∑ r : Fin p → Bool, ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^p‖^2 *
        measureProb ((Circuit.ofPhaseCodes N gs).eval (ket (glue (blockEmb o h) r x))) S := by
  classical
  let e := blockEmb o h
  let P (j : Fin N) := ∃ i, e i=j
  have preserve (r : Fin p → Bool) (y : Fin N → Bool)
      (hy : y ∘ e≠r) :
      (((Circuit.ofPhaseCodes N gs).eval (ket (glue e r x))).ofLp y)=0 := by
    by_contra hn
    have hh := protected_phaseCodes gs
      (fun g hg' => ⟨(hg g hg').1,fun j hj => by
        obtain ⟨i,rfl⟩ := hj
        exact (hg g hg').2 i⟩)
      (ket (glue e r x)) (supportedOnBits_ket (P := P) (fun _ _ => rfl))
    apply hy
    funext i
    exact (hh y hn (e i) ⟨i,rfl⟩).trans (glue_apply_emb e r x i)
  rw [Circuit.eval_append,eval_hadamardCodes_ket h x hx,map_sum]
  simp only [map_smul]
  rw [measureProb_sum_of_labels (fun y => y ∘ e) _ S]
  · simp only [measureProb_smul]
  · intro r j hj
    rw [WithLp.ofLp_smul,Pi.smul_apply,preserve r j hj,smul_zero]


/-- Insert a prescribed value into the coin block of an arbitrary state whose
coin wires are initially zero. -/
noncomputable def coinInsert {p N : ℕ} (e : Fin p ↪ Fin N) (r : Fin p → Bool) (v : Qubits N) :
    Qubits N :=
  ∑ y : Fin N → Bool, v.ofLp y • ket (glue e r y)

private theorem eval_hadamardCodes_coinInsert {N o p : ℕ} (h : o+p≤N) (v : Qubits N)
    (hv : ∀ y, v.ofLp y≠0 → ∀ i : Fin p, y (blockEmb o h i)=false) :
    (Circuit.ofCodes N (hadamardCodes o p)).eval v =
      ∑ r : Fin p → Bool, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^p • coinInsert (blockEmb o h) r v := by
  classical
  conv_lhs => rw [← sum_smul_ket v]
  rw [map_sum]
  simp only [map_smul,coinInsert,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : v.ofLp y=0
  · simp [hy]
  · rw [eval_hadamardCodes_ket h y (hv y hy),Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [smul_smul,smul_smul,mul_comm]

/-- Coin-register orthogonality also gives the uniform mixture when the
unmeasured wires hold an arbitrary entangled state. -/
theorem measureProb_phaseCodes_after_coins_state {N o p : ℕ} (h : o+p≤N) (v : Qubits N)
    (hv : ∀ y, v.ofLp y≠0 → ∀ i : Fin p, y (blockEmb o h i)=false)
    (gs : List PhaseGateCode) (hg : ∀ g∈gs, g.WellFormed N ∧
      ∀ i : Fin p, (blockEmb o h i).val≠g.2.2.1) (S : Finset (Fin N → Bool)) :
    measureProb ((Circuit.ofCodes N (hadamardCodes o p) ++ Circuit.ofPhaseCodes N gs).eval v) S =
      ∑ r : Fin p → Bool, ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)^p‖^2 *
        measureProb ((Circuit.ofPhaseCodes N gs).eval (coinInsert (blockEmb o h) r v)) S := by
  classical
  let e := blockEmb o h
  let P (j : Fin N) := ∃ i, e i=j
  have preserve (r : Fin p → Bool) (y : Fin N → Bool) (hy : y ∘ e≠r) :
      (((Circuit.ofPhaseCodes N gs).eval (coinInsert e r v)).ofLp y)=0 := by
    by_contra hn
    have hC : supportedOnBits P (glue e r (fun _ => false)) (coinInsert e r v) := by
      unfold coinInsert
      apply supportedOnBits_sum
      intro q _
      apply supportedOnBits_smul
      apply supportedOnBits_ket
      intro j hj
      obtain ⟨i,rfl⟩ := hj
      rw [glue_apply_emb,glue_apply_emb]
    have hh := protected_phaseCodes gs
      (fun g hg' => ⟨(hg g hg').1,fun j hj => by
        obtain ⟨i,rfl⟩ := hj
        exact (hg g hg').2 i⟩)
      (coinInsert e r v) hC
    apply hy
    funext i
    exact (hh y hn (e i) ⟨i,rfl⟩).trans (glue_apply_emb e r (fun _ => false) i)
  rw [Circuit.eval_append,eval_hadamardCodes_coinInsert h v hv,map_sum]
  simp only [map_smul]
  rw [measureProb_sum_of_labels (fun y => y ∘ e) _ S]
  · simp only [measureProb_smul]
  · intro r j hj
    rw [WithLp.ofLp_smul,Pi.smul_apply,preserve r j hj,smul_zero]


end QMA1D
