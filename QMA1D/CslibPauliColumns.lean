import QMA1D.CslibPauliRuntime
import QMA1D.CslibReadoutFrames
import QMA1D.XYZHadamardReadout
import QMA1D.XYZCoefficientNorm
import QMA1D.CoherentRepeatedCircuit

import QMA1D.XYZWitnessPadding

/-! Pauli matrix columns in the computational basis of Cslib's witness wires. -/

namespace QMA1D

open Cslib.Quantum Matrix

def pauliColumnBit (p : PauliAxis) (b : Bool) : Bool :=
  if p==.X || p==.Y then !b else b

noncomputable def pauliColumnPhase (p : PauliAxis) (b : Bool) : ℂ :=
  match p with
  | .X => 1
  | .Y => if b then -Complex.I else Complex.I
  | .Z => if b then -1 else 1

theorem pauliMat_column_bit (p : PauliAxis) (a b : Bool) :
    pauliMat p (finTwoEquiv.symm a) (finTwoEquiv.symm b) =
      if a=pauliColumnBit p b then pauliColumnPhase p b else 0 := by
  cases p <;> cases a <;> cases b <;> rfl

theorem phasePauliWordAction_enabled {N : ℕ} (e : Fin N) (p : PauliAxis)
    (ts : List (Fin N)) (hn : ts.Nodup) (he : e∉ts) (x : Fin N → Bool) (hx : x e=true) :
    phasePauliWordAction e p ts x =
      ((ts.map fun t => pauliColumnPhase p (x t)).prod,
        fun t => if t∈ts then pauliColumnBit p (x t) else x t) := by
  induction ts generalizing x with
  | nil => simp [phasePauliWordAction]
  | cons t ts ih =>
    obtain ⟨hnt,hn⟩ := List.nodup_cons.mp hn
    have het : e≠t := fun h => he (by simp [h])
    have hes : e∉ts := fun h => he (List.mem_cons_of_mem _ h)
    let y := Function.update x t (pauliColumnBit p (x t))
    have hA : phasePauliAction e t p x=(pauliColumnPhase p (x t),y) := by
      cases p <;> simp [phasePauliAction,hx,y,pauliColumnBit,pauliColumnPhase]
    have hy : y e=true := by simp [y,het,hx]
    have hY (q : Fin N) (hq : q∈ts) : y q=x q := by
      have hne : q≠t := fun h => hnt (h ▸ hq)
      exact Function.update_of_ne hne _ _
    have hSc : (ts.map fun q => pauliColumnPhase p (y q)) =
        ts.map (fun q => pauliColumnPhase p (x q)) :=
      List.map_congr_left (fun q hq => by rw [hY q hq])
    simp only [phasePauliWordAction,hA,ih hn hes y hy,List.map_cons,List.prod_cons,hSc]
    congr 1
    funext j
    by_cases hj : j=t
    · subst j
      simp [hnt,y]
    · simp [hj,y,Function.update_of_ne hj]

/-- The selected sites are listed in the same order as the native gates. -/
def xyzTermSites {n : ℕ} : XYZPauliTerm n → List (Fin n)
  | .inl _ => []
  | .inr (.inl (i,_)) => [bondLeft i,bondRight i]
  | .inr (.inr (i,_)) => [i]

def xyzTermAxis {n : ℕ} : XYZPauliTerm n → PauliAxis
  | .inl _ => .Z
  | .inr (.inl (_,p)) => p
  | .inr (.inr (_,p)) => p

theorem xyzTermSites_nodup {n : ℕ} (t : XYZPauliTerm n) : (xyzTermSites t).Nodup := by
  rcases t with _|⟨i,p⟩|⟨i,p⟩
  · simp [xyzTermSites]
  · have h : bondLeft i≠bondRight i := fun e => by
      have he := congrArg Fin.val e
      change i.val=i.val+1 at he
      omega
    simpa [xyzTermSites]
  · simp [xyzTermSites]

theorem xyzTermWord_eq_sites {n : ℕ} (t : XYZPauliTerm n) (i : Fin n) :
    xyzTermWord t i=if i∈xyzTermSites t then some (xyzTermAxis t) else none := by
  rcases t with _|⟨j,p⟩|⟨j,p⟩ <;> simp [xyzTermWord,xyzTermSites,xyzTermAxis]

def boolSpin {n : ℕ} (x : Fin n → Bool) : SpinConfig 2 n :=
  fun i => finTwoEquiv.symm (x i)

theorem boolSpin_injective {n : ℕ} : Function.Injective (boolSpin (n := n)) := by
  intro x y he
  funext i
  exact finTwoEquiv.symm.injective (congrFun he i)

theorem pauliWord_xyz_column {n : ℕ} (t : XYZPauliTerm n) (x y : Fin n → Bool) :
    pauliWord (xyzTermWord t) (boolSpin y) (boolSpin x) =
      if y=(fun i => if i∈xyzTermSites t then pauliColumnBit (xyzTermAxis t) (x i) else x i)
      then ((xyzTermSites t).map fun i => pauliColumnPhase (xyzTermAxis t) (x i)).prod else 0 := by
  classical
  let ts := xyzTermSites t
  let p := xyzTermAxis t
  let v (i : Fin n) := if i∈ts then pauliColumnBit p (x i) else x i
  let a (i : Fin n) := if i∈ts then pauliColumnPhase p (x i) else 1
  have hi (i : Fin n) :
      localPauliFactor (xyzTermWord t i) (boolSpin y i) (boolSpin x i) =
        if y i=v i then a i else 0 := by
    rw [xyzTermWord_eq_sites]
    by_cases h : i∈ts
    · simp [ts,p,v,a,h,boolSpin,localPauliFactor,pauliMat_column_bit]
    · simp [ts,p,v,a,h,boolSpin,localPauliFactor,Matrix.one_apply]
  have hProd : (∏ i : Fin n, a i)=(ts.map fun i => pauliColumnPhase p (x i)).prod := by
    rw [← List.prod_toFinset _ (xyzTermSites_nodup t)]
    unfold a
    rw [← Finset.prod_filter]
    congr 1
    ext i
    simp [ts]
  unfold pauliWord
  rw [siteTensor_apply]
  simp_rw [hi]
  rw [Fintype.prod_ite_zero,hProd]
  have he : (∀ i, y i=v i) ↔
      y=(fun i => if i∈xyzTermSites t then pauliColumnBit (xyzTermAxis t) (x i) else x i) :=
    ⟨fun h => funext h,fun h => congrFun h⟩
  simp only [he,ts,p]

/-- Read the physical qubits first and retain the unused suffix as a spectator. -/
def xyzLocalSplit {n l : ℕ} (h : n≤l) :
    (Fin l → Bool) ≃ SpinConfig 2 n × (Fin (l-n) → Bool) :=
  let e : Fin n ⊕ Fin (l-n) ≃ Fin l := finSumFinEquiv.trans (finCongr (by omega))
  ((Equiv.arrowCongr e.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow ..)).trans
    (Equiv.prodCongr (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv.symm) (Equiv.refl _))

@[simp] theorem xyzLocalSplit_phys {n l : ℕ} (h : n≤l) (x : Fin l → Bool) (i : Fin n) :
    (xyzLocalSplit h x).1 i=finTwoEquiv.symm (x (i.castLE h)) := rfl

@[simp] theorem xyzLocalSplit_pad {n l : ℕ} (h : n≤l) (x : Fin l → Bool) (i : Fin (l-n)) :
    (xyzLocalSplit h x).2 i=x ⟨n+i.val,by omega⟩ := rfl

/-- The selected Pauli operator on the local witness including its padding. -/
noncomputable def xyzPaddedPauli {n l : ℕ} (h : n≤l) (t : XYZPauliTerm n) :
    Matrix (Fin l → Bool) (Fin l → Bool) ℂ :=
  Matrix.reindex (xyzLocalSplit h).symm (xyzLocalSplit h).symm
    (PromiseStatement.xyzPaddedEffect (β := Fin (l-n) → Bool) (pauliWord (xyzTermWord t)))

theorem xyzPaddedPauli_Hermitian {n l : ℕ} (h : n≤l) (t : XYZPauliTerm n) :
    (xyzPaddedPauli h t).IsHermitian := by
  ext x y : 1
  change star (if (xyzLocalSplit h y).2=(xyzLocalSplit h x).2 then
    pauliWord (xyzTermWord t) (xyzLocalSplit h y).1 (xyzLocalSplit h x).1 else 0) =
    if (xyzLocalSplit h x).2=(xyzLocalSplit h y).2 then
      pauliWord (xyzTermWord t) (xyzLocalSplit h x).1 (xyzLocalSplit h y).1 else 0
  by_cases hn : (xyzLocalSplit h x).2=(xyzLocalSplit h y).2
  · have hh := congrFun (congrFun (pauliWord_isHermitian (xyzTermWord t)).eq
        (xyzLocalSplit h x).1) (xyzLocalSplit h y).1
    rw [ite_eq_left hn.symm,ite_eq_left hn]
    exact hh
  · rw [ite_eq_right (Ne.symm hn),ite_eq_right hn,star_zero]

theorem xyzPaddedEffect_mul {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    (A B : Matrix ι ι ℂ) :
    PromiseStatement.xyzPaddedEffect (β := β) A * PromiseStatement.xyzPaddedEffect B =
      PromiseStatement.xyzPaddedEffect (A*B) := by
  classical
  ext x y : 1
  simp only [Matrix.mul_apply,PromiseStatement.xyzPaddedEffect,Fintype.sum_prod_type,ite_mul,zero_mul,mul_ite,mul_zero]
  by_cases h : x.2=y.2
  · rw [ite_eq_left h]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single x.2]
    · simp [h]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro b _
    by_cases hxb : x.2=b
    · have hby : b≠y.2 := fun hh => h (hxb.trans hh)
      simp [hxb,hby]
    · simp [hxb]

theorem xyzPaddedEffect_one {ι β : Type*} [DecidableEq ι] [DecidableEq β] :
    PromiseStatement.xyzPaddedEffect (β := β) (1 : Matrix ι ι ℂ)=1 := by
  ext i j : 1
  by_cases h : i.2=j.2 <;> simp [PromiseStatement.xyzPaddedEffect,h,Matrix.one_apply,Prod.ext_iff]

theorem xyzPaddedPauli_sq {n l : ℕ} (h : n≤l) (t : XYZPauliTerm n) :
    xyzPaddedPauli h t*xyzPaddedPauli h t=1 := by
  have ht := pauliWord_isometry (xyzTermWord t)
  rw [(pauliWord_isHermitian _).eq] at ht
  let e := (xyzLocalSplit h).symm
  let A := PromiseStatement.xyzPaddedEffect (β := Fin (l-n) → Bool) (pauliWord (xyzTermWord t))
  change (Matrix.reindexAlgEquiv ℂ ℂ e A)*(Matrix.reindexAlgEquiv ℂ ℂ e A)=1
  rw [← map_mul]
  have hAA : A*A=1 := by
    unfold A
    rw [xyzPaddedEffect_mul,ht,xyzPaddedEffect_one]
  rw [hAA,map_one]

theorem xyzPaddedPauli_column {n l : ℕ} (h : n≤l) (t : XYZPauliTerm n)
    (x y : Fin l → Bool) :
    let ts := (xyzTermSites t).map (fun i => i.castLE h)
    let p := xyzTermAxis t
    xyzPaddedPauli h t y x =
      if y=(fun i => if i∈ts then pauliColumnBit p (x i) else x i)
      then (ts.map fun i => pauliColumnPhase p (x i)).prod else 0 := by
  classical
  intro ts p
  let z (i : Fin l) := if i∈ts then pauliColumnBit p (x i) else x i
  have hm (i : Fin n) : i.castLE h∈ts ↔ i∈xyzTermSites t := by
    exact List.mem_map_of_injective (f := fun i : Fin n => i.castLE h)
      (fun _ _ h' => Fin.ext (congrArg (fun j : Fin l => j.val) h'))
  have hn (i : Fin (l-n)) : (⟨n+i.val,by omega⟩ : Fin l)∉ts := by
    intro he
    obtain ⟨k,_,hk⟩ := List.mem_map.mp he
    have hh := congrArg Fin.val hk
    have hl := k.isLt
    change k.val=n+i.val at hh
    omega
  have hzPhys : (xyzLocalSplit h z).1=boolSpin
      (fun i => if i∈xyzTermSites t then pauliColumnBit p (x (i.castLE h)) else x (i.castLE h)) := by
    funext i
    rw [xyzLocalSplit_phys]
    simp only [z,hm,boolSpin,p]
  have hzPad : (xyzLocalSplit h z).2=(xyzLocalSplit h x).2 := by
    funext i
    simp [z,hn]
  have hPhys (v : Fin l → Bool) : (xyzLocalSplit h v).1=boolSpin (fun i => v (i.castLE h)) := rfl
  by_cases hy : y=z
  · have hp : (xyzLocalSplit h y).2=(xyzLocalSplit h x).2 := hy ▸ hzPad
    have hp' : (fun i : Fin n => y (i.castLE h))=
        fun i => if i∈xyzTermSites t then pauliColumnBit p (x (i.castLE h)) else x (i.castLE h) :=
      boolSpin_injective ((hPhys y).symm.trans (hy ▸ hzPhys))
    change (if (xyzLocalSplit h y).2=(xyzLocalSplit h x).2 then
      pauliWord (xyzTermWord t) (xyzLocalSplit h y).1 (xyzLocalSplit h x).1 else 0) =
        if y=z then _ else 0
    rw [ite_eq_left hp,ite_eq_left hy]
    rw [hPhys x,hPhys y,pauliWord_xyz_column]
    rw [if_pos hp']
    simp [ts,List.map_map,p,Function.comp_def]
  · have hp' (hPad : (xyzLocalSplit h y).2=(xyzLocalSplit h x).2)
        (hp : (fun i : Fin n => y (i.castLE h))=
          fun i => if i∈xyzTermSites t then pauliColumnBit p (x (i.castLE h)) else x (i.castLE h)) : False := by
      apply hy
      apply (xyzLocalSplit h).injective
      exact Prod.ext ((hPhys y).trans ((congrArg boolSpin hp).trans hzPhys.symm)) (hPad.trans hzPad.symm)
    change (if (xyzLocalSplit h y).2=(xyzLocalSplit h x).2 then
      pauliWord (xyzTermWord t) (xyzLocalSplit h y).1 (xyzLocalSplit h x).1 else 0) =
        if y=z then _ else 0
    rw [ite_eq_right hy]
    split_ifs with hPad
    · rw [hPhys x,hPhys y,pauliWord_xyz_column,if_neg (hp' hPad)]
    · rfl


/-- Applying the controlled word while its enable bit is set changes only the
data coordinates in its frame and contributes the product of the Pauli phases. -/
theorem phasePauliWordAction_frame {l N : ℕ} (e : Fin l ↪ Fin N) (f r u : Fin N)
    (hf : ∀ i, e i≠f) (hr : ∀ i, e i≠r) (hfr : f≠r)
    (hu : ∀ i, e i≠u) (huf : u≠f) (hur : u≠r)
    (base : Fin N → Bool) (hBase : base u=false)
    (p : PauliAxis) (ts : List (Fin l)) (hn : ts.Nodup)
    (x : Fin l → Bool) (b c : Bool) :
    let ρ := readoutFrame e f r hf hr hfr base
    let x' := Function.update (ρ (x,b,c)) u true
    let w := phasePauliWordAction u p (ts.map e) x'
    let y (i : Fin l) := if i∈ts then pauliColumnBit p (x i) else x i
    w.1=(ts.map fun i => pauliColumnPhase p (x i)).prod ∧
      Function.update w.2 u false=ρ (y,b,c) := by
  intro ρ x' w y
  have hNot : u∉ts.map e := by
    intro hm
    obtain ⟨i,_,hi⟩ := List.mem_map.mp hm
    exact hu i hi
  have hX : x' u=true := Function.update_self ..
  have hWord := phasePauliWordAction_enabled u p (ts.map e) (hn.map e.injective) hNot x' hX
  have hEq (i : Fin l) : x' (e i)=x i := by
    rw [show x' (e i)=Function.update (ρ (x,b,c)) u true (e i) from rfl,
      Function.update_of_ne (hu i)]
    exact readoutFrame_data ..
  have h₁ : w.1=(ts.map fun i => pauliColumnPhase p (x i)).prod := by
    change (phasePauliWordAction u p (ts.map e) x').1=_
    rw [hWord,List.map_map]
    simp [Function.comp_def,hEq]
  refine ⟨h₁,?_⟩
  symm
  apply readoutFrame_eq_of
  · intro i
    rw [Function.update_of_ne (hu i)]
    change (phasePauliWordAction u p (ts.map e) x').2 (e i)=_
    rw [hWord]
    simp [List.mem_map_of_injective e.injective,hEq,y]
  · rw [Function.update_of_ne huf.symm]
    have hnF : f∉ts.map e := by
      intro hm
      obtain ⟨i,_,hi⟩ := List.mem_map.mp hm
      exact hf i hi
    change (phasePauliWordAction u p (ts.map e) x').2 f=b
    rw [phasePauliWord_off _ _ _ _ hnF]
    change Function.update (ρ (x,b,c)) u true f=b
    rw [Function.update_of_ne huf.symm]
    exact readoutFrame_flag ..
  · rw [Function.update_of_ne hur.symm]
    have hnR : r∉ts.map e := by
      intro hm
      obtain ⟨i,_,hi⟩ := List.mem_map.mp hm
      exact hr i hi
    change (phasePauliWordAction u p (ts.map e) x').2 r=c
    rw [phasePauliWord_off _ _ _ _ hnR]
    change Function.update (ρ (x,b,c)) u true r=c
    rw [Function.update_of_ne hur.symm]
    exact readoutFrame_record ..
  · intro j hjF hjR hjE
    by_cases hj : j=u
    · subst j
      rw [Function.update_self,hBase]
    · have hJ : j∉ts.map e := by
        intro hm
        obtain ⟨i,_,hi⟩ := List.mem_map.mp hm
        exact hjE i hi
      rw [Function.update_of_ne hj]
      change (phasePauliWordAction u p (ts.map e) x').2 j=base j
      rw [phasePauliWord_off _ _ _ _ hJ]
      change Function.update (ρ (x,b,c)) u true j=base j
      rw [Function.update_of_ne hj]
      exact readoutFrame_off e f r hf hr hfr base _ j hjF hjR hjE


end QMA1D
