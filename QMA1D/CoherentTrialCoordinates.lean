import QMA1D.CoherentTrialAmplitudes
import QMA1D.CoherentRepeatedCircuit

/-! Coordinate maps for the blank input and programmed output registers. -/

namespace QMA1D

open Matrix

def trialBasisEquiv (zs : List ℤ) (n : ℕ) :
    ((Fin (trialSelectorWidth zs) → Bool) × SpinConfig 2 n × Bool) ≃ (Fin (trialWidth zs n) → Bool) where
  toFun p := trialBasisRow zs p.1 p.2.1 p.2.2
  invFun z := ((trialWireSplit zs n z).1,fun j => finTwoEquiv.symm (z (trialData zs j)),z (trialOutput zs n))
  left_inv p := by
    obtain ⟨header,x,b⟩ := p
    have hh : (trialWireSplit zs n (trialBasisRow zs header x b)).1=header := by
      unfold trialBasisRow
      rw [Equiv.apply_symm_apply]
    simp only [hh,trialBasisRow_data,Equiv.symm_apply_apply,trialBasisRow_out]
  right_inv z := by
    funext j
    refine Fin.addCases ?_ ?_ j
    · intro i
      simp only [trialBasisRow,trialWireSplit,pairCircuitRegisterSplit,Equiv.coe_fn_mk,Equiv.symm_mk,Fin.addCases_left]
    · intro a
      refine Fin.addCases ?_ ?_ a
      · intro i
        change trialBasisRow zs _ _ _ (trialData zs i)=_
        rw [trialBasisRow_data,Equiv.apply_symm_apply]
        rfl
      · intro i
        have h : i=0 := Subsingleton.elim _ _
        subst i
        change trialBasisRow zs _ _ _ (trialOutput zs n)=_
        rw [trialBasisRow_out]
        rfl

theorem trialProgrammedCoin_injective (zs : List ℤ) : Function.Injective (trialProgrammedCoin zs) := by
  let R := trialSelector zs
  let P := reversibleRegisterEquiv R.gates (fun a ha =>
    ReversibleBitGate.valid_mono (Nat.le_succ _) ((trialSelector_valid zs).2 a ha))
  intro u v h
  have he : P (trialCoinSeed zs u)=P (trialCoinSeed zs v) := h
  have hUV := P.injective he
  funext i
  have hh := congrFun hUV (trialCoinWire zs i)
  have he' (x : Fin (dyadicVerifierSamplingBits zs) → Bool) : trialCoinSeed zs x (trialCoinWire zs i)=x i := by
    change (if h : i.val<dyadicVerifierSamplingBits zs then x ⟨i.val,h⟩ else false)=x i
    exact dif_pos i.isLt
  rw [he',he'] at hh
  exact hh

def trialValidRows (zs : List ℤ) (n : ℕ) :
    (Fin (dyadicVerifierSamplingBits zs) → Bool) × SpinConfig 2 n × Bool ↪ (Fin (trialWidth zs n) → Bool) where
  toFun p := trialBasisRow zs (trialProgrammedCoin zs p.1) p.2.1 p.2.2
  inj' p q h := by
    have h' : (trialProgrammedCoin zs p.1,p.2)=(trialProgrammedCoin zs q.1,q.2) :=
      (trialBasisEquiv zs n).injective h
    exact Prod.ext (trialProgrammedCoin_injective zs (congrArg Prod.fst h')) (congrArg (fun q : (Fin (trialSelectorWidth zs) → Bool) × SpinConfig 2 n × Bool => q.2) h')

theorem trialValidRows_mem (zs : List ℤ) {n : ℕ} (z : Fin (trialWidth zs n) → Bool) :
    z ∈ Set.range (trialValidRows zs n) ↔ ∃ u, trialProgrammedCoin zs u=(trialWireSplit zs n z).1 := by
  constructor
  · rintro ⟨⟨u,x,b⟩,rfl⟩
    refine ⟨u,?_⟩
    change trialProgrammedCoin zs u = (trialWireSplit zs n (trialBasisRow zs (trialProgrammedCoin zs u) x b)).1
    rw [trialBasisRow,Equiv.apply_symm_apply]
  · rintro ⟨u,hu⟩
    refine ⟨(u,(trialBasisEquiv zs n).symm z |>.2),?_⟩
    have he := (trialBasisEquiv zs n).apply_symm_apply z
    change trialBasisRow zs (trialWireSplit zs n z).1 _ _=z at he
    change trialBasisRow zs (trialProgrammedCoin zs u) _ _=z
    rw [hu]
    exact he

noncomputable def trialInputMatrix (zs : List ℤ) (n : ℕ) :
    Matrix (Fin (trialWidth zs n) → Bool) (SpinConfig 2 n) ℂ :=
  Matrix.of fun z x => if z=trialBasisRow zs (fun _ => false) x false then 1 else 0

theorem trialInputMatrix_mulVec (zs : List ℤ) {n : ℕ} (x : SpinConfig 2 n → ℂ) :
    trialInputMatrix zs n *ᵥ x=trialInitializedSpinState zs x := by
  classical
  funext z
  let E := trialBasisEquiv zs n
  let y := E.symm z
  have he : z=trialBasisRow zs y.1 y.2.1 y.2.2 := (E.apply_symm_apply z).symm
  have hh (q : SpinConfig 2 n) :
      z=trialBasisRow zs (fun _ => false) q false ↔ y.1=(fun _ => false) ∧ y.2.1=q ∧ y.2.2=false := by
    rw [he]
    change E y=E (fun _ => false,q,false) ↔ _
    exact E.injective.eq_iff.trans (by simp [Prod.ext_iff])
  have hy : (trialWireSplit zs n z).1=y.1 := rfl
  have hb : (trialWireSplit zs n z).2 (Fin.last n)=y.2.2 := rfl
  have hX : (fun j => finTwoEquiv.symm ((trialWireSplit zs n z).2 (Fin.castAdd 1 j)))=y.2.1 := rfl
  simp only [Matrix.mulVec,dotProduct,trialInputMatrix,Matrix.of_apply,hh,ite_mul,one_mul,zero_mul,
    trialInitializedSpinState,trialInitializedState,hy,hb,hX,← funext_iff]
  by_cases h : y.1=(fun _ => false) ∧ y.2.2=false
  · simp only [h.1,h.2,true_and,and_true,ite_true]
    simp
  · have hh (q : SpinConfig 2 n) : ¬(y.1=(fun _ => false) ∧ y.2.1=q ∧ y.2.2=false) :=
      fun h' => h ⟨h'.1,h'.2.2⟩
    simp only [hh,if_neg h,ite_false,Finset.sum_const_zero]

theorem trialInputMatrix_isometry (zs : List ℤ) (n : ℕ) :
    (trialInputMatrix zs n)ᴴ*trialInputMatrix zs n=1 := by
  classical
  ext x y : 1
  let e (x : SpinConfig 2 n) := trialBasisRow zs (fun _ => false) x false
  have he : Function.Injective e := by
    intro x y he
    have h : (fun _ : Fin (trialSelectorWidth zs) => false,x,false)=(fun _ => false,y,false) :=
      (trialBasisEquiv zs n).injective he
    exact congrArg (fun q : (Fin (trialSelectorWidth zs) → Bool) × SpinConfig 2 n × Bool => q.2.1) h
  change (∑ z, star (if z=e x then (1:ℂ) else 0)*(if z=e y then 1 else 0))=_
  rw [Finset.sum_eq_single (e x)]
  · simp only [ite_true,star_one,one_mul,Matrix.one_apply,he.eq_iff]
  · intro z _ h
    simp [h]
  · simp

end QMA1D
