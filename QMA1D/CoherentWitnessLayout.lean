import QMA1D.CoherentXYZVerifier

/-! The coherent verifier's input map places the witness on identified wires and initializes
every ancillary wire to zero. -/

namespace QMA1D

open Matrix

def dyadicVerifierWitnessBasis {n : ℕ} (H : DyadicXYZChain n) (m T : ℕ) (x : Fin m → SpinConfig 2 n) :
    Fin (coherentVerifierWidth m T (trialOutput H.coefficientList n)) → Bool :=
  let z := H.coefficientList
  let out := trialOutput z n
  let E := repeatedRegisterEquiv (trialWidth z n) m
  (coherentVerifierSplit m T out).symm (E.symm (fun i => trialBasisRow z (fun _ => false) (x i) false),fun _ => false)

def dyadicVerifierWitnessWire {n : ℕ} (H : DyadicXYZChain n) (m T : ℕ) (i : Fin m) (j : Fin n) :
    Fin (coherentVerifierWidth m T (trialOutput H.coefficientList n)) :=
  let z := H.coefficientList
  let out := trialOutput z n
  coherentVerifierLayout m T out (Fin.castAdd (coherentVerifierTail m T out)
    (repeatedRegisterAddress (trialWidth z n) m i (trialData z j)))

theorem dyadicVerifierWitnessBasis_at {n : ℕ} (H : DyadicXYZChain n) (m T : ℕ) (x : Fin m → SpinConfig 2 n)
    (i : Fin m) (j : Fin n) :
    dyadicVerifierWitnessBasis H m T x (dyadicVerifierWitnessWire H m T i j)=finTwoEquiv (x i j) := by
  let z := H.coefficientList
  let out := trialOutput z n
  let E := repeatedRegisterEquiv (trialWidth z n) m
  let v : Fin m → Fin (trialWidth z n) → Bool := fun i => trialBasisRow z (fun _ => false) (x i) false
  change Fin.addCases (motive := fun _ => Bool) (E.symm v) _ ((coherentVerifierLayout m T out).symm
    ((coherentVerifierLayout m T out) (Fin.castAdd _ (repeatedRegisterAddress (trialWidth z n) m i (trialData z j)))))=_
  rw [Equiv.symm_apply_apply,Fin.addCases_left]
  refine (repeatedRegisterEquiv_at (trialWidth z n) m (E.symm v) i (trialData z j)).symm.trans ?_
  have h : repeatedRegisterEquiv (trialWidth z n) m (E.symm v)=v := E.apply_symm_apply _
  rw [h,show v i (trialData z j)=_ from trialBasisRow_data z _ _ _ _]

private theorem repeatedRegisterAddress_value (w m : ℕ) (i : Fin m) (j : Fin w) :
    (repeatedRegisterAddress w m i j).val=i.val*w+j.val := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases ?_ (fun u => ?_) i
    · simp [repeatedRegisterAddress]
    · simp only [repeatedRegisterAddress,Fin.cases_succ,Fin.val_natAdd,Fin.val_succ,ih,Nat.add_mul,one_mul]
      omega

private theorem repeatedRegisterAddress_surj (w m : ℕ) (k : Fin (repeatedRegisterWidth w m)) :
    ∃ (i : Fin m) (j : Fin w), repeatedRegisterAddress w m i j=k := by
  have hw : 0<w := by
    have h : k.val<m*w := repeatedRegisterWidth_eq w m ▸ k.isLt
    exact Nat.pos_of_ne_zero (fun he => by simp [he] at h)
  let i : Fin m := ⟨k.val/w,(Nat.div_lt_iff_lt_mul hw).mpr (repeatedRegisterWidth_eq w m ▸ k.isLt)⟩
  let j : Fin w := ⟨k.val%w,Nat.mod_lt _ hw⟩
  refine ⟨i,j,Fin.ext ?_⟩
  rw [repeatedRegisterAddress_value]
  simpa only [i,j,Nat.mul_comm] using Nat.div_add_mod k.val w

theorem dyadicVerifierWitnessBasis_ancilla {n : ℕ} (H : DyadicXYZChain n) (m T : ℕ) (x : Fin m → SpinConfig 2 n)
    (k : Fin (coherentVerifierWidth m T (trialOutput H.coefficientList n)))
    (hk : ∀ i j, k≠dyadicVerifierWitnessWire H m T i j) :
    dyadicVerifierWitnessBasis H m T x k=false := by
  let z := H.coefficientList
  let out := trialOutput z n
  let E := repeatedRegisterEquiv (trialWidth z n) m
  let v : Fin m → Fin (trialWidth z n) → Bool := fun i => trialBasisRow z (fun _ => false) (x i) false
  let L := coherentVerifierLayout m T out
  let r := L.symm k
  have hL : L r=k := L.apply_symm_apply _
  change Fin.addCases (motive := fun _ => Bool) (E.symm v) (fun _ => false) r=false
  revert hL
  refine Fin.addCases ?_ (fun _ _ => Fin.addCases_right ..) r
  intro j hL
  rw [Fin.addCases_left]
  obtain ⟨i,j',hj⟩ := repeatedRegisterAddress_surj (trialWidth z n) m j
  have he : (E.symm v) j=v i j' := by
    rw [← hj]
    exact (repeatedRegisterEquiv_at (trialWidth z n) m (E.symm v) i j').symm.trans
      (congrArg (fun q : Fin m → Fin (trialWidth z n) → Bool => q i j') (E.apply_symm_apply v))
  rw [he]
  have hJ : ∀ q : Fin n, j'≠trialData z q := by
    intro q hq
    apply hk i q
    change k=L (Fin.castAdd _ (repeatedRegisterAddress (trialWidth z n) m i (trialData z q)))
    rw [← hq,hj]
    -- The wire is in the left register, at the address recovered above.
    exact hL.symm
  change trialBasisRow z (fun _ => false) (x i) false j'=false
  revert hJ
  refine Fin.addCases ?_ ?_ j'
  · intro j _
    simp [trialBasisRow,trialWireSplit,pairCircuitRegisterSplit]
  · intro r
    refine Fin.addCases ?_ ?_ r
    · intro q hJ
      exact (hJ q rfl).elim
    · intro q _
      have hq : q=0 := Subsingleton.elim _ _
      subst q
      exact trialBasisRow_out z _ _ _

theorem dyadicVerifierWitnessBasis_injective {n : ℕ} (H : DyadicXYZChain n) (m T : ℕ) :
    Function.Injective (dyadicVerifierWitnessBasis H m T) := by
  intro x y he
  funext i j
  apply finTwoEquiv.injective
  simpa only [dyadicVerifierWitnessBasis_at] using congrFun he (dyadicVerifierWitnessWire H m T i j)

theorem dyadicCoherentVerifierInput_column {n : ℕ} (H : DyadicXYZChain n) (m T : ℕ)
    (x : Fin m → SpinConfig 2 n) (y : Fin (coherentVerifierWidth m T (trialOutput H.coefficientList n)) → Bool) :
    dyadicCoherentVerifierInput H m T (Pi.single x 1) y =
      if y=dyadicVerifierWitnessBasis H m T x then 1 else 0 := by
  classical
  let z := H.coefficientList
  let out := trialOutput z n
  let E := repeatedRegisterEquiv (trialWidth z n) m
  let S := coherentVerifierSplit m T out
  let v : Fin m → Fin (trialWidth z n) → Bool := fun i => trialBasisRow z (fun _ => false) (x i) false
  let Y := S y
  let V := siteTensor (fun _ : Fin m => trialInputMatrix z n)
  have he : y=dyadicVerifierWitnessBasis H m T x ↔ E Y.1=v ∧ Y.2=(fun _ => false) := by
    change y=S.symm (E.symm v,fun _ => false) ↔ _
    rw [← S.apply_eq_iff_eq,Equiv.apply_symm_apply]
    change Y=(E.symm v,fun _ => false) ↔ _
    rw [Prod.ext_iff,E.apply_eq_iff_eq_symm_apply]
  have hV : V *ᵥ Pi.single x 1=fun u => V u x := by rw [Matrix.mulVec_single_one]; rfl
  change (if (∀ i, Y.2 i=false) then (V *ᵥ Pi.single x 1) (E Y.1) else 0)=_
  rw [hV]
  change (if (∀ i, Y.2 i=false) then siteTensor (fun _ : Fin m => trialInputMatrix z n) (E Y.1) x else 0)=_
  simp only [siteTensor_apply,trialInputMatrix,Matrix.of_apply,v,Fintype.prod_ite_zero,Finset.prod_const_one,he,
    ← funext_iff]
  split_ifs <;> simp_all [funext_iff]

end QMA1D
