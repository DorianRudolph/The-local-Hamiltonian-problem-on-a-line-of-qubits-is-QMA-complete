import QMA1D.CoherentRepeatVerifier

/-! Readout of the explicit repeated circuit equals the Born probability of the tensor threshold. -/

namespace QMA1D

open Matrix

private theorem repeatedCount_basis {w : ℕ} (m T : ℕ) (out : Fin w)
    (z : Fin (repeatedRegisterWidth w m) → Bool) (a : Fin (coherentVerifierTail m T out) → Bool) :
    let Z := (coherentVerifierSplit m T out).symm (z,a)
    let rows := repeatedRegisterEquiv w m z
    (((repeatedReadoutSlots m out).map (zeroExtendBitRegister Z)).map Bool.toNat).sum =
      ∑ i : Fin m, (rows i out).toNat := by
  intro Z rows
  simp only [repeatedReadoutSlots,List.map_ofFn,Function.comp_def,List.sum_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : (repeatedRegisterAddress w m i out).val<coherentVerifierWidth m T out :=
    (repeatedRegisterAddress w m i out).isLt.trans_le (repeatedRegisterWidth_le_counterWidth m T out)
  have he : zeroExtendBitRegister Z (repeatedRegisterAddress w m i out).val =
      z (repeatedRegisterAddress w m i out) := by
    let j := repeatedRegisterAddress w m i out
    have hJ : (coherentVerifierLayout m T out) (Fin.castAdd (coherentVerifierTail m T out) j)=⟨j.val,hi⟩ :=
      Fin.ext rfl
    change (if h : j.val<coherentVerifierWidth m T out then Z ⟨j.val,h⟩ else false)=_
    rw [dif_pos hi,← hJ]
    change Fin.addCases (motive := fun _ => Bool) z a
      ((coherentVerifierLayout m T out).symm ((coherentVerifierLayout m T out) (Fin.castAdd _ j)))=_
    rw [Equiv.symm_apply_apply,Fin.addCases_left]
  rw [he]
  exact congrArg Bool.toNat (repeatedRegisterEquiv_at w m z i out).symm

theorem coherentVerifier_probability {w : ℕ} (g : List (CircuitPairInstruction w)) (m T : ℕ) (out : Fin w)
    (x : (Fin (repeatedRegisterWidth w m) → Bool) → ℂ) :
    let U := siteTensor (fun _ : Fin m => pairCircuitMatrix g)
    let E := repeatedRegisterEquiv w m
    (∑ z, if z (coherentVerifierOutput m T out) then
      Complex.normSq (pairCircuitVector (coherentVerifierCircuit g m T out)
        (coherentVerifierExtend m T out x) z) else 0) =
      rayleigh (coherentRepeatedReadout (fun z => z out) m T)
        (U *ᵥ fun q => x (E.symm q)) := by
  intro U E
  rw [coherentVerifier_threshold]
  let S := coherentVerifierSplit m T out
  rw [← Fintype.sum_equiv S.symm _ _ (fun z => rfl),Fintype.sum_prod_type]
  have h (z : Fin (repeatedRegisterWidth w m) → Bool) (a : Fin (coherentVerifierTail m T out) → Bool) :
      coherentVerifierExtend m T out (pairCircuitVector (repeatedPairCircuit g m) x) (S.symm (z,a)) =
        if a=(fun _ => false) then pairCircuitVector (repeatedPairCircuit g m) x z else 0 := by
    simp only [coherentVerifierExtend,S,Equiv.apply_symm_apply,funext_iff]
  have hcount (z : Fin (repeatedRegisterWidth w m) → Bool) (a : Fin (coherentVerifierTail m T out) → Bool) :
      T≤(((repeatedReadoutSlots m out).map (zeroExtendBitRegister (S.symm (z,a)))).map Bool.toNat).sum ↔
        (T : ℝ)≤binarySuccessCount ((fun t : Fin w → Bool => t out) ∘ E z) := by
    have he := repeatedCount_basis m T out z a
    change (((repeatedReadoutSlots m out).map (zeroExtendBitRegister (S.symm (z,a)))).map Bool.toNat).sum = _ at he
    rw [he]
    have hb (i : Fin m) : binarySuccess (E z i out)=((E z i out).toNat : ℝ) := by cases E z i out <;> rfl
    simp only [binarySuccessCount,Function.comp_apply,hb,← Nat.cast_sum,Nat.cast_le]
    rfl
  simp only [h,hcount,apply_ite Complex.normSq,Complex.normSq_zero]
  have hs (z : Fin (repeatedRegisterWidth w m) → Bool) :
      (∑ a : Fin (coherentVerifierTail m T out) → Bool,
        if (T : ℝ)≤binarySuccessCount ((fun t : Fin w → Bool => t out) ∘ E z) then
          if a=(fun _ => false) then Complex.normSq (pairCircuitVector (repeatedPairCircuit g m) x z) else 0
        else 0) =
        if (T : ℝ)≤binarySuccessCount ((fun t : Fin w → Bool => t out) ∘ E z) then
          Complex.normSq (pairCircuitVector (repeatedPairCircuit g m) x z) else 0 := by
    classical
    split_ifs with hh
    · simp
    · simp
  simp only [hs]
  rw [← Fintype.sum_equiv E.symm _ _ (fun z => rfl)]
  have he (z : Fin m → Fin w → Bool) :
      pairCircuitVector (repeatedPairCircuit g m) x (E.symm z)=(U *ᵥ fun q => x (E.symm q)) z :=
    repeatedPairCircuit_vector g m x z
  simp only [Equiv.apply_symm_apply,he]
  let d (z : Fin m → Fin w → Bool) : ℝ :=
    if (T : ℝ)≤binarySuccessCount ((fun t : Fin w → Bool => t out) ∘ z) then 1 else 0
  have hD : coherentRepeatedReadout (fun z : Fin w → Bool => z out) m T =
      Matrix.diagonal (fun z => (d z : ℂ)) := by
    unfold coherentRepeatedReadout d
    simp only [apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  rw [hD]
  symm
  refine (rayleigh_diagonal_real d _).trans ?_
  simp only [d,ite_mul,one_mul,zero_mul]

theorem coherentVerifierExtend_norm {w : ℕ} (m T : ℕ) (out : Fin w)
    (x : (Fin (repeatedRegisterWidth w m) → Bool) → ℂ) :
    vecNormSq (coherentVerifierExtend m T out x)=vecNormSq x := by
  classical
  rw [vecNormSq_sum_normSq,vecNormSq_sum_normSq]
  let S := coherentVerifierSplit m T out
  rw [← Fintype.sum_equiv S.symm _ _ (fun z => rfl),Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  have h (a : Fin (coherentVerifierTail m T out) → Bool) :
      coherentVerifierExtend m T out x (S.symm (z,a)) =
        if a=(fun _ => false) then x z else 0 := by
    simp only [coherentVerifierExtend,S,Equiv.apply_symm_apply,funext_iff]
  simp only [h,apply_ite Complex.normSq,Complex.normSq_zero]
  simp

end QMA1D
