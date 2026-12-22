import QMA1D.CslibXYZSlotEffect

/-! Exact correspondence between the coherent selector's labels and
the grid used by the XYZ acceptance effect. -/

namespace QMA1D.PromiseStatement

open Matrix Finset Turing.MultiTapeTM

/-- The two signed labels of a term occupy adjacent wires. The constant
term has no label because the normalized input has zero scalar. -/
def xyzTermLabel {n : ℕ} (l : ℕ) (t : XYZPauliTerm n) (neg : Bool) : Option ℕ :=
  match t with
  | .inl _ => none
  | .inr (.inl (i,a)) => some (2*(3*i.val+(axisNumber a).val)+neg.toNat)
  | .inr (.inr (i,a)) => some (2*(3*l+3*i.val+(axisNumber a).val)+neg.toNat)

theorem xyzPauliTermIndex_scalar (n : ℕ) :
    (xyzPauliTermIndex n (.inl ())).val=0 := rfl

theorem xyzPauliTermIndex_bond {n : ℕ} (i : Fin (n-1)) (a : PauliAxis) :
    (xyzPauliTermIndex n (.inr (.inl (i,a)))).val=1+3*i.val+(axisNumber a).val := by
  cases a
  · change 1+(0+3*i.val)=1+3*i.val+0; omega
  · change 1+(1+3*i.val)=1+3*i.val+1; omega
  · change 1+(2+3*i.val)=1+3*i.val+2; omega

theorem xyzPauliTermIndex_field {n : ℕ} (i : Fin n) (a : PauliAxis) :
    (xyzPauliTermIndex n (.inr (.inr (i,a)))).val=1+3*(n-1)+3*i.val+(axisNumber a).val := by
  cases a
  · change 1+((n-1)*3+(0+3*i.val))=1+3*(n-1)+3*i.val+0; omega
  · change 1+((n-1)*3+(1+3*i.val))=1+3*(n-1)+3*i.val+1; omega
  · change 1+((n-1)*3+(2+3*i.val))=1+3*(n-1)+3*i.val+2; omega

theorem DyadicXYZChain.coefficientList_atTerm {n : ℕ} (D : DyadicXYZChain n)
    (t : XYZPauliTerm n) :
    D.coefficientList.getD (xyzPauliTermIndex n t).val 0=D.coefficient t := by
  have ht := (xyzPauliTermIndex n t).isLt
  have h : (xyzPauliTermIndex n t).val<D.coefficientList.length := by
    simpa only [DyadicXYZChain.coefficientList,List.length_ofFn] using ht
  rw [List.getD_eq_getElem _ _ h]
  simp [DyadicXYZChain.coefficientList]

theorem DyadicXYZChain.measurementTerm_atTerm {n : ℕ} (D : DyadicXYZChain n)
    (t : XYZPauliTerm n) :
    D.measurementTerm (Fin.cast (List.length_ofFn).symm (xyzPauliTermIndex n t)) =
      pauliWord (xyzTermWord t) := by
  change pauliWord (xyzTermWord ((xyzPauliTermIndex n).symm (xyzPauliTermIndex n t))) = _
  rw [(xyzPauliTermIndex n).symm_apply_apply]

/-- Selection by integer grid values, with the same indexing and cutoff
as the matrix used in the amplification bound. -/
def xyzGridChoice {n : ℕ} (D : DyadicXYZChain n) (slot u : ℕ) : Option (XYZPauliTerm n × Bool) :=
  if h : slot<xyzPauliTermCount n then
    let t := (xyzPauliTermIndex n).symm ⟨slot,h⟩
    let c := D.coefficient t
    if u<c.natAbs then some (t,decide (c<0)) else none
  else none

theorem xyzGridChoice_eq_some {n : ℕ} (D : DyadicXYZChain n) (slot u : ℕ)
    (t : XYZPauliTerm n) (neg : Bool) :
    xyzGridChoice D slot u=some (t,neg) ↔
      (xyzPauliTermIndex n t).val=slot ∧ u<(D.coefficient t).natAbs ∧ neg=decide (D.coefficient t<0) := by
  unfold xyzGridChoice
  split
  next h =>
    dsimp only
    split
    next hc =>
      simp only [Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl⟩
        exact ⟨congrArg Fin.val ((xyzPauliTermIndex n).apply_symm_apply _),hc,rfl⟩
      · rintro ⟨he,hc',rfl⟩
        have hI : xyzPauliTermIndex n t=(⟨slot,h⟩ : Fin (xyzPauliTermCount n)) := Fin.ext he
        rw [← hI,(xyzPauliTermIndex n).symm_apply_apply]
        exact ⟨rfl,rfl⟩
    next hc =>
      simp only [reduceCtorEq,false_iff]
      rintro ⟨he,hc',_⟩
      have hI : xyzPauliTermIndex n t=(⟨slot,h⟩ : Fin (xyzPauliTermCount n)) := Fin.ext he
      rw [← hI,(xyzPauliTermIndex n).symm_apply_apply] at hc
      exact hc hc'
  next h =>
    simp only [reduceCtorEq,false_iff]
    rintro ⟨he,_,_⟩
    exact h (he ▸ (xyzPauliTermIndex n t).isLt)

private theorem selectorSide_grid (l u : ℕ) (z : ℤ) (c : ℚ)
    (hc : c=(z : ℚ)/(2 : ℚ)^l) (neg : Bool) :
    selectorSide neg c ((u : ℚ)/(2 : ℚ)^l)=true ↔
      u<z.natAbs ∧ neg=decide (z<0) := by
  have hp : (0 : ℚ)<2^l := by positivity
  subst c
  cases neg
  · simp only [selectorSide,Bool.false_eq_true,ite_false,decide_eq_true_eq,div_lt_div_iff_of_pos_right hp]
    have hcast : ((u : ℚ)<(z : ℚ)) ↔ (u : ℤ)<z := by exact_mod_cast Iff.rfl
    rw [hcast]
    by_cases hz : 0≤z
    · have he : (z.natAbs : ℤ)=z := by omega
      simp only [Int.not_lt.mpr hz,decide_false,and_true]
      omega
    · have hlt : z<0 := lt_of_not_ge hz
      simp [hlt]
      omega
  · simp only [selectorSide,ite_true,← neg_div,decide_eq_true_eq,div_lt_div_iff_of_pos_right hp]
    have hcast : ((u : ℚ) < -(z : ℚ)) ↔ (u : ℤ) < -z := by exact_mod_cast Iff.rfl
    rw [hcast]
    by_cases hz : z<0
    · have he : (z.natAbs : ℤ) = -z := by omega
      simp only [hz,decide_true,and_true]
      omega
    · have hNon : 0≤z := Int.le_of_not_gt hz
      have hLt : ¬(u : ℤ) < -z := by omega
      simp [hz,hLt]

private theorem mesh_coefficient_rat {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) (t : XYZPauliTerm n) :
    let l := (encOpenXYZBits x).length
    let value : XYZPauliTerm n → ℚ := fun t => match t with
      | .inl _ => H.scalar
      | .inr (.inl (i,a)) => H.exchange i a
      | .inr (.inr (i,a)) => H.field i a
    value t = ((H.onMesh l).coefficient t : ℚ)/(2 : ℚ)^l := by
  intro l value
  have hR := h.onMesh_of_tape_le (openXYZTape_le_bits x)
  have he (t : XYZPauliTerm n) : (value t : ℝ)=xyzTermCoefficient H.interpret t := by
    rcases t with _|_|_ <;> rfl
  have hD (t : XYZPauliTerm n) : ((H.onMesh l).coefficient t : ℝ)/(2 : ℝ)^l =
      xyzTermCoefficient (H.onMesh l).toXYZ t := by
    rcases t with _|_|_ <;> rfl
  have hr : (value t : ℝ)=((H.onMesh l).coefficient t : ℝ)/(2 : ℝ)^l := by
    rw [he,hD,hR]
  exact_mod_cast hr

theorem xyzGridChoice_nonscalar {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) {slot u : ℕ} {neg : Bool} :
    xyzGridChoice (H.onMesh (encOpenXYZBits x).length) slot u ≠ some (.inl (),neg) := by
  intro he
  have hc := (xyzGridChoice_eq_some _ _ _ _ _).mp he
  have hs : (H.onMesh (encOpenXYZBits x).length).scalar=0 := by
    have hz := mesh_coefficient_rat h (.inl ())
    dsimp only [DyadicXYZChain.coefficient] at hz
    obtain ⟨_,_,_,hS,_,_,_,_⟩ := h
    have hSq : H.scalar=0 := hS
    change H.scalar=(((H.onMesh (encOpenXYZBits x).length).scalar : ℤ) : ℚ) /
      (2 : ℚ)^(encOpenXYZBits x).length at hz
    rw [hSq,eq_comm,div_eq_zero_iff] at hz
    exact_mod_cast hz.resolve_right (by positivity)
  have hu := hc.2.1
  change u<(H.onMesh (encOpenXYZBits x).length).scalar.natAbs at hu
  simp [hs] at hu

/-- Every active label is in the image of the physical term layout. -/
theorem xyzTermLabel_exists_of_row {n l : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (hn : 0<n) (hl : n≤l) {slot j : ℕ} {u : ℚ}
    (h : selectorRow l (xyzValues H a b) slot u j=true) :
    ∃ t : XYZPauliTerm n, ∃ neg : Bool, xyzTermLabel l t neg=some j := by
  let k := j/2
  let neg := j%2 != 0
  have hParity : 2*k+neg.toNat=j := by
    unfold neg k
    by_cases hJ : j%2=0
    · simp [hJ]
      omega
    · have hJ' : j%2=1 := by omega
      simp [hJ']
      omega
  have hSites : (xyzValues H a b).length/6=n := by rw [xyzValues_length H hn]; omega
  have hAddress {d : ℕ} (v : ℕ) (hv : v<3*d) :
      ∃ i : Fin d, ∃ p : PauliAxis, 3*i.val+(axisNumber p).val=v := by
    let i : Fin d := ⟨v/3,by omega⟩
    have hm : v%3<3 := Nat.mod_lt _ (by decide)
    by_cases h0 : v%3=0
    · exact ⟨i,.X,by dsimp [i,axisNumber]; omega⟩
    by_cases h1 : v%3=1
    · exact ⟨i,.Y,by dsimp [i,axisNumber]; omega⟩
    · exact ⟨i,.Z,by dsimp [i,axisNumber]; omega⟩
  by_cases hk : j/2<3*l
  · have hv : k<3*(n-1) := by
      unfold selectorRow at h
      simpa only [hk,hSites,ite_true,Bool.and_eq_true_iff,decide_eq_true_eq] using
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    obtain ⟨i,p,hP⟩ := hAddress k hv
    refine ⟨.inr (.inl (i,p)),neg,?_⟩
    simp [xyzTermLabel,hP,hParity]
  · have hv : k-3*l<3*n := by
      have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
      simpa only [hk,hSites,ite_false,decide_eq_true_eq] using hh
    obtain ⟨i,p,hP⟩ := hAddress (k-3*l) hv
    have hSum : 3*l+3*i.val+(axisNumber p).val=k := by omega
    refine ⟨.inr (.inr (i,p)),neg,?_⟩
    simp [xyzTermLabel,hSum,hParity]

/-- The chosen integer grid cell and the corresponding emitted physical flag
are equivalent on the binary tape of any valid instance. -/
theorem selectorRow_grid_iff {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) (slot u j : ℕ) :
    let l := (encOpenXYZBits x).length
    selectorRow l (xyzValues H a b) slot ((u : ℚ)/(2 : ℚ)^l) j=true ↔
      ∃ t : XYZPauliTerm n, ∃ neg : Bool, xyzTermLabel l t neg=some j ∧
        xyzGridChoice (H.onMesh l) slot u=some (t,neg) := by
  dsimp only
  let l := (encOpenXYZBits x).length
  have hFlag (t : XYZPauliTerm n) (neg : Bool) (hj : xyzTermLabel l t neg=some j) :
      selectorRow l (xyzValues H a b) slot ((u : ℚ)/(2 : ℚ)^l) j=true ↔
        xyzGridChoice (H.onMesh l) slot u=some (t,neg) := by
    rw [xyzGridChoice_eq_some]
    rcases t with _|⟨i,p⟩|⟨i,p⟩
    · simp [xyzTermLabel] at hj
    · have hj' : 2*(3*i.val+(axisNumber p).val)+neg.toNat=j := Option.some.inj hj
      rw [← hj',selectorRow_bond H h.1 h.sites_le_bits,xyzPauliTermIndex_bond]
      simp only [Bool.and_eq_true_iff,beq_iff_eq]
      rw [selectorSide_grid _ _ _ _
        (mesh_coefficient_rat h (.inr (.inl (i,p)))) neg]
      constructor
      · rintro ⟨hSlot,hU,hNeg⟩
        exact ⟨by omega,hU,hNeg⟩
      · rintro ⟨hSlot,hU,hNeg⟩
        exact ⟨by omega,hU,hNeg⟩
    · have hj' : 2*(3*l+3*i.val+(axisNumber p).val)+neg.toNat=j := Option.some.inj hj
      have hj'' : 2*(3*l+(3*i.val+(axisNumber p).val))+neg.toNat=j := by omega
      rw [← hj'',selectorRow_field H h.1 h.sites_le_bits,xyzPauliTermIndex_field]
      simp only [Bool.and_eq_true_iff,beq_iff_eq]
      rw [selectorSide_grid _ _ _ _
        (mesh_coefficient_rat h (.inr (.inr (i,p)))) neg]
      constructor
      · rintro ⟨hSlot,hU,hNeg⟩
        exact ⟨by omega,hU,hNeg⟩
      · rintro ⟨hSlot,hU,hNeg⟩
        exact ⟨by omega,hU,hNeg⟩
  constructor
  · intro hs
    obtain ⟨t,neg,ht⟩ := xyzTermLabel_exists_of_row h.1 h.sites_le_bits hs
    exact ⟨t,neg,ht,(hFlag t neg ht).mp hs⟩
  · rintro ⟨t,neg,ht,hG⟩
    exact (hFlag t neg ht).mpr hG

/-- Split the selector coins into the slot and the uniform fractional grid. -/
def xyzCoinPair (q p : ℕ) :
    (Fin (q+p) → Bool) ≃ (Fin q → Bool) × (Fin p → Bool) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    (Equiv.sumArrowEquivProdArrow ..)

/-- Numerical values of the two independently sampled coordinates. -/
def xyzCoinGrid (q p : ℕ) :
    (Fin (q+p) → Bool) ≃ Fin (2^q) × Fin (2^p) :=
  (xyzCoinPair q p).trans (Equiv.prodCongr (Cslib.BitString.equivFin q) (Cslib.BitString.equivFin p))

theorem xyzCoinPair_words {q p : ℕ} (r : Fin (q+p) → Bool) :
    List.ofFn (xyzCoinPair q p r).1++List.ofFn (xyzCoinPair q p r).2=List.ofFn r := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  by_cases h : j<q
  · rw [List.getElem_append_left (by simpa using h),List.getElem_ofFn,List.getElem_ofFn]
    rfl
  · rw [List.getElem_append_right (by simpa using Nat.le_of_not_gt h),
        List.getElem_ofFn,List.getElem_ofFn]
    have hj0 : j<q+p := by simpa using hj'
    change r (finSumFinEquiv (Sum.inr _))=r ⟨j,hj0⟩
    congr 1
    apply Fin.ext
    change q+(j-(List.ofFn (xyzCoinPair q p r).1).length)=j
    rw [List.length_ofFn]
    omega

/-- Single grid-point effect in the normalized chain. -/
noncomputable def xyzGridPointEffect {n : ℕ} (D : DyadicXYZChain n) (slot u : ℕ) :
    Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ :=
  match xyzGridChoice D slot u with
  | none => ((1/2 : ℝ) : ℂ) • 1
  | some (t,neg) => signedPauliTest (if neg then -1 else 1) (pauliWord (xyzTermWord t))

theorem xyzRuntimeEffect_eq_grid {n : ℕ} (D : DyadicXYZChain n) (q : ℕ) :
    xyzRuntimeEffect D q = ((2^(q+D.exponent) : ℕ) : ℂ)⁻¹ •
      ∑ r : Fin (q+D.exponent) → Bool,
        xyzGridPointEffect D (xyzCoinGrid q D.exponent r).1.val (xyzCoinGrid q D.exponent r).2.val := by
  classical
  unfold xyzRuntimeEffect
  dsimp only [xyzSlotEffect]
  apply congrArg (fun A : Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ =>
    ((2 ^ (q + D.exponent) : ℕ) : ℂ)⁻¹ • A)
  let F (z : Fin (2^q) × Fin (2^D.exponent)) : Matrix (SpinConfig 2 n) (SpinConfig 2 n) ℂ :=
    if h : z.1.val<(D.coefficientList.map Int.natAbs).length then
      if z.2.val<(D.coefficientList.map Int.natAbs)[z.1.val] then
        let i : Fin D.coefficientList.length := Fin.cast (List.length_map Int.natAbs) ⟨z.1.val,h⟩
        signedPauliTest (if D.coefficientList[i.val]<0 then -1 else 1) (D.measurementTerm i)
      else ((1/2 : ℝ) : ℂ) • 1
    else ((1/2 : ℝ) : ℂ) • 1
  change (∑ j, ∑ u, F (j,u)) = _
  rw [← Fintype.sum_prod_type F]
  symm
  apply Fintype.sum_equiv (xyzCoinGrid q D.exponent)
  intro r
  let j := (xyzCoinGrid q D.exponent r).1
  let u := (xyzCoinGrid q D.exponent r).2
  change xyzGridPointEffect D j.val u.val = F (j,u)
  unfold xyzGridPointEffect xyzGridChoice F
  dsimp only
  by_cases h : j.val<xyzPauliTermCount n
  · rw [dif_pos h]
    let t := (xyzPauliTermIndex n).symm ⟨j.val,h⟩
    have hz : j.val<(D.coefficientList.map Int.natAbs).length := by
      simpa [DyadicXYZChain.coefficientList] using h
    rw [dif_pos hz]
    have hV : D.coefficientList[j.val]'(by simpa [DyadicXYZChain.coefficientList] using h)=D.coefficient t := by
      simp only [DyadicXYZChain.coefficientList,List.getElem_ofFn]
      rfl
    simp only [List.getElem_map,hV]
    by_cases hc : u.val<(D.coefficient t).natAbs
    · have hc' : u.val<(D.coefficient ((xyzPauliTermIndex n).symm ⟨j.val,h⟩)).natAbs := hc
      simp only [hc,hc',ite_true,decide_eq_true_eq]
      change signedPauliTest (if D.coefficient t<0 then -1 else 1) (pauliWord (xyzTermWord t)) =
        signedPauliTest (if D.coefficientList[j.val]'(by simpa [DyadicXYZChain.coefficientList] using h) <0
          then -1 else 1) (pauliWord (xyzTermWord t))
      rw [hV]
    · simp [t,hc]
  · have hz : ¬j.val<(D.coefficientList.map Int.natAbs).length := by
      simpa [DyadicXYZChain.coefficientList] using h
    rw [dif_neg h,dif_neg hz]


end QMA1D.PromiseStatement
