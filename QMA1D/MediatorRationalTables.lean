import QMA1D.AuxRationalLadder
import QMA1D.MediatorTableBounds
import QMA1D.RationalCentralReadout

/-! Exact rational lookup synthesis for the physical mediator. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def centralWeightNat (D : ℕ) (j : Fin D) : ℕ :=
  if j.val=0 ∨ j.val+1=D then 1 else (4*D+j.val+1)^2

theorem centralWeightNat_exact (D : ℕ) (j : Fin D) :
    (centralWeightNat D j : ℝ)=centralWeight D j := by
  by_cases h : j.val=0 ∨ j.val+1=D <;> simp [centralWeightNat,centralWeight,h]

private def centralWeightNatList (D : ℕ) : List ℕ := List.ofFn (centralWeightNat D)

private theorem centralWeightNatList_exact (D : ℕ) :
    (centralWeightNatList D).map (fun q : ℕ => (q : ℝ))=List.ofFn (centralWeight D) := by
  rw [centralWeightNatList,List.map_ofFn]
  exact congrArg List.ofFn (funext (centralWeightNat_exact D))

def centralLadderSquareRat (D : ℕ) (i : Fin D) : ℚ :=
  let w := centralWeightNatList D
  let e := elementarySymmetricNat D w
  let b := elementarySymmetricNat D w.tail
  (b i.castSucc : ℚ)^2 / ((e i.castSucc : ℚ)*(e i.succ : ℚ))

theorem centralLadderSquareRat_exact (D : ℕ) (i : Fin D) :
    (centralLadderSquareRat D i : ℝ)=Complex.normSq (centralLadder D i.val) := by
  let w := List.ofFn (centralWeight D)
  have he (k : Fin (D+1)) :
      (elementarySymmetricNat D (centralWeightNatList D) k : ℝ)=listElemSymm w k.val := by
    rw [elementarySymmetricNat_exact,centralWeightNatList_exact]
  have hb (k : Fin (D+1)) :
      (elementarySymmetricNat D (centralWeightNatList D).tail k : ℝ)=listElemSymm w.tail k.val := by
    rw [elementarySymmetricNat_exact,List.map_tail,centralWeightNatList_exact]
  have hw : ∀ a∈w, 0<a := by
    intro a ha
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ha
    exact centralWeight_pos D j
  have hPos (k : Fin (D+1)) : 0≤listElemSymm w k.val := listElemSymm_nonneg _ hw _
  simp only [centralLadderSquareRat,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_natCast,he,hb]
  rw [centralLadder,Complex.normSq_ofReal,← pow_two,div_pow]
  have hh : 0≤listElemSymm w i.val * listElemSymm w (i.val+1 : ℤ) := by
    exact mul_nonneg (hPos i.castSucc) (by simpa only [Fin.val_succ,Nat.cast_add,Nat.cast_one] using hPos i.succ)
  simp only [Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  change listElemSymm w.tail i.val ^ 2 / (listElemSymm w i.val * listElemSymm w ((i.val : ℤ)+1)) =
    listElemSymm w.tail i.val ^ 2 / Real.sqrt (listElemSymm w i.val * listElemSymm w ((i.val : ℤ)+1))^2
  rw [Real.sq_sqrt hh]

def centralProductRat (D k : ℕ) : ℚ :=
  ∏ r : Fin D, if r.val<k then centralLadderSquareRat D r else 1

theorem centralProductRat_exact (D k : ℕ) (hk : k≤D) :
    (centralProductRat D k : ℝ)=centralProduct (centralLadder D) k := by
  rw [centralProductRat,Rat.cast_prod,centralProduct]
  have h (r : Fin D) :
      ((if r.val<k then centralLadderSquareRat D r else 1 : ℚ) : ℝ) =
        if r.val<k then Complex.normSq (centralLadder D r.val) else 1 := by
    by_cases hr : r.val<k <;> simp [hr,centralLadderSquareRat_exact]
  simp_rw [h]
  rw [← Finset.prod_filter,← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_bij (fun i hi => (⟨i.val,(Finset.mem_filter.mp hi).2⟩ : Fin k))
  · intro i hi
    exact Finset.mem_univ _
  · intro i _ j _ he
    exact Fin.ext (congrArg (fun z : Fin k => z.val) he)
  · intro j _
    exact ⟨⟨j.val,j.isLt.trans_le hk⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩,Fin.ext rfl⟩
  · intro i hi
    rfl

def centralPartitionRat (D : ℕ) (x : ℚ) : ℚ :=
  ∑ r : Fin (D+1), x^r.val/centralProductRat D r.val

theorem centralPartitionRat_exact (D : ℕ) (x : ℚ) :
    (centralPartitionRat D x : ℝ)=centralPartition D (centralLadder D) x := by
  rw [centralPartitionRat,Rat.cast_sum,centralPartition]
  apply Finset.sum_congr rfl
  intro r _
  rw [Rat.cast_div,Rat.cast_pow,centralProductRat_exact D r.val (Nat.le_of_lt_succ r.isLt)]

private def auxInitWeightsNat : List ℕ := (List.range 62).map (fun j => (j+1)^2)

private theorem auxInitWeightsNat_exact :
    auxInitWeightsNat.map (fun q : ℕ => (q : ℝ))=auxInitWeights := by
  simp [auxInitWeightsNat,auxInitWeights,List.map_map,Function.comp_def]

def auxFarProbRat (k : Fin 64) : ℚ :=
  let e := elementarySymmetricNat 63 auxInitWeightsNat
  let u := (63 : ℚ)^2 * (e ⟨k.val-1,by have := k.isLt; omega⟩ : ℚ)
  if k.val=0 then 0 else u/((e k : ℚ)+u)

theorem auxFarProbRat_exact (k : Fin 64) : (auxFarProbRat k : ℝ)=auxFarProb k := by
  rw [auxFarProbRat,auxFarProb,farProbList]
  split_ifs with h
  · rfl
  · have hShift : ((k.val-1 : ℕ) : ℤ)=(k.val : ℤ)-1 := by omega
    simp only [Rat.cast_div,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,Rat.cast_natCast,
      elementarySymmetricNat_exact,auxInitWeightsNat_exact,hShift]

def mediatorRatioRat (r : Fin medD) : ℚ :=
  let e := elementarySymmetricNat medD (centralWeightNatList medD)
  ((-1 : ℚ)^r.val*(e r.castSucc : ℚ))/((-1 : ℚ)^medD*(e (Fin.last medD) : ℚ))

theorem mediatorRatioRat_exact (r : Fin medD) : (mediatorRatioRat r : ℝ)=mediatorRatio r := by
  simp only [mediatorRatioRat,mediatorRatio,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_neg,
    Rat.cast_one,Rat.cast_natCast,elementarySymmetricNat_exact,centralWeightNatList_exact,
    Fin.val_castSucc,Fin.val_last]

def mediatorAddressRat (beta : ℚ) (j : Fin medD) : ℚ :=
  let p := (finProdFinEquiv (m := 64) (n := 64)).symm j
  (3-2*auxFarProbRat p.1)^2 + beta^2*(3-2*auxFarProbRat p.2)^2

theorem mediatorAddressRat_exact (beta : ℚ) (hb : (beta : ℝ)=betaSep) (j : Fin medD) :
    (mediatorAddressRat beta j : ℝ)=mediatorAddress j := by
  simp [mediatorAddressRat,mediatorAddress,sectorAddr,addrA,auxFarProbRat_exact,hb]

def mediatorReadoutCorrectionRat (r : Fin medD) : ℚ :=
  mediatorRatioRat r * centralProductRat medD r.val / centralProductRat medD medD

def mediatorTableRat (beta τ : ℚ) (g : Fin medD → ℚ) : Fin medD → ℚ :=
  let a := mediatorAddressRat beta
  rationalReadoutCorrection a mediatorReadoutCorrectionRat
    (fun j => centralPartitionRat medD (τ^2*a j)) g (τ^2)

attribute [local irreducible] mediatorAddress mediatorRatio centralLadder centralPartition centralReadoutRadius
  centralProduct mediatorDrive rationalReadoutCorrection

private theorem realCentralReadout_cast_solution {D : ℕ} (hD : 0<D) (f : ℕ → ℂ)
    (r₀ : Fin D → ℝ) (drive : Fin D → ℂ) (a c z g : Fin D → ℚ) (h : ℚ)
    (addr : Fin D → ℝ) (ha : ∀ j, (a j : ℝ)=addr j) (hAddr : Function.Injective a)
    (hc : ∀ r, (c r : ℝ)=r₀ r*centralProduct f r.val/centralProduct f D)
    (hz : ∀ j, (z j : ℝ)=centralPartition D f ((h : ℝ)*(a j : ℝ)))
    (hf : ∀ n<D, f n≠0) (hNZ : (h : ℝ)≠0) (hh : 0≤h)
    (haBound : ∀ j, 0≤(a j : ℝ) ∧ (a j : ℝ)≤18)
    (hBound : (h : ℝ)≤centralReadoutRadius (fun i => (a i : ℝ)) (fun i => (c i : ℝ)) 18)
    (hDrive : ∀ j, Complex.normSq (drive j)=(h : ℝ)*addr j) :
    centralExpectedTable f r₀ drive (h : ℝ) (fun r => (rationalReadoutCorrection a c z g h r : ℝ)) =
      fun j => (g j : ℝ) := by
  let u := rationalReadoutCorrection a c z g h
  let M := rationalCentralReadout a c z h
  let c' (r : Fin D) := r₀ r*centralProduct f r.val/centralProduct f D
  have hSol : M.mulVec u=g := rationalCentralReadout_solves_of_bounded hD f a c z g h
    (by norm_num : (0 : ℝ)≤18) hAddr haBound hz hh hBound
  have hMat : M.map (Rat.castHom ℝ)=centralReadout f addr c' (h : ℝ) := by
    ext j r : 1
    change ((rationalCentralReadout a c z h j r : ℚ) : ℝ)=_
    unfold rationalCentralReadout centralReadout
    simp only [Matrix.of_apply,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,ha,hc,hz,c']
  have hReal := congrArg (fun v : Fin D → ℚ => (Rat.castHom ℝ) ∘ v) hSol
  have hMap : (Rat.castHom ℝ) ∘ (M.mulVec u)=
      (M.map (Rat.castHom ℝ)).mulVec ((Rat.castHom ℝ) ∘ u) :=
    funext (RingHom.map_mulVec (Rat.castHom ℝ) M u)
  change (Rat.castHom ℝ) ∘ (M.mulVec u)=_ at hReal
  rw [hMap,hMat] at hReal
  have hEq : centralExpectedTable f r₀ drive (h : ℝ) (fun r => (u r : ℝ)) =
      (centralReadout f addr c' (h : ℝ)).mulVec (fun r => (u r : ℝ)) := by
    funext j
    unfold centralExpectedTable Matrix.mulVec dotProduct
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [centralReadout_entry f hf hNZ addr r₀ j r _ (hDrive j)]
  rw [show (fun r => (rationalReadoutCorrection a c z g h r : ℝ))=(fun r => (u r : ℝ)) from rfl,hEq]
  exact hReal

set_option maxRecDepth 8192 in
theorem mediatorTableRat_solves (beta τ : ℚ) (hb : (beta : ℝ)=betaSep)
    (hτ : 0<τ) (hSmall : (τ : ℝ)^2≤mediatorReadoutRadius) (g : Fin medD → ℚ) :
    centralExpectedTable (centralLadder medD) mediatorRatio (mediatorDrive (τ : ℝ)) ((τ : ℝ)^2)
      (fun r => (mediatorTableRat beta τ g r : ℝ)) = fun j => (g j : ℝ) := by
  let a := mediatorAddressRat beta
  let c := mediatorReadoutCorrectionRat
  let z (j : Fin medD) := centralPartitionRat medD (τ^2*a j)
  let h := τ^2
  have ha (j : Fin medD) : (a j : ℝ)=mediatorAddress j := mediatorAddressRat_exact beta hb j
  have hAddr : Function.Injective a := fun i j he =>
    (sectorAddr_injective.comp finProdFinEquiv.symm.injective) (by
      have hEq : mediatorAddress i=mediatorAddress j := by rw [← ha i,← ha j,he]
      unfold mediatorAddress at hEq
      exact hEq)
  have haBound (j : Fin medD) : 0≤(a j : ℝ) ∧ (a j : ℝ)≤18 := by
    rw [ha,← show Complex.normSq (mediatorDrive 1 j)=mediatorAddress j by simpa using mediatorDrive_normSq 1 j]
    exact ⟨Complex.normSq_nonneg _,by simpa using mediatorDrive_normSq_le 1 j⟩
  have hc (r : Fin medD) :
      (c r : ℝ)=mediatorRatio r*centralProduct (centralLadder medD) r.val/centralProduct (centralLadder medD) medD := by
    simp only [c,mediatorReadoutCorrectionRat,Rat.cast_div,Rat.cast_mul,mediatorRatioRat_exact,
      centralProductRat_exact _ _ r.isLt.le,centralProductRat_exact _ _ le_rfl]
  have hz (j : Fin medD) : (z j : ℝ)=centralPartition medD (centralLadder medD) ((h : ℝ)*(a j : ℝ)) := by
    dsimp only [z,h]
    rw [centralPartitionRat_exact,Rat.cast_mul]
  have hBound : (h : ℝ)≤centralReadoutRadius (fun i => (a i : ℝ)) (fun i => (c i : ℝ)) 18 := by
    rw [funext ha,funext hc]
    change (h : ℝ)≤mediatorReadoutRadius
    simpa only [h,Rat.cast_pow] using hSmall
  have hCast : (h : ℝ)=(τ : ℝ)^2 := Rat.cast_pow τ 2
  have hNZ : (h : ℝ)≠0 := by rw [hCast]; exact pow_ne_zero _ (Rat.cast_ne_zero.mpr hτ.ne')
  rw [← hCast]
  unfold mediatorTableRat
  exact realCentralReadout_cast_solution (by decide : 0<medD) (centralLadder medD) mediatorRatio
    (mediatorDrive (τ : ℝ)) a c z g h mediatorAddress ha hAddr hc hz
    (fun _ hr => centralLadder_ne_zero hr) hNZ (sq_nonneg τ) haBound hBound
    (fun j => by rw [hCast,mediatorDrive_normSq])

end QMA1D
