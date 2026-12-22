import QMA1D.MediatorRationalTables
import QMA1D.RationalAuxiliaryFields

/-! Exact rational coefficients for the site squares and mediator longitudinal controls. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def auxWeightRatNat (i : Fin 63) : ℕ := (i.val+1)^2

def siteSquareTargetRat (k : Fin 64) : ℚ :=
  if h : 0<k.val then auxSiteLadderSquares ⟨k.val-1,by omega⟩ else 0

def siteSquareFieldsRat : ℚ × (Fin 63 → ℚ) :=
  (siteSquareTargetRat 0,rationalAuxiliaryDistinctField auxWeightRatNat siteSquareTargetRat)

def mediatorOuterTargetRat (scale : ℚ) (k : Fin 64) : ℚ := (scale*(3-2*auxFarProbRat k))^2

def mediatorOuterFieldsRat (scale : ℚ) : ℚ × (Fin 63 → ℚ) :=
  (mediatorOuterTargetRat scale 0,rationalAuxiliaryDistinctField auxWeightRatNat (mediatorOuterTargetRat scale))

def mediatorBasisTargetRat (r : Fin medD) : Fin (medD+1) → ℚ :=
  Fin.lastCases (-mediatorRatioRat r) (fun k : Fin medD => if k=r then 1 else 0)

def mediatorBasisFieldsRat (r : Fin medD) : ℚ × (Fin medD → ℚ) :=
  (mediatorBasisTargetRat r 0,rationalAuxiliaryEndpointField (centralWeightNat medD) (mediatorBasisTargetRat r))

def centralTerminalCorrectionRat (D : ℕ) : ℚ :=
  let w := List.ofFn (centralWeightNat D)
  let e := elementarySymmetricNat D w
  let b := elementarySymmetricNat D w.tail
  (∑ r : Fin D, (-1 : ℚ)^r.val*((b r.castSucc : ℚ)^2/(e r.castSucc : ℚ)))/
    ((-1 : ℚ)^D*(e (Fin.last D) : ℚ))

def centralCorrectedDiagonalRat (D : ℕ) (k : Fin (D+1)) : ℚ :=
  (if hk : 0<k.val then centralLadderSquareRat D ⟨k.val-1,by omega⟩ else 0)+
    if k=Fin.last D then centralTerminalCorrectionRat D else 0

def mediatorSquareFieldsRat : ℚ × (Fin medD → ℚ) :=
  (centralCorrectedDiagonalRat medD 0,
    rationalAuxiliaryEndpointField (centralWeightNat medD) (centralCorrectedDiagonalRat medD))

noncomputable section

attribute [local irreducible] W_aux medWeights centralLadder mediatorBasisTargetRat rationalAuxiliaryEndpointField

private theorem auxWeightRatNat_exact : (fun i => (auxWeightRatNat i : ℝ))=auxWeights := by
  funext i
  simp [auxWeightRatNat,auxWeights]

private theorem auxWeightRatNat_pos (i : Fin 63) : 0<auxWeightRatNat i := by unfold auxWeightRatNat; positivity

private theorem auxWeightRatNat_injective : Function.Injective auxWeightRatNat := by
  intro i j h
  apply auxWeights_inj
  rw [← auxWeightRatNat_exact]
  exact congrArg Nat.cast h

private theorem weightedAuxiliaryCode_congr {q : ℕ} (u w : Fin q → ℝ) (h : u=w)
    (hu : ∀ i, 0<u i) (hw : ∀ i, 0<w i) : W_aux u hu=W_aux w hw := by subst w; rfl

theorem siteSquareFieldsRat_compression :
    let F := centralOccupationLadder 63 auxSiteLadder
    compress (W_aux auxWeights auxWeights_pos)
      (auxLongitudinalFields (siteSquareFieldsRat.1 : ℝ) (fun j => (siteSquareFieldsRat.2 j : ℝ))) = Fᴴ*F := by
  dsimp only
  rw [auxSiteLadder_eq_physical,auxLadderF_square_eq]
  have h := rationalAuxiliaryDistinctField_compression auxWeightRatNat auxWeightRatNat_pos auxWeightRatNat_injective siteSquareTargetRat
  rw [weightedAuxiliaryCode_congr _ _ auxWeightRatNat_exact _ auxWeights_pos] at h
  change compress (W_aux auxWeights auxWeights_pos) _=_ at h
  rw [siteSquareFieldsRat,h]
  apply congrArg Matrix.diagonal
  funext k
  rw [← Complex.ofReal_ratCast]
  apply congrArg Complex.ofReal
  unfold siteSquareTargetRat auxLadderSquareDiag
  split_ifs with hk
  · rw [auxSiteLadderSquares_exact,← auxSiteLadder_eq_physical]
    change Complex.normSq (auxSiteLadder (k.val-1))=Complex.normSq (if k.val=k.val-1+1 then auxSiteLadder (k.val-1) else 0)
    rw [if_pos (by omega)]
  · norm_num

theorem mediatorOuterFieldsRat_compression (scale : ℚ) :
    compress (W_aux auxWeights auxWeights_pos)
      (auxLongitudinalFields ((mediatorOuterFieldsRat scale).1 : ℝ) (fun j => ((mediatorOuterFieldsRat scale).2 j : ℝ))) =
      Matrix.diagonal (fun k => ((((scale : ℝ)*addrA k)^2 : ℝ) : ℂ)) := by
  have h := rationalAuxiliaryDistinctField_compression auxWeightRatNat auxWeightRatNat_pos auxWeightRatNat_injective
    (mediatorOuterTargetRat scale)
  rw [weightedAuxiliaryCode_congr _ _ auxWeightRatNat_exact _ auxWeights_pos] at h
  change compress (W_aux auxWeights auxWeights_pos) _=_ at h
  rw [mediatorOuterFieldsRat,h]
  apply congrArg Matrix.diagonal
  funext k
  rw [← Complex.ofReal_ratCast]
  apply congrArg Complex.ofReal
  simp only [mediatorOuterTargetRat,Rat.cast_pow,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat,auxFarProbRat_exact,addrA]

private theorem mediatorWeightNat_cast : (fun i => (centralWeightNat medD i : ℝ))=medWeights := by
  funext i
  unfold medWeights
  exact centralWeightNat_exact medD i

private theorem mediatorWeightNat_pos (i : Fin medD) : 0<centralWeightNat medD i := by
  unfold centralWeightNat
  split <;> positivity

private theorem mediatorWeightNat_endpoints :
    centralWeightNat medD ⟨0,by decide⟩=centralWeightNat medD ⟨medD-1,by decide⟩ := by
  rw [centralWeightNat,centralWeightNat]
  simp [medD]

private theorem mediatorWeightNat_unique (j : Fin medD) (hj : 0<j.val) (hj' : j.val+1<medD)
    (i : Fin medD) (h : centralWeightNat medD i=centralWeightNat medD j) : i=j := by
  have hJ : ¬(j.val=0 ∨ j.val+1=medD) := by omega
  by_cases hI : i.val=0 ∨ i.val+1=medD
  · simp only [centralWeightNat,hI,hJ,ite_true,ite_false] at h
    have hl : 1<(4*medD+j.val+1)^2 := by
      have hm : 1<4*medD+j.val+1 := by omega
      exact one_lt_pow₀ hm (by decide)
    omega
  · simp only [centralWeightNat,hI,hJ,ite_false] at h
    have he := (Nat.pow_left_inj (by decide : (2 : ℕ)≠0)).mp h
    exact Fin.ext (by omega)

private theorem mediatorFieldLift_of_real_compression (d : Fin (medD+1) → ℚ)
    (h : ∃ c₀ : ℝ, ∃ c : Fin medD → ℝ,
      compress (W_aux medWeights medWeights_spec.1) (auxLongitudinalFields c₀ c)=
        Matrix.diagonal (fun k => (d k : ℂ))) :
    compress (W_aux medWeights medWeights_spec.1)
      (auxLongitudinalFields (d 0 : ℝ) (fun j => (rationalAuxiliaryEndpointField (centralWeightNat medD) d j : ℝ))) =
      Matrix.diagonal (fun k => (d k : ℂ)) := by
  obtain ⟨c₀,c,h⟩ := h
  rw [W_aux_longitudinal_compression] at h
  have hSpan : ∃ c₀ : ℝ, ∃ c : Fin medD → ℝ, ∀ k : Fin (medD+1), (d k : ℝ)=c₀+
      ∑ j : Fin medD, c j*auxProb medD (fun i => (centralWeightNat medD i : ℝ)) j k := by
    refine ⟨c₀,c,?_⟩
    intro k
    rw [mediatorWeightNat_cast]
    have hk := congrArg (fun A : Matrix (Fin (medD+1)) (Fin (medD+1)) ℂ => (A k k).re) h
    simpa only [Matrix.diagonal_apply_eq,← Complex.ofReal_ratCast,Complex.ofReal_re] using hk.symm
  have hl := rationalAuxiliaryEndpointField_compression (q := medD) (by decide) (centralWeightNat medD)
    mediatorWeightNat_pos mediatorWeightNat_endpoints mediatorWeightNat_unique d hSpan
  rwa [weightedAuxiliaryCode_congr _ _ mediatorWeightNat_cast _ medWeights_spec.1] at hl

theorem mediatorBasisFieldsRat_compression (r : Fin medD) :
    compress (W_aux medWeights medWeights_spec.1)
      (auxLongitudinalFields ((mediatorBasisFieldsRat r).1 : ℝ) (fun j => ((mediatorBasisFieldsRat r).2 j : ℝ))) =
      Matrix.diagonal (fun k => (centralControlBasis mediatorRatio r k : ℂ)) := by
  have hD (k : Fin (medD+1)) : (mediatorBasisTargetRat r k : ℂ)=(centralControlBasis mediatorRatio r k : ℂ) := by
    refine Fin.lastCases ?_ (fun j => ?_) k
    · simp only [mediatorBasisTargetRat,centralControlBasis,Fin.lastCases_last,Rat.cast_neg,Complex.ofReal_neg]
      rw [← Complex.ofReal_ratCast,mediatorRatioRat_exact]
    · simp only [mediatorBasisTargetRat,centralControlBasis,Fin.lastCases_castSucc]
      split <;> norm_num
  have hMat : Matrix.diagonal (fun k => (mediatorBasisTargetRat r k : ℂ))=
      Matrix.diagonal (fun k => (centralControlBasis mediatorRatio r k : ℂ)) :=
    congrArg Matrix.diagonal (funext hD)
  obtain ⟨c₀,c,hc⟩ := mediatorControl_lift r
  have hSpan : ∃ c₀ : ℝ, ∃ c : Fin medD → ℝ,
      compress (W_aux medWeights medWeights_spec.1) (auxLongitudinalFields c₀ c)=
        Matrix.diagonal (fun k => (mediatorBasisTargetRat r k : ℂ)) := ⟨c₀,c,hc.trans hMat.symm⟩
  rw [← hMat]
  unfold mediatorBasisFieldsRat
  exact mediatorFieldLift_of_real_compression (mediatorBasisTargetRat r) hSpan

private theorem centralTerminalCorrectionRat_exact (D : ℕ) :
    (centralTerminalCorrectionRat D : ℝ)=centralTerminalCorrection D := by
  let w := List.ofFn (centralWeightNat D)
  have hw : w.map (fun v : ℕ => (v : ℝ))=List.ofFn (centralWeight D) := by
    rw [List.map_ofFn]
    exact congrArg List.ofFn (funext (centralWeightNat_exact D))
  have he (k : Fin (D+1)) : (elementarySymmetricNat D w k : ℝ)=listElemSymm (List.ofFn (centralWeight D)) k.val := by
    rw [elementarySymmetricNat_exact,hw]
  have hb (k : Fin (D+1)) : (elementarySymmetricNat D w.tail k : ℝ)=listElemSymm (List.ofFn (centralWeight D)).tail k.val := by
    rw [elementarySymmetricNat_exact,List.map_tail,hw]
  dsimp only [w] at he hb
  simp only [centralTerminalCorrectionRat,centralTerminalCorrection,terminalFieldCorrection,Rat.cast_div,
    Rat.cast_sum,Rat.cast_pow,Rat.cast_mul,Rat.cast_neg,Rat.cast_one,Rat.cast_natCast,he,hb,Fin.val_castSucc,Fin.val_last,List.length_ofFn]
  congr 1
  let f (r : ℕ) := (-1 : ℝ)^r * (listElemSymm (List.ofFn (centralWeight D)).tail (r : ℤ)^2 /
    listElemSymm (List.ofFn (centralWeight D)) (r : ℤ))
  exact Fin.sum_univ_eq_sum_range f D

private theorem centralCorrectedDiagonalRat_exact (D : ℕ) (k : Fin (D+1)) :
    (centralCorrectedDiagonalRat D k : ℝ)=centralCorrectedDiagonal D k := by
  simp only [centralCorrectedDiagonalRat,centralCorrectedDiagonal,Rat.cast_add]
  split_ifs <;> simp only [centralLadderSquareRat_exact,centralTerminalCorrectionRat_exact,Rat.cast_zero]

theorem mediatorSquareFieldsRat_compression :
    compress (W_aux medWeights medWeights_spec.1)
      (auxLongitudinalFields (mediatorSquareFieldsRat.1 : ℝ) (fun j => (mediatorSquareFieldsRat.2 j : ℝ))) =
      (centralOccupationLadder medD (centralLadder medD))ᴴ*centralOccupationLadder medD (centralLadder medD)+
        Matrix.diagonal (fun k => if k=Fin.last medD then (centralTerminalCorrection medD : ℂ) else 0) := by
  let F := centralOccupationLadder medD (centralLadder medD)
  let d := centralCorrectedDiagonalRat medD
  have hTarget : Matrix.diagonal (fun k => (d k : ℂ))=Fᴴ*F+
      Matrix.diagonal (fun k => if k=Fin.last medD then (centralTerminalCorrection medD : ℂ) else 0) := by
    rw [show F=auxLadderF medWeights medWeights_spec.1 0 from mediatorOccupationLadder_eq,
      auxLadderF_square_eq,Matrix.diagonal_add]
    apply congrArg Matrix.diagonal
    funext k
    rw [← Complex.ofReal_ratCast,show (d k : ℝ)=centralCorrectedDiagonal medD k from centralCorrectedDiagonalRat_exact medD k,
      centralCorrectedDiagonal,Complex.ofReal_add]
    have hF : auxLadderSquareDiag medWeights medWeights_spec.1 0 k=
        if 0<k.val then Complex.normSq (centralLadder medD (k.val-1)) else 0 := by
      unfold auxLadderSquareDiag
      split_ifs with hk
      · rw [← show F=auxLadderF medWeights medWeights_spec.1 0 from mediatorOccupationLadder_eq]
        change Complex.normSq (if k.val=k.val-1+1 then centralLadder medD (k.val-1) else 0)=_
        rw [if_pos (by omega)]
      · rfl
    rw [hF]
    by_cases hk : k=Fin.last medD <;> simp only [hk,ite_true,ite_false,Complex.ofReal_zero]
  obtain ⟨c₀,c,hc⟩ := mediatorSquare_lift
  have hSpan : ∃ c₀ : ℝ, ∃ c : Fin medD → ℝ,
      compress (W_aux medWeights medWeights_spec.1) (auxLongitudinalFields c₀ c)=Matrix.diagonal (fun k => (d k : ℂ)) :=
    ⟨c₀,c,hc.trans hTarget.symm⟩
  unfold mediatorSquareFieldsRat
  exact (mediatorFieldLift_of_real_compression d hSpan).trans hTarget

end
end QMA1D
