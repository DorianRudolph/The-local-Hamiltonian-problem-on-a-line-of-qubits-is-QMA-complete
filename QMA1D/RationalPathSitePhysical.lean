import QMA1D.RationalPathParent
import QMA1D.RationalMediatorReadout
import QMA1D.XYZSitePenalty

/-! Exact rational coefficients for a rotated data–auxiliary site contact. -/

namespace QMA1D

open Matrix

def rationalPathRotatedField {n : ℕ} (hn : 1≤n) (b : PathParentBlock n)
    (q : Fin (pathParentBlockLength b)) (a : PauliAxis) (h : ℚ) : RationalXYZChain (nPath n) :=
  let v := cliffordPerm (pathBlockKind b) a
  rationalXYZOfTerms 0 (fun x : Empty => x.elim) (fun x => x.elim)
    (fun _ : Unit => (pathBlockQubitRat hn b q,v.axis)) (fun _ => h*(v.sign : ℚ))

def rationalXYZBond {N : ℕ} (e : Fin (N-1)) (a : PauliAxis) (J : ℚ) : RationalXYZChain N :=
  rationalXYZOfTerms 0 (fun _ : Unit => (e,a)) (fun _ => J) (fun x : Empty => x.elim) (fun x => x.elim)

def rationalPathDataAuxBond {n : ℕ} (hn : 1≤n) (e : Fin (n-1)) (side : Bool) : Fin (nPath n-1) :=
  let p := pathBlockQubitRat hn (pathAuxContactBlock e side) 0
  let q := pathBlockQubitRat hn (pathDataContactBlock e side) (pathContactDataSpin side)
  ⟨min p.val q.val,by
    simp only [p,q,pathBlockQubitRat_exact]
    exact (pathDataAuxBond hn e side).isLt⟩

def rationalDataContactSquare : RationalXYZChain 7 where
  scalar := 4158/784
  exchange e a := if e=0 then (match a with | .X => 1050 | .Y => 378 | .Z => 0)/784 else 0
  field i a := if i=0 then (match a with | .X => 3920 | .Y => 1176 | .Z => -210)/784 else 0

def rationalPathSiteContact {n : ℕ} (hn : 1≤n) (e : Fin (n-1)) (side : Bool) (t : ℚ) :
    RationalXYZChain (nPath n) :=
  let aux := pathAuxContactBlock e side
  let data := pathDataContactBlock e side
  let F := rationalPathRotatedField hn aux 0
  let J (a : PauliAxis) := rationalXYZBond (rationalPathDataAuxBond hn e side)
    (cliffordPerm (pathBlockKind data) a).axis
  ((rationalPathRotatedBlock hn aux (rationalLongitudinalXYZ siteSquareFieldsRat)).add
    ((((F .X 2).add (J .X (5/4))).add ((F .Y 1).add (J .Y (3/4)))).scale t)).add
    ((rationalPathRotatedBlock hn data rationalDataContactSquare).scale (t^2))

def rationalPathSitePenalty {n : ℕ} (hn : 1≤n) (t s : ℚ) : RationalXYZChain (nPath n) :=
  RationalXYZChain.sum fun e : Fin (n-1) × Bool =>
    let d := if pathSiteIsOdd (pathContactSite e.1 e.2) then t else s
    (rationalPathSiteContact hn e.1 e.2 d).scale (1/d^127)

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem auxDistinctFields_injective {q : ℕ} (hq : 2≤q) (w : Fin q → ℝ)
    (hw : ∀ i, 0<w i) (hd : Function.Injective w) :
    Function.Injective (fun c : Fin (q+1) → ℝ => fun k : Fin (q+1) =>
      c 0+∑ j : Fin q, c j.succ*auxProb q w j k) := by
  let L : (Fin (q+1) → ℝ) →ₗ[ℝ] (Fin (q+1) → ℝ) := {
    toFun c k := c 0+∑ j : Fin q, c j.succ*auxProb q w j k
    map_add' a b := by funext k; simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]; ring
    map_smul' r a := by
      funext k
      simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_add,Finset.mul_sum,mul_assoc] }
  change Function.Injective L
  apply LinearMap.injective_iff_surjective.mpr
  intro d
  obtain ⟨c₀,c,h⟩ := lem_fields_distinct hq w hw hd d
  exact ⟨Fin.cons c₀ c,funext fun k => by simpa only [L,LinearMap.coe_mk,AddHom.coe_mk,Fin.cons_zero,Fin.cons_succ] using (h k).symm⟩

private theorem auxDistinctFieldCompression_injective {q : ℕ} (hq : 2≤q) (w : Fin q → ℝ)
    (hw : ∀ i, 0<w i) (hd : Function.Injective w) :
    Function.Injective (fun c : ℝ × (Fin q → ℝ) => compress (W_aux w hw) (auxLongitudinalFields c.1 c.2)) := by
  intro c d h
  simp only [W_aux_longitudinal_compression] at h
  have he (k : Fin (q+1)) :
      c.1+∑ j, c.2 j*auxProb q w j k=d.1+∑ j, d.2 j*auxProb q w j k := by
    have hh := congrArg (fun A : Matrix (Fin (q+1)) (Fin (q+1)) ℂ => (A k k).re) h
    simpa only [Matrix.diagonal_apply_eq,Complex.ofReal_re] using hh
  have hh : Fin.cons c.1 c.2=Fin.cons d.1 d.2 :=
    auxDistinctFields_injective hq w hw hd (by funext k; simpa only [Fin.cons_zero,Fin.cons_succ] using he k)
  exact Prod.ext (congrFun hh 0) (funext fun j => congrFun hh j.succ)

attribute [local irreducible] W_aux centralOccupationLadder auxSiteLadder siteSquareFieldsRat

theorem siteSquareFieldsRat_exact : rationalFieldPairReal siteSquareFieldsRat=auxSiteSquareFields := by
  apply auxDistinctFieldCompression_injective (by decide : 2≤63) auxWeights auxWeights_pos auxWeights_inj
  have h := siteSquareFieldsRat_compression
  dsimp only [rationalFieldPairReal] at h ⊢
  rw [h]
  exact auxSiteSquareFields_compression.symm

theorem rationalPathRotatedField_exact {n : ℕ} (hn : 1≤n) (b : PathParentBlock n)
    (q : Fin (pathParentBlockLength b)) (a : PauliAxis) (h : ℚ) :
    (rationalPathRotatedField hn b q a h).interpret=pathRotatedFieldXYZ hn b q a (h : ℝ) := by
  simp only [rationalPathRotatedField,pathRotatedFieldXYZ,xyzChainField,rationalXYZOfTerms_exact,
    Rat.cast_zero,Rat.cast_mul,Rat.cast_intCast,pathBlockQubitRat_exact]
  congr 1
  funext x
  exact x.elim

theorem rationalXYZBond_exact {N : ℕ} (e : Fin (N-1)) (a : PauliAxis) (J : ℚ) :
    (rationalXYZBond e a J).interpret=xyzChainBond e a (J : ℝ) := by
  simp only [rationalXYZBond,xyzChainBond,rationalXYZOfTerms_exact,Rat.cast_zero]
  congr 1
  funext x
  exact x.elim

private theorem rationalPathDataAuxBond_exact {n : ℕ} (hn : 1≤n) (e : Fin (n-1)) (side : Bool) :
    rationalPathDataAuxBond hn e side=pathDataAuxBond hn e side := by
  apply Fin.ext
  change min (pathBlockQubitRat hn (pathAuxContactBlock e side) 0).val
    (pathBlockQubitRat hn (pathDataContactBlock e side) (pathContactDataSpin side)).val=_
  rw [pathBlockQubitRat_exact,pathBlockQubitRat_exact]
  rfl

private theorem rationalDataContactSquare_exact : rationalDataContactSquare.interpret=dataContactSquareChain := by
  unfold RationalXYZChain.interpret rationalDataContactSquare dataContactSquareChain
  congr 1
  · norm_num
  · funext e a
    by_cases h : e=0
    · simp only [h,ite_true]
      cases a <;> push_cast <;> rfl
    · simp only [h,ite_false,Rat.cast_zero]
  · funext e a
    by_cases h : e=0
    · simp only [h,ite_true]
      cases a <;> push_cast <;> rfl
    · simp only [h,ite_false,Rat.cast_zero]

theorem rationalPathSiteContact_exact {n : ℕ} (hn : 1≤n) (e : Fin (n-1)) (side : Bool) (t : ℚ) :
    (rationalPathSiteContact hn e side t).interpret=pathRotatedSiteContactXYZ hn e side (t : ℝ) := by
  have h : (rationalLongitudinalXYZ siteSquareFieldsRat).interpret=longitudinalXYZ auxSiteSquareFields := by
    rw [rationalLongitudinalXYZ_exact,← siteSquareFieldsRat_exact]
    rfl
  simp only [rationalPathSiteContact,RationalXYZChain.interpret_add,RationalXYZChain.interpret_scale,
    rationalPathRotatedBlock_exact,h,rationalPathRotatedField_exact,rationalXYZBond_exact,rationalPathDataAuxBond_exact,
    Rat.cast_ofNat,Rat.cast_one,Rat.cast_div,Rat.cast_pow,rationalDataContactSquare_exact,pathRotatedSiteContactXYZ]
  rfl

theorem rationalPathSitePenalty_exact {n : ℕ} (hn : 1≤n) (t s : ℚ) :
    (rationalPathSitePenalty hn t s).interpret=pathRotatedSitePenaltyXYZ hn (t : ℝ) (s : ℝ) := by
  simp only [rationalPathSitePenalty,pathRotatedSitePenaltyXYZ,RationalXYZChain.interpret_sum,
    RationalXYZChain.interpret_scale,rationalPathSiteContact_exact,Rat.cast_div,Rat.cast_one,Rat.cast_pow,
    apply_ite,pathSiteDrive]

end
end QMA1D
