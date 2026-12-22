import QMA1D.RationalPathSitePhysical
import QMA1D.XYZMediator

/-! Rotated mediator squares and lookup fields written entirely with rational coefficients. -/

namespace QMA1D

open Matrix
open scoped Kronecker

def rationalPathMediatorLeftBond {n : ℕ} (hn : 1≤n) (e : Fin (n-1)) : Fin (nPath n-1) :=
  ⟨(pathBlockQubitRat hn (pathAuxContactBlock e false) (Fin.last 62)).val,by
    rw [pathBlockQubitRat_exact]
    exact (pathMediatorLeftBond hn e).isLt⟩

def rationalPathMediatorRightBond {n : ℕ} (hn : 1≤n) (e : Fin (n-1)) : Fin (nPath n-1) :=
  ⟨(pathBlockQubitRat hn (pathMediatorBlock e) (Fin.last 4095)).val,by
    rw [pathBlockQubitRat_exact]
    exact (pathMediatorRightBond hn e).isLt⟩

def rationalFieldPairScale {q : ℕ} (c : ℚ) (a : ℚ × (Fin q → ℚ)) : ℚ × (Fin q → ℚ) :=
  (c*a.1,fun j => c*a.2 j)

def rationalPathMediatorSector {n : ℕ} (hn : 1≤n) (β τ : ℚ) (e : Fin (n-1))
    (left right : ℚ × (Fin 63 → ℚ)) (center : ℚ × (Fin medD → ℚ)) : RationalXYZChain (nPath n) :=
  let m := pathMediatorBlock e
  let L := rationalPathRotatedBlock hn (pathAuxContactBlock e false) (rationalLongitudinalXYZ left)
  let R := rationalPathRotatedBlock hn (pathAuxContactBlock e true) (rationalLongitudinalXYZ right)
  let C := rationalPathRotatedBlock hn m (rationalLongitudinalXYZ center)
  let l := rationalXYZBond (rationalPathMediatorLeftBond hn e) (if pathSiteIsOdd (bondLeft e) then .X else .Y) 1
  let r := rationalXYZBond (rationalPathMediatorRightBond hn e) (if pathSiteIsOdd (bondLeft e) then .Y else .X)
    (if pathSiteIsOdd (bondLeft e) then 1 else -1)
  (((L.add R).add C).add (((rationalPathRotatedField hn m 0 .X 2).add l).scale τ)).add
    (((rationalPathRotatedField hn m (Fin.last 4095) .Y 2).add r).scale (τ*β))

def rationalPathMediatorSquares {n : ℕ} (hn : 1≤n) (β τ : ℚ) : RationalXYZChain (nPath n) :=
  RationalXYZChain.sum fun e : Fin (n-1) => rationalPathMediatorSector hn β τ e
    (rationalFieldPairScale (τ^2) (mediatorOuterFieldsRat 1))
    (rationalFieldPairScale (τ^2) (mediatorOuterFieldsRat β)) mediatorSquareFieldsRat

def rationalPathMediatorReadout {n : ℕ} (hn : 1≤n) (τ : ℚ) (u : Fin (n-1) → Fin medD → ℚ) :
    RationalXYZChain (nPath n) :=
  RationalXYZChain.sum fun e : Fin (n-1) => rationalPathRotatedBlock hn (pathMediatorBlock e)
    (rationalLongitudinalXYZ (mediatorPhysicalFieldsRat τ (u e)))

noncomputable section

set_option maxHeartbeats 1500000
set_option maxRecDepth 32768
set_option exponentiation.threshold 8192

theorem rationalFieldPairScale_exact {q : ℕ} (a : ℚ) (f : ℚ × (Fin q → ℚ)) :
    rationalFieldPairReal (rationalFieldPairScale a f)=(a : ℝ) • rationalFieldPairReal f := by
  apply Prod.ext
  · simp only [rationalFieldPairReal,rationalFieldPairScale,Prod.smul_fst,Rat.cast_mul,smul_eq_mul]
  · funext j
    simp only [rationalFieldPairReal,rationalFieldPairScale,Prod.smul_snd,Pi.smul_apply,Rat.cast_mul,smul_eq_mul]

theorem rationalPathMediatorSector_exact {n : ℕ} (hn : 1≤n) (β τ : ℚ) (hβ : (β : ℝ)=betaSep)
    (e : Fin (n-1)) (l r : ℚ × (Fin 63 → ℚ)) (c : ℚ × (Fin medD → ℚ)) :
    (rationalPathMediatorSector hn β τ e l r c).interpret=
      pathRotatedMediatorSectorXYZ hn e (τ : ℝ) (rationalFieldPairReal l) (rationalFieldPairReal r) (rationalFieldPairReal c) := by
  have hl : rationalPathMediatorLeftBond hn e=pathMediatorLeftBond hn e := by
    apply Fin.ext
    change (pathBlockQubitRat hn (pathAuxContactBlock e false) (Fin.last 62)).val=_
    rw [pathBlockQubitRat_exact]
    rfl
  have hr : rationalPathMediatorRightBond hn e=pathMediatorRightBond hn e := by
    apply Fin.ext
    change (pathBlockQubitRat hn (pathMediatorBlock e) (Fin.last 4095)).val=_
    rw [pathBlockQubitRat_exact]
    rfl
  have hSign : (((if pathSiteIsOdd (bondLeft e) then 1 else -1) : ℚ) : ℝ)=
      if pathSiteIsOdd (bondLeft e) then 1 else -1 := by
    split <;> norm_num
  simp only [rationalPathMediatorSector,RationalXYZChain.interpret_add,RationalXYZChain.interpret_scale,
    rationalPathRotatedBlock_exact,rationalPathRotatedField_exact,rationalLongitudinalXYZ_exact,rationalXYZBond_exact,
    Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,hl,hr,hβ,pathRotatedMediatorSectorXYZ,hSign,
    rationalFieldPairReal]
  rfl

theorem rationalPathMediatorSquares_matrix {n : ℕ} (hn : 1≤n) (β τ : ℚ) (hβ : (β : ℝ)=betaSep) :
    (rationalPathMediatorSquares hn β τ).interpret.toMatrix =
      pathRotatedPhysicalMatrix hn (pathPhysicalMediatorLifts (fun _ =>
        mediatorClusterOperator (τ : ℝ) (((τ : ℝ)^2) • rationalFieldPairReal (mediatorOuterFieldsRat 1))
          (((τ : ℝ)^2) • rationalFieldPairReal (mediatorOuterFieldsRat β))
          (rationalFieldPairReal mediatorSquareFieldsRat))) := by
  simp only [rationalPathMediatorSquares,RationalXYZChain.interpret_sum,rationalPathMediatorSector_exact hn β τ hβ,
    rationalFieldPairScale_exact,Rat.cast_pow]
  exact pathRotatedMediatorDriveXYZ_toMatrix hn _ _ _ _

theorem rationalPathMediatorReadout_matrix {n : ℕ} (hn : 1≤n) (τ : ℚ) (u : Fin (n-1) → Fin medD → ℚ) :
    (rationalPathMediatorReadout hn τ u).interpret.toMatrix =
      pathRotatedPhysicalMatrix hn (pathPhysicalMediatorLifts (fun e =>
        rationalMediatorTable (τ : ℝ) (fun r => (u e r : ℝ)))) := by
  have h (e : Fin (n-1)) : (rationalLongitudinalXYZ (mediatorPhysicalFieldsRat τ (u e))).interpret=
      longitudinalXYZ (rationalMediatorFields (τ : ℝ) (fun r => (u e r : ℝ))) := by
    rw [← mediatorPhysicalFieldsRat_exact,rationalLongitudinalXYZ_exact]
    rfl
  simp only [rationalPathMediatorReadout,RationalXYZChain.interpret_sum,rationalPathRotatedBlock_exact,h,
    xyzChainSum_toMatrix,pathRotatedBlockXYZ_toMatrix,longitudinalXYZ_toMatrix,pathPhysicalMediatorLifts_sum,
    rationalMediatorTable,mediatorPhysicalControl,pathPhysicalMediatorLift_left_pair,liftSitePair_one_tensor,map_sum]

end
end QMA1D
