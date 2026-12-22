import QMA1D.PartIXYZTemplates

/-! The global Part I coefficients as adjacent, nonoverlapping physical chunks. -/

namespace QMA1D

open PartIXYZAddress

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive PartIXYZWeight
  | parent
  | mediatorConstant
  | mediatorQuadratic
  | mediatorLeft
  | mediatorRight
  | siteConstant (odd : Bool)
  | siteLinear (odd : Bool)
  | siteQuadratic (odd : Bool)

structure PartIXYZScales where
  penalty : ℚ
  oddDrive : ℚ
  evenDrive : ℚ
  mediatorDrive : ℚ
  mediatorAxis : ℚ

namespace PartIXYZScales

def drive (s : PartIXYZScales) (odd : Bool) : ℚ := if odd then s.oddDrive else s.evenDrive

def weight (s : PartIXYZScales) : PartIXYZWeight → ℚ
  | .parent => s.penalty
  | .mediatorConstant => 1/s.mediatorDrive^8191
  | .mediatorQuadratic => (1/s.mediatorDrive^8191)*s.mediatorDrive^2
  | .mediatorLeft => (1/s.mediatorDrive^8191)*s.mediatorDrive
  | .mediatorRight => (1/s.mediatorDrive^8191)*(s.mediatorDrive*s.mediatorAxis)
  | .siteConstant o => 1/(s.drive o)^127
  | .siteLinear o => (1/(s.drive o)^127)*s.drive o
  | .siteQuadratic o => (1/(s.drive o)^127)*(s.drive o)^2

end PartIXYZScales

namespace PartIXYZAddress

abbrev WeightedTemplates := List (PartIXYZWeight × Template)

def combine (W : PartIXYZWeight → ℚ) (xs : WeightedTemplates) (a : PartIXYZAddress) : ℚ :=
  (xs.map (fun x => W x.1 * x.2 a)).sum

theorem combine_append (W : PartIXYZWeight → ℚ) (xs ys : WeightedTemplates) (a : PartIXYZAddress) :
    combine W (xs++ys) a = combine W xs a + combine W ys a := by
  simp only [combine,List.map_append,List.sum_append]

def dataIncidence (odd : Bool) : WeightedTemplates :=
  [(.siteQuadratic odd,removeScalar (dataSquare odd))]

def edgeSiteTerms (odd right : Bool) : WeightedTemplates :=
  let siteOdd := if right then !odd else odd
  [(.siteConstant siteOdd,siteAuxSquare odd right),
   (.siteLinear siteOdd,siteAuxLinear odd right),
   (.siteQuadratic siteOdd,onlyScalar ((dataSquare siteOdd) .scalar))]

def edgeMediatorTerms (β : ℚ) (odd : Bool) : WeightedTemplates :=
  [(.mediatorConstant,mediatorSquareCenter odd),
   (.mediatorQuadratic,mediatorSquareOuter β odd),
   (.mediatorLeft,mediatorLinearLeft odd),
   (.mediatorRight,mediatorLinearRight odd)]

def edgeTerms (β : ℚ) (odd : Bool) : WeightedTemplates :=
  (.parent,edgeParent odd) :: (edgeSiteTerms odd false ++ edgeSiteTerms odd true ++ edgeMediatorTerms β odd)

def chunkTerms (β : ℚ) (odd prev next : Bool) : WeightedTemplates :=
  (.parent,dataParent odd) ::
    ((if prev then dataIncidence odd else []) ++
      (if next then dataIncidence odd ++ edgeTerms β odd else []))

def edgeReadout (τ : ℚ) (u : Fin medD → ℚ) : Template :=
  let f := mediatorPhysicalFieldsRat τ u
  mediatorReadout (f.1+∑ j, f.2 j/2) (fun j => -(f.2 j/2))

def physicalChunk (s : PartIXYZScales) (odd prev next : Bool) (R : Template) : Template :=
  fun a => combine s.weight (chunkTerms s.mediatorAxis odd prev next) a + if next then R a else 0

private theorem combine_support {size : ℕ} (W : PartIXYZWeight → ℚ) (xs : WeightedTemplates)
    (h : ∀ x∈xs, supportedBelow size x.2) : supportedBelow size (combine W xs) := by
  intro b j a hj
  unfold combine
  apply List.sum_eq_zero
  intro r hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  rw [h x hx _ _ _ hj, mul_zero]

private theorem linearSite_support (odd right : Bool) : supportedBelow 4229 (siteAuxLinear odd right) := by
  unfold siteAuxLinear
  apply support_add <;> apply support_add
  · exact rotField_support (auxPos_bound right _) _ _ _
  · exact oneBond_support (by cases right <;> decide) _ _
  · exact rotField_support (auxPos_bound right _) _ _ _
  · exact oneBond_support (by cases right <;> decide) _ _

private theorem edgeTerms_support (β : ℚ) (odd : Bool) (x : PartIXYZWeight × Template) (hx : x∈edgeTerms β odd) :
    supportedBelow 4229 x.2 := by
  simp only [edgeTerms,edgeSiteTerms,edgeMediatorTerms,ite_true,Bool.false_eq_true,ite_false,List.mem_cons,
    List.mem_append,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | (((rfl | rfl | rfl) | (rfl | rfl | rfl)) | (rfl | rfl | rfl | rfl))
  · exact support_add (rotBlock_support (auxPos_bound false) _ _)
      (support_add (rotBlock_support (auxPos_bound true) _ _) (rotBlock_support medPos_bound _ _))
  · exact rotBlock_support (auxPos_bound false) _ _
  · exact linearSite_support odd false
  · exact onlyScalar_support 4229 _
  · exact rotBlock_support (auxPos_bound true) _ _
  · exact linearSite_support odd true
  · exact onlyScalar_support 4229 _
  · exact rotBlock_support medPos_bound _ _
  · exact support_add (rotBlock_support (auxPos_bound false) _ _) (rotBlock_support (auxPos_bound true) _ _)
  · exact support_add (rotField_support (by decide : 70<4229) _ _ _) (oneBond_support (by decide : 69<4229) _ _)
  · exact support_add (rotField_support (by decide : 4165<4229) _ _ _) (oneBond_support (by decide : 4165<4229) _ _)

private theorem dataIncidence_support (s : PartIXYZScales) (odd : Bool) :
    supportedBelow 4229 (combine s.weight (dataIncidence odd)) := by
  apply combine_support
  intro x hx
  obtain rfl := List.mem_singleton.mp hx
  exact removeScalar_support (rotBlock_support dataPos_bound _ _)

private theorem edge_support (s : PartIXYZScales) (odd : Bool) (u : Fin medD → ℚ) :
    supportedBelow 4229 (fun a => combine s.weight (edgeTerms s.mediatorAxis odd) a + edgeReadout s.mediatorDrive u a) :=
  support_add (combine_support _ _ (edgeTerms_support _ _))
    (show supportedBelow 4229 (edgeReadout s.mediatorDrive u) from
      mediatorReadout_support
        ((mediatorPhysicalFieldsRat s.mediatorDrive u).1+∑ j, (mediatorPhysicalFieldsRat s.mediatorDrive u).2 j/2)
        (fun j => -((mediatorPhysicalFieldsRat s.mediatorDrive u).2 j/2)))

private theorem sumAdd (base : ℕ) (W : PartIXYZWeight → ℚ) (xs : WeightedTemplates) :
    shift base (combine W xs) = fun a => (xs.map (fun x => W x.1 * shift base x.2 a)).sum := by
  induction xs with
  | nil => funext a; cases a <;> simp [combine,shift]
  | cons x xs ih =>
    have h : combine W (x::xs) = fun a => W x.1*x.2 a+combine W xs a := rfl
    rw [h,shift_add,shift_scale,ih]
    rfl

private theorem longitudinal_scale {q : ℕ} (c : ℚ) (F : ℚ × (Fin q → ℚ)) :
    rationalLongitudinalXYZ (rationalFieldPairScale c F) = (rationalLongitudinalXYZ F).scale c := by
  have hs : (rationalLongitudinalXYZ (rationalFieldPairScale c F)).scalar =
      ((rationalLongitudinalXYZ F).scale c).scalar := by
    simp only [rationalLongitudinalXYZ,rationalFieldPairScale,rationalXYZOfTerms,RationalXYZChain.scale,
      Finset.mul_sum,mul_add,mul_div_assoc]
  have he : (rationalLongitudinalXYZ (rationalFieldPairScale c F)).exchange =
      ((rationalLongitudinalXYZ F).scale c).exchange := by
    funext j a
    simp [rationalLongitudinalXYZ,rationalXYZOfTerms,RationalXYZChain.scale]
  have hf : (rationalLongitudinalXYZ (rationalFieldPairScale c F)).field =
      ((rationalLongitudinalXYZ F).scale c).field := by
    funext j a
    simp only [rationalLongitudinalXYZ,rationalFieldPairScale,rationalXYZOfTerms,RationalXYZChain.scale,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp only [mul_zero,mul_neg,mul_div_assoc]
  cases h₁ : rationalLongitudinalXYZ (rationalFieldPairScale c F)
  cases h₂ : (rationalLongitudinalXYZ F).scale c
  simp only [h₁,h₂] at hs he hf
  congr

private theorem rotBlock_scale {q : ℕ} (c : ℚ) (pos : Fin q → ℕ) (kind : SubblockKind) (H : RationalXYZChain q) :
    rotBlock pos kind (H.scale c) = fun a => c * rotBlock pos kind H a := by
  funext a
  cases a <;> simp only [rotBlock,terms,RationalXYZChain.scale,Finset.mul_sum] <;>
    try (apply Finset.sum_congr rfl; intro k _; split <;> simp only [mul_zero,mul_assoc])

private theorem longitudinal_field {q : ℕ} (f : ℚ × (Fin q → ℚ)) (j : Fin q) (a : PauliAxis) :
    (rationalLongitudinalXYZ f).field j a = if a=.Z then -(f.2 j/2) else 0 := by
  change (∑ k : Fin q, if (k,PauliAxis.Z)=(j,a) then -(f.2 k/2) else 0) = _
  rw [Finset.sum_eq_single j]
  · simp only [Prod.mk.injEq,true_and,eq_comm]
  · intro l _ hl
    simp only [Prod.mk.injEq,hl,false_and,ite_false]
  · simp

private theorem readoutRotated (odd : Bool) (f : ℚ × (Fin medD → ℚ)) :
    rotBlock medPos (medKind odd) (rationalLongitudinalXYZ f) =
      mediatorReadout (f.1+∑ k, f.2 k/2) (fun j => -(f.2 j/2)) := by
  funext x
  cases x with
  | scalar => rfl
  | exchange j a => simp [rotBlock,terms,rationalLongitudinalXYZ,rationalXYZOfTerms,mediatorReadout]
  | field j a =>
    simp only [rotBlock,terms,mediatorReadout,Fintype.sum_prod_type,longitudinal_field]
    have H (k : Fin medD) :
        (∑ b : PauliAxis, if (medPos k,(cliffordPerm (medKind odd) b).axis)=(j,a) then
          (if b=.Z then -(f.2 k/2) else 0) * ((cliffordPerm (medKind odd) b).sign : ℚ) else 0) =
        if (medPos k,PauliAxis.Z)=(j,a) then -(f.2 k/2) else 0 := by
      rw [Finset.sum_eq_single PauliAxis.Z]
      · cases odd <;> simp only [medKind,Bool.false_eq_true,ite_true,ite_false,cliffordPerm,Int.cast_one,mul_one]
      · intro b _ h
        simp only [h,ite_false,zero_mul,ite_self]
      · simp
    simp_rw [H]
    by_cases hj : 70≤j ∧ j-70<medD
    · rw [dif_pos hj]
      let k : Fin medD := ⟨j-70,hj.2⟩
      rw [Finset.sum_eq_single k]
      · have hk : medPos k=j := by dsimp [medPos,k]; omega
        simp only [hk,Prod.mk.injEq,true_and,eq_comm,k]
      · intro l _ hl
        apply ite_eq_right
        intro he
        have h : medPos l=j := congrArg Prod.fst he
        apply hl
        apply Fin.ext
        change l.val=j-70
        unfold medPos at h
        omega
      · simp
    · rw [dif_neg hj]
      refine Finset.sum_eq_zero fun k _ => ite_eq_right fun h => ?_
      have he : medPos k=j := congrArg Prod.fst h
      have hk := k.isLt
      unfold medPos at he
      exact hj ⟨by omega,by omega⟩

private theorem weightedLongitudinal {n : ℕ} (hn : 1≤n) (b : PathParentBlock n) (base : ℕ)
    (pos : Fin (pathParentBlockLength b) → ℕ) (hx : ∀ i, pathBlockQubitIndexRat b i=base+pos i)
    (c : ℚ) (f : ℚ × (Fin (pathParentBlockLength b) → ℚ)) :
    coeff (rationalPathRotatedBlock hn b (rationalLongitudinalXYZ (rationalFieldPairScale c f))) =
      fun a => c * shift base (rotBlock pos (pathBlockKind b) (rationalLongitudinalXYZ f)) a := by
  rw [longitudinal_scale, rotBlock_exact hn b base pos hx, rotBlock_scale, shift_scale]

private theorem rotatedParentData {n : ℕ} (hn : 1≤n) (i : Fin n) :
    coeff (rationalPathRotatedBlock hn (.inl i) (rationalPathParentBlock (.inl i))) =
      shift (4229*i.val) (dataParent (pathSiteIsOdd i)) :=
  rotBlock_exact hn (.inl i) _ dataPos (dataPos_exact i) _

private theorem parentDecomposition {n : ℕ} (hn : 1≤n) (a : PartIXYZAddress) :
    coeff (rationalPathParentXYZ hn) a =
      (∑ i : Fin n, shift (4229*i.val) (dataParent (pathSiteIsOdd i)) a) +
      (∑ e : Fin (n-1), shift (4229*e.val) (edgeParent (pathSiteIsOdd (bondLeft e))) a) := by
  have H (e : Fin (n-1)) (r : Bool) :
      coeff (rationalPathRotatedBlock hn (pathAuxContactBlock e r) (rationalPathParentBlock (pathAuxContactBlock e r))) =
      shift (4229*e.val) (rotBlock (auxPos r) (auxKind (pathSiteIsOdd (bondLeft e)) r)
        (rationalWeightedParent (fun j : Fin 63 => j.val+1))) := by
    rw [rotBlock_exact hn (pathAuxContactBlock e r) _ (auxPos r) (auxPos_exact e r), auxKind_exact]
    rfl
  have M (e : Fin (n-1)) :
      coeff (rationalPathRotatedBlock hn (pathMediatorBlock e) (rationalPathParentBlock (pathMediatorBlock e))) =
      shift (4229*e.val) (rotBlock medPos (medKind (pathSiteIsOdd (bondLeft e)))
        (rationalWeightedParent (rationalCentralWeightRoot medD))) :=
    rotBlock_exact hn (pathMediatorBlock e) _ medPos (medPos_exact e) _
  simp only [rationalPathParentXYZ, coeff_sum, Fintype.sum_sum_type, Fintype.sum_prod_type,
    rotatedParentData, H, M]
  have E (e : Fin (n-1)) :
      shift (4229*e.val) (edgeParent (pathSiteIsOdd (bondLeft e))) a =
        shift (4229*e.val) (rotBlock (auxPos false) (auxKind (pathSiteIsOdd (bondLeft e)) false)
          (rationalWeightedParent (fun j : Fin 63 => j.val+1))) a +
        (shift (4229*e.val) (rotBlock (auxPos true) (auxKind (pathSiteIsOdd (bondLeft e)) true)
          (rationalWeightedParent (fun j : Fin 63 => j.val+1))) a +
        shift (4229*e.val) (rotBlock medPos (medKind (pathSiteIsOdd (bondLeft e)))
          (rationalWeightedParent (rationalCentralWeightRoot medD))) a) := by
    unfold edgeParent
    rw [shift_add,shift_add]
  simp only [E,Finset.sum_add_distrib,Fintype.sum_bool]
  ring

private theorem siteContact_decomposition {n : ℕ} (hn : 1≤n) (e : Fin (n-1)) (r : Bool) (s : PartIXYZScales)
    (a : PartIXYZAddress) :
    let odd := pathSiteIsOdd (bondLeft e)
    let o := if r then !odd else odd
    let d := s.drive o
    coeff ((rationalPathSiteContact hn e r d).scale (1/d^127)) a =
      shift (4229*e.val) (combine s.weight (edgeSiteTerms odd r)) a +
      shift (4229*(e.val + if r then 1 else 0)) (combine s.weight (dataIncidence o)) a := by
  intro odd o d
  let base := 4229*e.val
  let dst := 4229*(e.val + if r then 1 else 0)
  have A : coeff (rationalPathRotatedBlock hn (pathAuxContactBlock e r) (rationalLongitudinalXYZ siteSquareFieldsRat)) =
      shift base (siteAuxSquare odd r) := by
    rw [rotBlock_exact hn (pathAuxContactBlock e r) base (auxPos r) (auxPos_exact e r), auxKind_exact]
    rfl
  have D : coeff (rationalPathRotatedBlock hn (pathDataContactBlock e r) rationalDataContactSquare) =
      shift dst (dataSquare o) := by
    have hh : ∀ j : Fin 7, pathBlockQubitIndexRat (pathDataContactBlock e r) j=dst+dataPos j := by
      intro j
      cases r <;> simp only [pathContactSite, Bool.false_eq_true, ite_true, ite_false, bondLeft, bondRight, dst, Nat.add_zero,
        pathBlockQubitIndexRat, dataPos]
    rw [rotBlock_exact hn (pathDataContactBlock e r) dst dataPos hh, siteKind_contact]
    rfl
  have J (axis : PauliAxis) (q : ℚ) :
      coeff (rationalXYZBond (rationalPathDataAuxBond hn e r)
        (cliffordPerm (pathBlockKind (pathDataContactBlock e r)) axis).axis q) =
      shift base (oneBond (if r then 4228 else 6) (cliffordPerm (auxKind odd r) axis).axis q) := by
    rw [siteKind_contact]
    exact oneBond_exact _ base _ (contactAddr_exact hn e r) _ _
  have F (axis : PauliAxis) (q : ℚ) :
      coeff (rationalPathRotatedField hn (pathAuxContactBlock e r) 0 axis q) =
      shift base (rotField (auxPos r 0) (auxKind odd r) axis q) := by
    rw [rotField_exact hn (pathAuxContactBlock e r) 0 base _ (auxPos_exact e r 0), auxKind_exact]
  have hD : shift dst (dataSquare o) a =
      onlyScalar ((dataSquare o) .scalar) a + shift dst (removeScalar (dataSquare o)) a := by
    conv_lhs => rw [scalarSplit (dataSquare o), shift_add, onlyScalar_shift]
  simp only [rationalPathSiteContact,coeff_add,coeff_scale,A,D,J,F,
    sumAdd,edgeSiteTerms,dataIncidence,combine,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
  rw [show (4229*e.val) = base from rfl, show (4229*(e.val+if r then 1 else 0)) = dst from rfl,
    hD, onlyScalar_shift]
  simp only [PartIXYZScales.weight, siteAuxLinear]
  simp only [shift_add]
  dsimp only [d,o]
  ring

private theorem mediatorSector_decomposition {n : ℕ} (hn : 1≤n) (e : Fin (n-1)) (s : PartIXYZScales)
    (a : PartIXYZAddress) :
    let τ := s.mediatorDrive
    let β := s.mediatorAxis
    let odd := pathSiteIsOdd (bondLeft e)
    coeff ((rationalPathMediatorSector hn β τ e
      (rationalFieldPairScale (τ^2) (mediatorOuterFieldsRat 1))
      (rationalFieldPairScale (τ^2) (mediatorOuterFieldsRat β)) mediatorSquareFieldsRat).scale (1/τ^8191)) a =
      shift (4229*e.val) (combine s.weight (edgeMediatorTerms β odd)) a := by
  intro τ β odd
  let base := 4229*e.val
  have A (r : Bool) (f : ℚ × (Fin 63 → ℚ)) :
      coeff (rationalPathRotatedBlock hn (pathAuxContactBlock e r) (rationalLongitudinalXYZ
        (rationalFieldPairScale (τ^2) f))) =
      fun a => τ^2 * shift base (rotBlock (auxPos r) (auxKind odd r) (rationalLongitudinalXYZ f)) a := by
    rw [weightedLongitudinal hn (pathAuxContactBlock e r) base (auxPos r) (auxPos_exact e r),auxKind_exact]
  have C : coeff (rationalPathRotatedBlock hn (pathMediatorBlock e) (rationalLongitudinalXYZ mediatorSquareFieldsRat)) =
      shift base (mediatorSquareCenter odd) :=
    rotBlock_exact hn (pathMediatorBlock e) base medPos (medPos_exact e) _
  have F (i : Fin medD) (axis : PauliAxis) :
      coeff (rationalPathRotatedField hn (pathMediatorBlock e) i axis 2) =
      shift base (rotField (medPos i) (medKind odd) axis 2) :=
    rotField_exact hn (pathMediatorBlock e) i base (medPos i) (medPos_exact e i) _ _
  have L : (rationalPathMediatorLeftBond hn e).val = base+69 := by
    rw [show (rationalPathMediatorLeftBond hn e).val =
        pathBlockQubitIndexRat (pathAuxContactBlock e false) (Fin.last 62) from rfl,auxPos_exact]
    rfl
  have R : (rationalPathMediatorRightBond hn e).val = base+4165 := by
    rw [show (rationalPathMediatorRightBond hn e).val =
        pathBlockQubitIndexRat (pathMediatorBlock e) (Fin.last 4095) from rfl,medPos_exact]
    rfl
  simp only [rationalPathMediatorSector,coeff_add,coeff_scale,A,C,F,oneBond_exact _ base 69 L,
    oneBond_exact _ base 4165 R]
  rw [show 4229*e.val = base from rfl]
  simp only [edgeMediatorTerms,sumAdd,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
    PartIXYZScales.weight,mediatorLinearRight,mediatorLinearLeft,mediatorSquareOuter,shift_add,
    show medPos (0 : Fin medD)=70 from rfl, show medPos (Fin.last 4095)=4165 from rfl]
  dsimp only [τ,β,odd]
  unfold mediatorLinearRight mediatorLinearLeft mediatorSquareOuter
  simp only [shift_add]
  ring

private theorem mediatorReadout_decomposition {n : ℕ} (hn : 1≤n) (τ : ℚ) (e : Fin (n-1)) (u : Fin medD → ℚ) :
    coeff (rationalPathRotatedBlock hn (pathMediatorBlock e) (rationalLongitudinalXYZ (mediatorPhysicalFieldsRat τ u))) =
      shift (4229*e.val) (edgeReadout τ u) := by
  rw [rotBlock_exact hn (pathMediatorBlock e) _ medPos (medPos_exact e)]
  exact congrArg (shift (4229*e.val)) (readoutRotated (pathSiteIsOdd (bondLeft e)) _)

private def edgeTemplate (s : PartIXYZScales) (odd : Bool) (u : Fin medD → ℚ) : Template :=
  fun a => combine s.weight (edgeTerms s.mediatorAxis odd) a + edgeReadout s.mediatorDrive u a

private theorem pathDecomposition {n : ℕ} (hn : 1≤n) (Δ : ℕ) (s : PartIXYZScales) (hΔ : s.penalty = Δ)
    (u : Fin (n-1) → Fin medD → ℚ) (a : PartIXYZAddress) :
    let odd := fun e : Fin (n-1) => pathSiteIsOdd (bondLeft e)
    coeff (rationalPathXYZ hn Δ s.oddDrive s.evenDrive s.mediatorDrive s.mediatorAxis u) a =
      (∑ i : Fin n, s.penalty * shift (4229*i.val) (dataParent (pathSiteIsOdd i)) a) +
      (∑ e, shift (4229*e.val) (edgeTemplate s (odd e) (u e)) a) +
      (∑ e, shift (4229*e.val) (combine s.weight (dataIncidence (odd e))) a) +
      (∑ e, shift (4229*(e.val+1)) (combine s.weight (dataIncidence (!odd e))) a) := by
  intro odd
  have E (e : Fin (n-1)) :
      shift (4229*e.val) (edgeTemplate s (odd e) (u e)) a =
      s.penalty * shift (4229*e.val) (edgeParent (odd e)) a +
      shift (4229*e.val) (combine s.weight (edgeSiteTerms (odd e) false)) a +
      shift (4229*e.val) (combine s.weight (edgeSiteTerms (odd e) true)) a +
      shift (4229*e.val) (combine s.weight (edgeMediatorTerms s.mediatorAxis (odd e))) a +
      shift (4229*e.val) (edgeReadout s.mediatorDrive (u e)) a := by
    unfold edgeTemplate edgeTerms
    have H (x : PartIXYZWeight × Template) (xs : WeightedTemplates) :
        combine s.weight (x::xs) = fun a => s.weight x.1*x.2 a+combine s.weight xs a := rfl
    simp only [H,shift_add,shift_scale,PartIXYZScales.weight,combine_append]
    ring
  have hs (e : Fin (n-1)) (r : Bool) :
      coeff ((rationalPathSiteContact hn e r
        (if pathSiteIsOdd (pathContactSite e r) then s.oddDrive else s.evenDrive)).scale
        (1/(if pathSiteIsOdd (pathContactSite e r) then s.oddDrive else s.evenDrive)^127)) a =
      shift (4229*e.val) (combine s.weight (edgeSiteTerms (odd e) r)) a +
      shift (4229*(e.val+if r then 1 else 0))
        (combine s.weight (dataIncidence (if r then !(odd e) else odd e))) a := by
    have hp : pathSiteIsOdd (pathContactSite e r) = if r then !(odd e) else odd e := by
      cases r <;> simp only [pathContactSite,pathSiteIsOdd_right,odd,Bool.false_eq_true,ite_true,ite_false]
    simpa only [hp,PartIXYZScales.drive,odd] using siteContact_decomposition hn e r s a
  have hm :
      (1/s.mediatorDrive^8191)*coeff (rationalPathMediatorSquares hn s.mediatorAxis s.mediatorDrive) a =
      ∑ e, shift (4229*e.val) (combine s.weight (edgeMediatorTerms s.mediatorAxis (odd e))) a := by
    simp only [rationalPathMediatorSquares,coeff_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => by simpa only [coeff_scale,odd] using mediatorSector_decomposition hn e s a
  simp only [rationalPathXYZ,coeff_add,coeff_scale,parentDecomposition,hm,rationalPathSitePenalty,
    coeff_sum,Fintype.sum_prod_type,Fintype.sum_bool,hs,ite_true,Bool.false_eq_true,ite_false,Nat.add_zero,
    rationalPathMediatorReadout,mediatorReadout_decomposition,E,
    ← hΔ,mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  dsimp only [odd]
  ring

private theorem chunk_decompose (s : PartIXYZScales) (o prev next : Bool) (R : Template) (a : PartIXYZAddress) :
    physicalChunk s o prev next R a = s.penalty*dataParent o a +
      (if next then combine s.weight (edgeTerms s.mediatorAxis o) a + R a else 0) +
      (if next then combine s.weight (dataIncidence o) a else 0) +
      (if prev then combine s.weight (dataIncidence o) a else 0) := by
  cases prev <;> cases next <;>
    simp only [physicalChunk,chunkTerms,Bool.false_eq_true,ite_true,ite_false,List.nil_append,List.append_nil,
      combine, List.map_cons,List.map_append,List.map_nil,List.sum_cons,List.sum_append,List.sum_nil,
      PartIXYZScales.weight] <;> ring

/-- Position `4229*j+k` uses only the generated readout of chunk `j`,
and both data contacts are accounted for before rounding. -/
theorem pathChunk_slot {n : ℕ} (hn : 1≤n) (Δ : ℕ) (s : PartIXYZScales) (hΔ : s.penalty=Δ)
    (u : Fin (n-1) → Fin medD → ℚ) (j : Fin n) (k : Fin 4229) (field : Bool) (axis : PauliAxis) :
    coeff (rationalPathXYZ hn Δ s.oddDrive s.evenDrive s.mediatorDrive s.mediatorAxis u)
        (slot field (4229*j.val+k.val) axis) =
      let R := if h : j.val<n-1 then edgeReadout s.mediatorDrive (u ⟨j.val,h⟩) else fun _ => 0
      physicalChunk s (pathSiteIsOdd j) (decide (0<j.val)) (decide (j.val<n-1)) R (slot field k.val axis) := by
  rw [pathDecomposition hn Δ s hΔ u, chunk_decompose, ← Finset.mul_sum]
  have HP (i : Fin n) : supportedBelow 4229 (dataParent (pathSiteIsOdd i)) := rotBlock_support dataPos_bound _ _
  have P := sumShift_at 0 (fun i : Fin n => dataParent (pathSiteIsOdd i)) HP j.val k.val k.isLt field axis
  simp only [Nat.add_zero,Nat.sub_zero,Nat.zero_le,true_and,j.isLt,dite_true] at P
  rw [P]
  have hEdge := sumShift_at 0 (fun e : Fin (n-1) => edgeTemplate s (pathSiteIsOdd (bondLeft e)) (u e))
    (fun e => edge_support s _ (u e)) j.val k.val k.isLt field axis
  have hLeft := sumShift_at 0 (fun e : Fin (n-1) => combine s.weight (dataIncidence (pathSiteIsOdd (bondLeft e))))
    (fun e => dataIncidence_support s _) j.val k.val k.isLt field axis
  have hRight := sumShift_at 1 (fun e : Fin (n-1) => combine s.weight (dataIncidence (!pathSiteIsOdd (bondLeft e))))
    (fun e => dataIncidence_support s _) j.val k.val k.isLt field axis
  simp only [Nat.add_zero,Nat.sub_zero,true_and,Nat.zero_le] at hEdge hLeft
  rw [hEdge,hLeft,hRight]
  have hk : j.val<n := j.isLt
  have hPrev : 1≤j.val ∧ j.val-1<n-1 ↔ 0<j.val := by omega
  have leftEq (h : j.val<n-1) : bondLeft (⟨j.val,h⟩ : Fin (n-1))=j := Fin.ext rfl
  have rightEq (h : 1≤j.val ∧ j.val-1<n-1) : bondRight (⟨j.val-1,h.2⟩ : Fin (n-1)) = j := by
    apply Fin.ext
    change j.val-1+1=j.val
    omega
  by_cases hn' : j.val<n-1 <;> by_cases hp : 0<j.val <;>
    simp only [hn',hp,hPrev,dite_true,dite_false,decide_true,decide_false,Bool.false_eq_true,ite_true,ite_false,
      edgeTemplate,leftEq,← pathSiteIsOdd_right,rightEq]

/-- Every chunk contributes its unrounded scalar exactly once. -/
theorem pathChunk_scalar {n : ℕ} (hn : 1≤n) (Δ : ℕ) (s : PartIXYZScales) (hΔ : s.penalty=Δ)
    (u : Fin (n-1) → Fin medD → ℚ) :
    coeff (rationalPathXYZ hn Δ s.oddDrive s.evenDrive s.mediatorDrive s.mediatorAxis u) .scalar =
      (∑ e : Fin (n-1), physicalChunk s (pathSiteIsOdd (bondLeft e)) (decide (0<e.val)) true
        (edgeReadout s.mediatorDrive (u e)) .scalar) +
      physicalChunk s (pathSiteIsOdd (Fin.last (n-1))) true false (fun _ => 0) .scalar := by
  have hi (o : Bool) : combine s.weight (dataIncidence o) .scalar = 0 := by
    simp only [combine,dataIncidence,removeScalar,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,mul_zero,add_zero]
  have E (e : Fin (n-1)) :
      physicalChunk s (pathSiteIsOdd (bondLeft e)) (decide (0<e.val)) true (edgeReadout s.mediatorDrive (u e)) .scalar =
        s.penalty*dataParent (pathSiteIsOdd (bondLeft e)) .scalar +
        edgeTemplate s (pathSiteIsOdd (bondLeft e)) (u e) .scalar := by simp [chunk_decompose,hi,edgeTemplate]
  let eq : n-1+1=n := by omega
  let I : Fin (n-1+1) ≃ Fin n := (Fin.castOrderIso eq).toEquiv
  have Q (f : Fin n → ℚ) : (∑ i, f i) =
      (∑ e : Fin (n-1), f (bondLeft e)) + f (I (Fin.last (n-1))) := by
    rw [← Equiv.sum_comp I, Fin.sum_univ_castSucc]
    rfl
  rw [pathDecomposition hn Δ s hΔ u]
  simp only [shift,hi,Finset.sum_const_zero,add_zero,E,Finset.sum_add_distrib,chunk_decompose,
    Bool.false_eq_true,ite_false,ite_true]
  rw [Q (fun i => s.penalty*dataParent (pathSiteIsOdd i) .scalar)]
  have he : pathSiteIsOdd (I (Fin.last (n-1))) = pathSiteIsOdd (Fin.last (n-1)) := rfl
  rw [he]
  ring

end PartIXYZAddress

end QMA1D
