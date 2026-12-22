import QMA1D.PartILocalXYZ

/-! The fixed-size data, auxiliary and mediator coefficient templates. -/

namespace QMA1D

open PartIXYZAddress

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace PartIXYZAddress

abbrev Template := PartIXYZAddress → ℚ

def rotBlock {q : ℕ} (position : Fin q → ℕ) (kind : SubblockKind) (H : RationalXYZChain q) : Template :=
  let rot := cliffordPerm kind
  terms H.scalar
    (fun z : Fin (q-1) × PauliAxis => (min (position (bondLeft z.1)) (position (bondRight z.1)),(rot z.2).axis))
    (fun z => H.exchange z.1 z.2)
    (fun z : Fin q × PauliAxis => (position z.1,(rot z.2).axis))
    (fun z => H.field z.1 z.2 * ((rot z.2).sign : ℚ))

def rotField (position : ℕ) (kind : SubblockKind) (axis : PauliAxis) (h : ℚ) : Template :=
  let rot := cliffordPerm kind axis
  terms 0 (fun x : Empty => x.elim) (fun x => x.elim)
    (fun _ : Unit => (position,rot.axis)) (fun _ => h * (rot.sign : ℚ))

def oneBond (position : ℕ) (axis : PauliAxis) (J : ℚ) : Template :=
  terms 0 (fun _ : Unit => (position,axis)) (fun _ => J) (fun x : Empty => x.elim) (fun x => x.elim)

def removeScalar (F : Template) : Template
  | .scalar => 0
  | x => F x

def onlyScalar (c : ℚ) : Template
  | .scalar => c
  | _ => 0

theorem scalarSplit (F : Template) : F = fun a => onlyScalar (F .scalar) a + removeScalar F a := by
  funext a
  cases a <;> simp only [onlyScalar,removeScalar,add_zero,zero_add]

theorem onlyScalar_shift (base : ℕ) (c : ℚ) : shift base (onlyScalar c) = onlyScalar c := by
  funext a
  cases a <;> simp only [shift,onlyScalar,ite_self]

theorem rotBlock_support {q size : ℕ} {pos : Fin q → ℕ} (h : ∀ i, pos i<size)
    (kind : SubblockKind) (H : RationalXYZChain q) : supportedBelow size (rotBlock pos kind H) :=
  terms_support _ _ _ _ _ _
    (fun z => (min_le_left _ _).trans_lt (h (bondLeft z.1))) (fun z => h z.1)

theorem rotField_support {size j : ℕ} (h : j<size) (kind : SubblockKind) (axis : PauliAxis) (v : ℚ) :
    supportedBelow size (rotField j kind axis v) := terms_support _ _ _ _ _ _ (fun x => x.elim) (fun _ => h)

theorem oneBond_support {size j : ℕ} (h : j<size) (axis : PauliAxis) (v : ℚ) :
    supportedBelow size (oneBond j axis v) := terms_support _ _ _ _ _ _ (fun _ => h) (fun x => x.elim)

theorem onlyScalar_support (size : ℕ) (v : ℚ) : supportedBelow size (onlyScalar v) := by
  intro b j a _
  cases b <;> rfl

theorem removeScalar_support {size : ℕ} {F : Template} (h : supportedBelow size F) :
    supportedBelow size (removeScalar F) := by
  intro b j a hj
  cases b <;> exact h _ _ _ hj

theorem support_add {size : ℕ} {F G : Template} (hf : supportedBelow size F) (hg : supportedBelow size G) :
    supportedBelow size (fun a => F a + G a) := by
  intro b j a h
  change F (slot b j a)+G (slot b j a)=0
  rw [hf b j a h,hg b j a h,add_zero]

theorem support_scale {size : ℕ} {F : Template} (h : supportedBelow size F) (v : ℚ) :
    supportedBelow size (fun a => v * F a) := by
  intro b j a hj
  change v*F (slot b j a)=0
  rw [h b j a hj,mul_zero]

theorem rotBlock_exact {n : ℕ} (hn : 1≤n) (b : PathParentBlock n) (base : ℕ)
    (pos : Fin (pathParentBlockLength b) → ℕ)
    (hx : ∀ j, pathBlockQubitIndexRat b j=base+pos j)
    (H : RationalXYZChain (pathParentBlockLength b)) :
    coeff (rationalPathRotatedBlock hn b H) = shift base (rotBlock pos (pathBlockKind b) H) := by
  unfold rationalPathRotatedBlock rotBlock
  rw [coeff_terms,shift_terms]
  have hBond (j : Fin (pathParentBlockLength b-1)) :
      (pathBlockBondRat hn b j).val = base+min (pos (bondLeft j)) (pos (bondRight j)) := by
    change min (pathBlockQubitIndexRat b (bondLeft j)) (pathBlockQubitIndexRat b (bondRight j)) = _
    rw [hx,hx]
    omega
  have hSite (j : Fin (pathParentBlockLength b)) : (pathBlockQubitRat hn b j).val = base+pos j := hx j
  simp only [hBond,hSite]

theorem rotField_exact {n : ℕ} (hn : 1≤n) (b : PathParentBlock n) (j : Fin (pathParentBlockLength b))
    (base pos : ℕ) (hj : pathBlockQubitIndexRat b j = base+pos) (a : PauliAxis) (c : ℚ) :
    coeff (rationalPathRotatedField hn b j a c) = shift base (rotField pos (pathBlockKind b) a c) := by
  unfold rationalPathRotatedField rotField
  rw [coeff_terms,shift_terms]
  have he : (pathBlockQubitRat hn b j).val = base+pos := hj
  congr 1
  · funext x; exact x.elim
  · simp only [he]

theorem oneBond_exact {n : ℕ} (j : Fin (n-1)) (base pos : ℕ) (hj : j.val=base+pos) (a : PauliAxis) (c : ℚ) :
    coeff (rationalXYZBond j a c) = shift base (oneBond pos a c) := by
  unfold rationalXYZBond oneBond
  rw [coeff_terms,shift_terms]
  congr 1
  · simp only [hj]
  · funext x; exact x.elim

def siteKind (odd : Bool) : SubblockKind := if odd then .oddSite else .evenSite

def medKind (odd : Bool) : SubblockKind := if odd then .oddMed else .evenMed

def auxKind (odd right : Bool) : SubblockKind := siteKind (if right then !odd else odd)

def dataPos (j : Fin 7) : ℕ := j.val

def medPos (j : Fin medD) : ℕ := 70+j.val

def auxPos (right : Bool) (j : Fin 63) : ℕ :=
  if right then 4166+j.rev.val else 7+j.val

theorem dataPos_bound (i : Fin 7) : dataPos i < 4229 := by unfold dataPos; have := i.isLt; omega

theorem medPos_bound (i : Fin medD) : medPos i < 4229 := by
  unfold medPos
  have h : i.val < 4096 := i.isLt
  omega

theorem auxPos_bound (right : Bool) (i : Fin 63) : auxPos right i < 4229 := by
  cases right
  · have := i.isLt
    simp only [auxPos,Bool.false_eq_true,ite_false]
    omega
  · have := i.rev.isLt
    simp only [auxPos,ite_true]
    omega

theorem dataPos_exact {n : ℕ} (i : Fin n) (j : Fin 7) :
    pathBlockQubitIndexRat (.inl i) j = 4229*i.val+dataPos j := rfl

theorem medPos_exact {n : ℕ} (e : Fin (n-1)) (j : Fin medD) :
    pathBlockQubitIndexRat (pathMediatorBlock e) j = 4229*e.val+medPos j := by
  change 4229*e.val+70+j.val = _
  simp only [medPos,Nat.add_assoc]

theorem auxPos_exact {n : ℕ} (e : Fin (n-1)) (right : Bool) (j : Fin 63) :
    pathBlockQubitIndexRat (pathAuxContactBlock e right) j = 4229*e.val+auxPos right j := by
  cases right <;> simp only [pathBlockQubitIndexRat,auxPos,Bool.false_eq_true,ite_true,ite_false,Nat.add_assoc]

theorem auxKind_exact {n : ℕ} (e : Fin (n-1)) (right : Bool) :
    pathBlockKind (pathAuxContactBlock e right) = auxKind (pathSiteIsOdd (bondLeft e)) right := by
  cases right <;> simp only [pathBlockKind,auxKind,siteKind,Bool.false_eq_true,ite_true,ite_false,pathSiteIsOdd_right]

theorem siteKind_contact {n : ℕ} (e : Fin (n-1)) (right : Bool) :
    pathBlockKind (pathDataContactBlock e right) = auxKind (pathSiteIsOdd (bondLeft e)) right := by
  cases right <;>
    simp only [pathBlockKind,pathContactSite,auxKind,siteKind,Bool.false_eq_true,ite_true,ite_false,pathSiteIsOdd_right]

theorem contactAddr_exact {n : ℕ} (hn : 1≤n) (e : Fin (n-1)) (s : Bool) :
    (rationalPathDataAuxBond hn e s).val = 4229*e.val+(if s then 4228 else 6) := by
  cases s
  · change min (4229*e.val+7+0) (4229*e.val+6) = 4229*e.val+6
    omega
  · change min (4229*e.val+4166+62) (4229*(e.val+1)+0) = 4229*e.val+4228
    omega

def dataParent (odd : Bool) : Template := rotBlock dataPos (siteKind odd) rationalDataParent

def dataSquare (odd : Bool) : Template := rotBlock dataPos (siteKind odd) rationalDataContactSquare

def edgeParent (odd : Bool) : Template := fun a =>
  rotBlock (auxPos false) (auxKind odd false) (rationalWeightedParent (fun j : Fin 63 => j.val+1)) a +
  (rotBlock (auxPos true) (auxKind odd true) (rationalWeightedParent (fun j : Fin 63 => j.val+1)) a +
    rotBlock medPos (medKind odd) (rationalWeightedParent (rationalCentralWeightRoot medD)) a)

def siteAuxSquare (odd right : Bool) : Template :=
  rotBlock (auxPos right) (auxKind odd right) (rationalLongitudinalXYZ siteSquareFieldsRat)

def siteAuxLinear (odd right : Bool) : Template :=
  let kind := auxKind odd right
  let F (a : PauliAxis) := rotField (auxPos right 0) kind a
  let J (a : PauliAxis) := oneBond (if right then 4228 else 6) (cliffordPerm kind a).axis
  fun a => (F .X 2 a + J .X (5/4) a) + (F .Y 1 a + J .Y (3/4) a)

def mediatorSquareCenter (odd : Bool) : Template :=
  rotBlock medPos (medKind odd) (rationalLongitudinalXYZ mediatorSquareFieldsRat)

def mediatorSquareOuter (β : ℚ) (odd : Bool) : Template := fun a =>
  rotBlock (auxPos false) (auxKind odd false) (rationalLongitudinalXYZ (mediatorOuterFieldsRat 1)) a +
  rotBlock (auxPos true) (auxKind odd true) (rationalLongitudinalXYZ (mediatorOuterFieldsRat β)) a

def mediatorLinearLeft (odd : Bool) : Template := fun a =>
  rotField 70 (medKind odd) .X 2 a + oneBond 69 (if odd then .X else .Y) 1 a

def mediatorLinearRight (odd : Bool) : Template := fun a =>
  rotField 4165 (medKind odd) .Y 2 a + oneBond 4165 (if odd then .Y else .X) (if odd then 1 else -1) a

/-- Only the mediator Z slots and scalar receive an instance-dependent readout contribution. -/
def mediatorReadout (scalar : ℚ) (Z : Fin medD → ℚ) : Template
  | .scalar => scalar
  | .exchange _ _ => 0
  | .field j a => if hj : 70≤j ∧ j-70<medD then if a=.Z then Z ⟨j-70,hj.2⟩ else 0 else 0

theorem mediatorReadout_support (c : ℚ) (Z : Fin medD → ℚ) : supportedBelow 4229 (mediatorReadout c Z) := by
  intro b j a h
  cases b
  · rfl
  · change (if hj : 70≤j ∧ j-70<medD then _ else _) = _
    have hh : ¬ (70≤j ∧ j-70<medD) := by intro h'; have : j-70<4096 := h'.2; omega
    rw [dif_neg hh]

end PartIXYZAddress

end QMA1D
