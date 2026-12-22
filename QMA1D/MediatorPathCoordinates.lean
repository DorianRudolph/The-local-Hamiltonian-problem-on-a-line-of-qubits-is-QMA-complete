import QMA1D.PathBonds
import QMA1D.MediatorProducts

/-! Regroup the two auxiliaries of each edge into its mediator sector. -/

namespace QMA1D

noncomputable section

abbrev PathMediatorRungs (n : ℕ) := Fin (n - 1) → Fin (medD + 1)

abbrev PathMediatorSectors (n : ℕ) := SpinConfig 8 n × (Fin (n - 1) → Fin medD)
abbrev PathGroupedSiteCoordinates (n : ℕ) := MediatorConfigurations (SpinConfig 8 n) (Fin (n - 1)) medD
abbrev PathClusterCoordinates (n : ℕ) :=
  MediatorConfigurations (SpinConfig 8 n) (Fin (n - 1)) (medD * (medD + 1))

def pathIncomingEdge {n : ℕ} (j : Fin n) (h : 0 < j.val) : Fin (n - 1) :=
  ⟨j.val - 1, by have := j.isLt; omega⟩

def pathOutgoingEdge {n : ℕ} (j : Fin n) (h : j.val + 1 < n) : Fin (n - 1) :=
  ⟨j.val, by omega⟩

theorem incoming_endpoint {n : ℕ} (j : Fin n) (h : 0 < j.val) :
    bondRight (pathIncomingEdge j h) = j := by
  apply Fin.ext
  change j.val - 1 + 1 = j.val
  omega

theorem outgoing_endpoint {n : ℕ} (j : Fin n) (h : j.val + 1 < n) :
    bondLeft (pathOutgoingEdge j h) = j := Fin.ext rfl

private theorem incoming_at_bond {n : ℕ} (e : Fin (n - 1)) (h : 0 < (bondRight e).val) :
    pathIncomingEdge (bondRight e) h = e := by
  apply Fin.ext
  change e.val + 1 - 1 = e.val
  omega

private theorem outgoing_at_bond {n : ℕ} (e : Fin (n - 1)) (h : (bondLeft e).val + 1 < n) :
    pathOutgoingEdge (bondLeft e) h = e := Fin.ext rfl

private theorem incoming_exists {n : ℕ} (e : Fin (n - 1)) : 0 < (bondRight e).val := by
  change 0 < e.val + 1
  omega

private theorem outgoing_exists {n : ℕ} (e : Fin (n - 1)) : (bondLeft e).val + 1 < n := by
  change e.val + 1 < n
  have := e.isLt
  omega

/-- The two auxiliary labels in physical left-to-right order. -/
def pathEdgeLabels {n : ℕ} (x : PathSiteConfig n) (e : Fin (n - 1)) : Fin 64 × Fin 64 :=
  ((pathSitePort (bondLeft e)).coordinateAux true (x (bondLeft e)),
    (pathSitePort (bondRight e)).coordinateAux false (x (bondRight e)))

def pathEdgeSector {n : ℕ} (x : PathSiteConfig n) (e : Fin (n - 1)) : Fin medD :=
  finProdFinEquiv (pathEdgeLabels x e)

def pathGatherSectors {n : ℕ} (x : PathSiteConfig n) : PathMediatorSectors n :=
  (fun j => (pathSitePort j).coordinateData (x j), pathEdgeSector x)

private def packSiteCoordinates : (p : SitePort) → Bool → Fin 8 → Fin 64 → Fin 64 → p.Index
  | .single, atFirst, d, l, r => (if atFirst then r else l, d)
  | .first, _, d, l, r | .second, _, d, l, r => (l, r, d)

private theorem pack_data (p : SitePort) (b : Bool) (d : Fin 8) (l r : Fin 64) :
    p.coordinateData (packSiteCoordinates p b d l r) = d := by cases p <;> rfl

private theorem pack_left (p : SitePort) (b : Bool) (d : Fin 8) (l r : Fin 64)
    (hb : p = .single → b = false) :
    p.coordinateAux false (packSiteCoordinates p b d l r) = l := by
  cases p
  · have h := hb rfl
    subst b
    rfl
  · rfl
  · rfl

private theorem pack_right (p : SitePort) (b : Bool) (d : Fin 8) (l r : Fin 64)
    (hb : p = .single → b = true) :
    p.coordinateAux true (packSiteCoordinates p b d l r) = r := by
  cases p
  · have h := hb rfl
    subst b
    rfl
  · rfl
  · rfl

private theorem repack_first (p : SitePort) (hp : p = .single) (x : p.Index) (l : Fin 64) :
    packSiteCoordinates p true (p.coordinateData x) l (p.coordinateAux true x) = x := by
  subst p
  cases x
  rfl

private theorem repack_last (p : SitePort) (hp : p = .single) (x : p.Index) (r : Fin 64) :
    packSiteCoordinates p false (p.coordinateData x) (p.coordinateAux false x) r = x := by
  subst p
  cases x
  rfl

private theorem repack_interior (p : SitePort) (hp : p = .first) (b : Bool) (x : p.Index) :
    packSiteCoordinates p b (p.coordinateData x) (p.coordinateAux false x) (p.coordinateAux true x) = x := by
  subst p
  rcases x with ⟨l, r, d⟩
  rfl

private def pathIncomingLabel {n : ℕ} (u : Fin (n - 1) → Fin medD) (j : Fin n) : Fin 64 :=
  if h : 0 < j.val then ((finProdFinEquiv : Fin 64 × Fin 64 ≃ Fin medD).symm (u (pathIncomingEdge j h))).2 else 0

private def pathOutgoingLabel {n : ℕ} (u : Fin (n - 1) → Fin medD) (j : Fin n) : Fin 64 :=
  if h : j.val + 1 < n then ((finProdFinEquiv : Fin 64 × Fin 64 ≃ Fin medD).symm (u (pathOutgoingEdge j h))).1 else 0

def pathScatterSectors {n : ℕ} (x : PathMediatorSectors n) : PathSiteConfig n :=
  fun j => packSiteCoordinates (pathSitePort j) (decide (j.val = 0)) (x.1 j)
    (pathIncomingLabel x.2 j) (pathOutgoingLabel x.2 j)

private theorem incoming_gather {n : ℕ} (x : PathSiteConfig n) (j : Fin n) (hj : 0 < j.val) :
    pathIncomingLabel (pathGatherSectors x).2 j = (pathSitePort j).coordinateAux false (x j) := by
  rw [pathIncomingLabel, dite_eq_left hj]
  simp only [pathGatherSectors, pathEdgeSector, Equiv.symm_apply_apply, pathEdgeLabels]
  exact congrArg (fun k => (pathSitePort k).coordinateAux false (x k)) (incoming_endpoint j hj)

private theorem outgoing_gather {n : ℕ} (x : PathSiteConfig n) (j : Fin n) (hj : j.val + 1 < n) :
    pathOutgoingLabel (pathGatherSectors x).2 j = (pathSitePort j).coordinateAux true (x j) := by
  rw [pathOutgoingLabel, dite_eq_left hj]
  simp only [pathGatherSectors, pathEdgeSector, Equiv.symm_apply_apply, pathEdgeLabels]
  exact congrArg (fun k => (pathSitePort k).coordinateAux true (x k)) (outgoing_endpoint j hj)

theorem pathScatter_gather {n : ℕ} (hn : 2 ≤ n) (x : PathSiteConfig n) :
    pathScatterSectors (pathGatherSectors x) = x := by
  funext j
  unfold pathScatterSectors
  by_cases h₀ : j.val = 0
  · have hj : j.val + 1 < n := by omega
    rw [outgoing_gather x j hj, decide_eq_true h₀]
    exact repack_first _ (pathSitePort_endpoint j (Or.inl h₀)) (x j) _
  · have hj : 0 < j.val := by omega
    rw [incoming_gather x j hj, decide_eq_false h₀]
    by_cases hlast : j.val + 1 = n
    · exact repack_last _ (pathSitePort_endpoint j (Or.inr hlast)) (x j) _
    · have hOut : j.val + 1 < n := by have := j.isLt; omega
      rw [outgoing_gather x j hOut]
      exact repack_interior _ (pathSitePort_interior j (by simp [h₀, hlast])) false (x j)

private theorem pathSitePort_single_implies_endpoint {n : ℕ} (j : Fin n) (h : pathSitePort j = .single) :
    j.val = 0 ∨ j.val + 1 = n := by
  by_contra h'
  rw [pathSitePort_interior j h'] at h
  contradiction

private theorem scatter_at_left {n : ℕ} (z : PathMediatorSectors n) (e : Fin (n - 1)) :
    (pathSitePort (bondLeft e)).coordinateAux true (pathScatterSectors z (bondLeft e)) =
      ((finProdFinEquiv : Fin 64 × Fin 64 ≃ Fin medD).symm (z.2 e)).1 := by
  have he := outgoing_exists e
  unfold pathScatterSectors
  rw [pack_right]
  · rw [pathOutgoingLabel, dite_eq_left he, outgoing_at_bond]
  · intro h
    have hEnd := pathSitePort_single_implies_endpoint _ h
    exact decide_eq_true (hEnd.resolve_right (by omega))

private theorem scatter_at_right {n : ℕ} (z : PathMediatorSectors n) (e : Fin (n - 1)) :
    (pathSitePort (bondRight e)).coordinateAux false (pathScatterSectors z (bondRight e)) =
      ((finProdFinEquiv : Fin 64 × Fin 64 ≃ Fin medD).symm (z.2 e)).2 := by
  have he := incoming_exists e
  unfold pathScatterSectors
  rw [pack_left]
  · rw [pathIncomingLabel, dite_eq_left he, incoming_at_bond]
  · intro _
    exact decide_eq_false (by omega)

theorem pathGather_scatter {n : ℕ} (z : PathMediatorSectors n) :
    pathGatherSectors (pathScatterSectors z) = z := by
  apply Prod.ext
  · funext j
    exact pack_data _ _ _ _ _
  · funext e
    simp only [pathGatherSectors, pathEdgeSector, pathEdgeLabels, scatter_at_left, scatter_at_right,
      Prod.eta, Equiv.apply_symm_apply]

def pathSectorEquiv {n : ℕ} (hn : 2 ≤ n) : PathSiteConfig n ≃ PathMediatorSectors n where
  toFun := pathGatherSectors
  invFun := pathScatterSectors
  left_inv := pathScatter_gather hn
  right_inv := pathGather_scatter

/-- Regroup the site basis into the data register and one encoded sector per edge. -/
def pathGroupedSiteEquiv {n : ℕ} (hn : 2 ≤ n) : PathSiteConfig n ≃ PathGroupedSiteCoordinates n :=
  (pathSectorEquiv hn).trans
    (Equiv.piOptionEquivProd (β := MediatorFiber (SpinConfig 8 n) medD)).symm

theorem pathGroupedSiteEquiv_none {n : ℕ} (hn : 2 ≤ n) (x : PathSiteConfig n) :
    pathGroupedSiteEquiv hn x none = fun j => (pathSitePort j).coordinateData (x j) := rfl

theorem pathGroupedSiteEquiv_some {n : ℕ} (hn : 2 ≤ n) (x : PathSiteConfig n) (e : Fin (n - 1)) :
    pathGroupedSiteEquiv hn x (some e) = pathEdgeSector x e := rfl

private def appendMediatorRungs (n : ℕ) :
    (PathMediatorSectors n × PathMediatorRungs n) ≃
      (SpinConfig 8 n × (Fin (n - 1) → Fin (medD * (medD + 1)))) where
  toFun x := (x.1.1, fun e => finProdFinEquiv (x.1.2 e, x.2 e))
  invFun y := ((y.1, fun e => (finProdFinEquiv.symm (y.2 e)).1), fun e => (finProdFinEquiv.symm (y.2 e)).2)
  left_inv x := by
    rcases x with ⟨⟨d, labels⟩, rungs⟩
    simp only [Equiv.symm_apply_apply]
  right_inv y := by
    rcases y with ⟨d, levels⟩
    simp only [Prod.eta, Equiv.apply_symm_apply]

/-- Include the mediator rungs in the regrouping of the parent-code product. -/
def pathClusterEquiv {n : ℕ} (hn : 2 ≤ n) :
    (PathSiteConfig n × PathMediatorRungs n) ≃ PathClusterCoordinates n :=
  ((pathSectorEquiv hn).prodCongr (Equiv.refl _)).trans
    ((appendMediatorRungs n).trans
      (Equiv.piOptionEquivProd (β := MediatorFiber (SpinConfig 8 n) (medD * (medD + 1)))).symm)

theorem pathClusterEquiv_none {n : ℕ} (hn : 2 ≤ n) (x : PathSiteConfig n)
    (rungs : PathMediatorRungs n) :
    pathClusterEquiv hn (x, rungs) none = pathGroupedSiteEquiv hn x none := rfl

theorem pathClusterEquiv_some {n : ℕ} (hn : 2 ≤ n) (x : PathSiteConfig n)
    (rungs : PathMediatorRungs n) (e : Fin (n - 1)) :
    pathClusterEquiv hn (x, rungs) (some e) = mediatorSectorIndex (pathEdgeLabels x e, rungs e) := rfl

/-- The passive data register and the mediator clusters incident to a site. -/
def pathIncidentSupport {n : ℕ} (i : Fin n) : Option (Fin (n - 1)) → Prop
  | none => True
  | some e => bondLeft e = i ∨ bondRight e = i

instance {n : ℕ} (i : Fin n) : DecidablePred (pathIncidentSupport i) := by
  intro j
  cases j with
  | none => exact isTrue trivial
  | some e =>
    change Decidable (bondLeft e = i ∨ bondRight e = i)
    infer_instance

theorem pathIncidentSupport_card_le {n : ℕ} (i : Fin n) :
    Fintype.card {j // pathIncidentSupport i j} ≤ 3 := by
  let f : Option (Fin (n - 1)) → Fin 3
    | none => 0
    | some e => if bondLeft e = i then 1 else 2
  have hf : Function.Injective (fun j : {j // pathIncidentSupport i j} => f j.val) := by
    rintro ⟨_ | e, he⟩ ⟨_ | d, hd⟩ h
    · rfl
    · change (0 : Fin 3) = (if bondLeft d = i then 1 else 2) at h
      split at h <;> contradiction
    · change (if bondLeft e = i then 1 else 2) = (0 : Fin 3) at h
      split at h <;> contradiction
    · change (if bondLeft e = i then 1 else 2) = (if bondLeft d = i then 1 else 2) at h
      apply Subtype.ext
      apply congrArg some
      change bondLeft e = i ∨ bondRight e = i at he
      change bondLeft d = i ∨ bondRight d = i at hd
      split at h <;> split at h
      · rename_i heL hdL
        have hL := congrArg Fin.val (heL.trans hdL.symm)
        exact Fin.ext hL
      · contradiction
      · contradiction
      · rename_i heL hdL
        have hR := congrArg Fin.val ((he.resolve_left heL).trans (hd.resolve_left hdL).symm)
        change e.val + 1 = d.val + 1 at hR
        exact Fin.ext (Nat.succ.inj hR)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ hf

set_option maxRecDepth 8192 in
/-- Recovering a site coordinate only reads the data register and its incident clusters. -/
theorem pathClusterEquiv_symm_site_eq_of_support {n : ℕ} (hn : 2 ≤ n) (i : Fin n)
    (y z : PathClusterCoordinates n) (h : ∀ j : {j // pathIncidentSupport i j}, y j.val = z j.val) :
    ((pathClusterEquiv hn).symm y).1 i = ((pathClusterEquiv hn).symm z).1 i := by
  let sector (w : PathClusterCoordinates n) (e : Fin (n - 1)) : Fin medD :=
    ((finProdFinEquiv : Fin medD × Fin (medD + 1) ≃ Fin (medD * (medD + 1))).symm (w (some e))).1
  change packSiteCoordinates (pathSitePort i) (decide (i.val = 0)) (y none i)
      (pathIncomingLabel (sector y) i) (pathOutgoingLabel (sector y) i) =
    packSiteCoordinates (pathSitePort i) (decide (i.val = 0)) (z none i)
      (pathIncomingLabel (sector z) i) (pathOutgoingLabel (sector z) i)
  have hNone : y none = z none := h ⟨none, trivial⟩
  rw [hNone]
  congr 1
  · unfold pathIncomingLabel
    split
    · rename_i hi
      have hIn := h ⟨some (pathIncomingEdge i hi), Or.inr (incoming_endpoint i hi)⟩
      change y (some (pathIncomingEdge i hi)) = z (some (pathIncomingEdge i hi)) at hIn
      simp only [sector, hIn]
    · rfl
  · unfold pathOutgoingLabel
    split
    · rename_i hi
      have hOut := h ⟨some (pathOutgoingEdge i hi), Or.inl (outgoing_endpoint i hi)⟩
      change y (some (pathOutgoingEdge i hi)) = z (some (pathOutgoingEdge i hi)) at hOut
      simp only [sector, hOut]
    · rfl

end
end QMA1D
