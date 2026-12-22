import QMA1D.PhysicalSiteContacts
import QMA1D.MediatorPathSupport

/-! Identify the sum of the physical contacts after compression with the site penalty. -/

namespace QMA1D

open Matrix
open scoped Kronecker

noncomputable section

private abbrev Contact (n : ℕ) := Fin (n - 1) × Bool

private def contactSite {n : ℕ} (e : Contact n) : Fin n := pathContactSite e.1 e.2

private def incomingContact {n : ℕ} (i : Fin n) (h : 0 < i.val) : Contact n :=
  (pathIncomingEdge i h, true)

private def outgoingContact {n : ℕ} (i : Fin n) (h : i.val + 1 < n) : Contact n :=
  (pathOutgoingEdge i h, false)

private theorem contactSite_incoming {n : ℕ} (i : Fin n) (h : 0 < i.val) :
    contactSite (incomingContact i h) = i := incoming_endpoint i h

private theorem contactSite_outgoing {n : ℕ} (i : Fin n) (h : i.val + 1 < n) :
    contactSite (outgoingContact i h) = i := outgoing_endpoint i h

private def contactsAt {n : ℕ} (i : Fin n) : Finset (Contact n) :=
  Finset.univ.filter (fun e => contactSite e = i)

private theorem mem_contactsAt {n : ℕ} {i : Fin n} {e : Contact n} :
    e ∈ contactsAt i ↔ contactSite e = i := by
  simp [contactsAt]

private theorem contact_eq_incoming {n : ℕ} (i : Fin n) (h : 0 < i.val) (e : Fin (n - 1))
    (he : contactSite (e, true) = i) : (e, true) = incomingContact i h := by
  apply Prod.ext
  · apply Fin.ext
    have hv := congrArg Fin.val he
    change e.val + 1 = i.val at hv
    change e.val = i.val - 1
    omega
  · rfl

private theorem contact_eq_outgoing {n : ℕ} (i : Fin n) (h : i.val + 1 < n) (e : Fin (n - 1))
    (he : contactSite (e, false) = i) : (e, false) = outgoingContact i h := by
  apply Prod.ext
  · apply Fin.ext
    change e.val = i.val
    exact congrArg Fin.val he
  · rfl

private theorem contactsAt_first {n : ℕ} (i : Fin n) (hfirst : i.val = 0) (h : i.val + 1 < n) :
    contactsAt i = {outgoingContact i h} := by
  ext ⟨e, b⟩
  rw [mem_contactsAt, Finset.mem_singleton]
  constructor
  · intro he
    cases b
    · exact contact_eq_outgoing i h e he
    · have hv := congrArg Fin.val he
      change e.val + 1 = i.val at hv
      omega
  · intro he
    exact (congrArg contactSite he).trans (contactSite_outgoing i h)

private theorem contactsAt_last {n : ℕ} (i : Fin n) (hlast : i.val + 1 = n) (h : 0 < i.val) :
    contactsAt i = {incomingContact i h} := by
  ext ⟨e, b⟩
  rw [mem_contactsAt, Finset.mem_singleton]
  constructor
  · intro he
    cases b
    · have hv := congrArg Fin.val he
      change e.val = i.val at hv
      have := e.isLt
      omega
    · exact contact_eq_incoming i h e he
  · intro he
    exact (congrArg contactSite he).trans (contactSite_incoming i h)

private theorem contactsAt_interior {n : ℕ} (i : Fin n) (hin : 0 < i.val) (hout : i.val + 1 < n) :
    contactsAt i = {incomingContact i hin, outgoingContact i hout} := by
  ext ⟨e, b⟩
  rw [mem_contactsAt, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro he
    cases b
    · exact Or.inr (contact_eq_outgoing i hout e he)
    · exact Or.inl (contact_eq_incoming i hin e he)
  · rintro (he | he)
    · exact (congrArg contactSite he).trans (contactSite_incoming i hin)
    · exact (congrArg contactSite he).trans (contactSite_outgoing i hout)

private def contactLabel {n : ℕ} (x : PathSiteConfig n) (e : Contact n) : Fin 64 :=
  (pathSitePort (contactSite e)).coordinateAux (!e.2) (x (contactSite e))

private theorem contactLabel_incoming {n : ℕ} (x : PathSiteConfig n) (i : Fin n) (h : 0 < i.val) :
    contactLabel x (incomingContact i h) = (pathSitePort i).coordinateAux false (x i) :=
  congrArg (fun j => (pathSitePort j).coordinateAux false (x j)) (contactSite_incoming i h)

private theorem contactLabel_outgoing {n : ℕ} (x : PathSiteConfig n) (i : Fin n) (h : i.val + 1 < n) :
    contactLabel x (outgoingContact i h) = (pathSitePort i).coordinateAux true (x i) :=
  congrArg (fun j => (pathSitePort j).coordinateAux true (x j)) (contactSite_outgoing i h)

private theorem sitePort_eq_of_coordinates (p : SitePort) (x y : p.Index)
    (hd : p.coordinateData x = p.coordinateData y)
    (hl : p.coordinateAux false x = p.coordinateAux false y)
    (hr : p.coordinateAux true x = p.coordinateAux true y) : x = y := by
  cases p
  · exact Prod.ext hl hd
  · exact Prod.ext hl (Prod.ext hr hd)
  · exact Prod.ext hl (Prod.ext hr hd)

private theorem single_port_aux_eq {p : SitePort} (h : p = .single) (x : p.Index) :
    p.coordinateAux false x = p.coordinateAux true x := by
  subst p
  rfl

private theorem site_eq_of_incident {n : ℕ} (hn : 2 ≤ n) (x y : PathSiteConfig n) (i : Fin n)
    (hd : (pathSitePort i).coordinateData (x i) = (pathSitePort i).coordinateData (y i))
    (ha : ∀ e ∈ contactsAt i, contactLabel x e = contactLabel y e) : x i = y i := by
  apply sitePort_eq_of_coordinates _ _ _ hd
  · by_cases hfirst : i.val = 0
    · have hout : i.val + 1 < n := by omega
      have hp := pathSitePort_endpoint i (Or.inl hfirst)
      rw [single_port_aux_eq hp, single_port_aux_eq hp]
      rw [← contactLabel_outgoing x i hout, ← contactLabel_outgoing y i hout]
      exact ha _ (mem_contactsAt.mpr (contactSite_outgoing i hout))
    · have hin : 0 < i.val := by omega
      rw [← contactLabel_incoming x i hin, ← contactLabel_incoming y i hin]
      exact ha _ (mem_contactsAt.mpr (contactSite_incoming i hin))
  · by_cases hlast : i.val + 1 = n
    · have hin : 0 < i.val := by omega
      have hp := pathSitePort_endpoint i (Or.inr hlast)
      rw [← single_port_aux_eq hp, ← single_port_aux_eq hp]
      rw [← contactLabel_incoming x i hin, ← contactLabel_incoming y i hin]
      exact ha _ (mem_contactsAt.mpr (contactSite_incoming i hin))
    · have hout : i.val + 1 < n := by have := i.isLt; omega
      rw [← contactLabel_outgoing x i hout, ← contactLabel_outgoing y i hout]
      exact ha _ (mem_contactsAt.mpr (contactSite_outgoing i hout))

private abbrev contactAuxBlock {n : ℕ} (e : Contact n) : PathParentBlock n := .inr (.inr e)
private abbrev contactDataBlock {n : ℕ} (e : Contact n) : PathParentBlock n := .inl (contactSite e)

private theorem parent_label {n : ℕ} (hn : 2 ≤ n) (x : PathSiteConfig n) (r : PathMediatorRungs n)
    (e : Contact n) : (pathParentToSites hn).symm (x, r) (contactAuxBlock e) = contactLabel x e := by
  rcases e with ⟨e, _ | _⟩
  · exact pathParentToSites_symm_auxLeft hn x r e
  · exact pathParentToSites_symm_auxRight hn x r e

private def contactSpectatorsAgree {n : ℕ} (hn : 2 ≤ n) (e : Contact n)
    (x y : PathSiteConfig n) (r s : PathMediatorRungs n) : Prop :=
  ∀ b : PathParentBlock n, b ≠ contactAuxBlock e → b ≠ contactDataBlock e →
    (pathParentToSites hn).symm (x, r) b = (pathParentToSites hn).symm (y, s) b

private def siteSpectatorsAgree {n : ℕ} (i : Fin n)
    (x y : PathSiteConfig n) (r s : PathMediatorRungs n) : Prop :=
  (∀ j : {j // j ≠ i}, x j = y j) ∧ r = s

set_option maxHeartbeats 600000 in
private theorem contactSpectatorsAgree_iff {n : ℕ} (hn : 2 ≤ n) (e : Contact n)
    (x y : PathSiteConfig n) (r s : PathMediatorRungs n) :
    contactSpectatorsAgree hn e x y r s ↔
      siteSpectatorsAgree (contactSite e) x y r s ∧
        ∀ d ∈ contactsAt (contactSite e), d ≠ e → contactLabel x d = contactLabel y d := by
  constructor
  · intro h
    have hAux (d : Contact n) (hd : d ≠ e) : contactLabel x d = contactLabel y d := by
      simpa only [parent_label] using h (contactAuxBlock d) (by simpa using hd) (by simp)
    refine ⟨⟨?_, ?_⟩, fun d _ hd => hAux d hd⟩
    · intro j
      apply site_eq_of_incident hn x y j.val
      · simpa only [pathParentToSites_symm_data] using
          h (.inl j.val) (by simp) (by simpa using j.property)
      · intro d hd
        refine hAux d (fun he => j.property ?_)
        exact (mem_contactsAt.mp hd).symm.trans (congrArg contactSite he)
    · funext k
      simpa only [pathParentToSites_symm_mediator] using
        h (.inr (.inl k)) (by simp) (by simp)
  · rintro ⟨⟨hSites, hR⟩, hSame⟩ b ha hb
    rcases b with j | k | d
    · have hj : j ≠ contactSite e := fun h => hb (congrArg Sum.inl h)
      simpa only [pathParentToSites_symm_data] using
        congrArg ((pathSitePort j).coordinateData) (hSites ⟨j, hj⟩)
    · simpa only [pathParentToSites_symm_mediator] using congrFun hR k
    · simp only [parent_label]
      by_cases hd : contactSite d = contactSite e
      · exact hSame d (mem_contactsAt.mpr hd) (fun h => ha (congrArg contactAuxBlock h))
      · exact congrArg ((pathSitePort (contactSite d)).coordinateAux (!d.2)) (hSites ⟨contactSite d, hd⟩)

private def sitePortEntry (p : SitePort) (A : Matrix (Fin 64 × Fin 8) (Fin 64 × Fin 8) ℂ)
    (b : Bool) (x y : p.Index) : ℂ :=
  A (p.coordinateAux b x, p.coordinateData x) (p.coordinateAux b y, p.coordinateData y)

private theorem square_single_entry {p : SitePort} (hp : p = .single) (t : ℝ)
    (b : Bool) (x y : p.Index) :
    p.square t x y = sitePortEntry p (siteSquareOne (m := 63) auxSiteLadder (t : ℂ) contactA) b x y := by
  subst p
  rfl

private theorem square_two_entry {p : SitePort} (hp : p = .first) (t : ℝ) (x y : p.Index) :
    let A := siteSquareOne (m := 63) auxSiteLadder (t : ℂ) contactA
    p.square t x y =
      (if p.coordinateAux true x = p.coordinateAux true y then sitePortEntry p A false x y else 0) +
      (if p.coordinateAux false x = p.coordinateAux false y then sitePortEntry p A true x y else 0) := by
  subst p
  rcases x with ⟨lx, rx, ax⟩
  rcases y with ⟨ly, ry, ay⟩
  simp only [SitePort.square, siteSquareTwo, siteTwoPortSum, Matrix.add_apply, Matrix.submatrix_apply,
    Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    sitePortEntry, SitePort.coordinateAux, SitePort.coordinateData, siteSwap, Equiv.coe_fn_mk, Bool.false_eq_true,
    ite_false, ite_true]

private def contactEntry {n : ℕ} (x y : PathSiteConfig n) (t : ℝ) (e : Contact n) : ℂ :=
  sitePortEntry (pathSitePort (contactSite e)) (siteSquareOne (m := 63) auxSiteLadder (t : ℂ) contactA)
    (!e.2) (x (contactSite e)) (y (contactSite e))

private theorem contactEntry_incoming {n : ℕ} (x y : PathSiteConfig n) (t : ℝ) (i : Fin n)
    (h : 0 < i.val) :
    contactEntry x y t (incomingContact i h) =
      sitePortEntry (pathSitePort i) (siteSquareOne (m := 63) auxSiteLadder (t : ℂ) contactA) false (x i) (y i) :=
  congrArg (fun j => sitePortEntry (pathSitePort j) _ false (x j) (y j)) (contactSite_incoming i h)

private theorem contactEntry_outgoing {n : ℕ} (x y : PathSiteConfig n) (t : ℝ) (i : Fin n)
    (h : i.val + 1 < n) :
    contactEntry x y t (outgoingContact i h) =
      sitePortEntry (pathSitePort i) (siteSquareOne (m := 63) auxSiteLadder (t : ℂ) contactA) true (x i) (y i) :=
  congrArg (fun j => sitePortEntry (pathSitePort j) _ true (x j) (y j)) (contactSite_outgoing i h)

private theorem remaining_contact_singleton {α : Type*} [DecidableEq α] (e : α) (P : α → Prop) :
    ∀ d ∈ ({e} : Finset α), d ≠ e → P d := by
  intro d hd hn
  exact (hn (Finset.mem_singleton.mp hd)).elim

private theorem remaining_contact_pair {α : Type*} [DecidableEq α] (e d : α) (hd : d ≠ e) (P : α → Prop) :
    (∀ v ∈ ({e, d} : Finset α), v ≠ e → P v) ↔ P d := by
  constructor
  · intro h
    exact h d (by simp) hd
  · intro h v hv hn
    rcases Finset.mem_insert.mp hv with he | hv
    · exact (hn he).elim
    · obtain rfl := Finset.mem_singleton.mp hv
      exact h

private theorem remaining_contact_pair_right {α : Type*} [DecidableEq α] (e d : α) (he : e ≠ d) (P : α → Prop) :
    (∀ v ∈ ({e, d} : Finset α), v ≠ d → P v) ↔ P e := by
  rw [Finset.pair_comm]
  exact remaining_contact_pair d e he P

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
private theorem site_entry_eq_contact_sum {n : ℕ} (hn : 2 ≤ n) (x y : PathSiteConfig n) (t : ℝ) (i : Fin n) :
    (pathSitePort i).square t (x i) (y i) =
      ∑ e ∈ contactsAt i,
        if ∀ d ∈ contactsAt i, d ≠ e → contactLabel x d = contactLabel y d
        then contactEntry x y t e else 0 := by
  classical
  by_cases hfirst : i.val = 0
  · have hout : i.val + 1 < n := by omega
    rw [contactsAt_first i hfirst hout, Finset.sum_singleton,
      ite_eq_left (remaining_contact_singleton _ _), contactEntry_outgoing _ _ _ _ hout]
    exact square_single_entry (pathSitePort_endpoint i (Or.inl hfirst)) t true (x i) (y i)
  · have hin : 0 < i.val := by omega
    by_cases hlast : i.val + 1 = n
    · rw [contactsAt_last i hlast hin, Finset.sum_singleton, ite_eq_left (remaining_contact_singleton _ _),
        contactEntry_incoming _ _ _ _ hin]
      exact square_single_entry (pathSitePort_endpoint i (Or.inr hlast)) t false (x i) (y i)
    · have hout : i.val + 1 < n := by have := i.isLt; omega
      have hne : incomingContact i hin ≠ outgoingContact i hout := by
        intro h
        have hBool : true = false := congrArg Prod.snd h
        contradiction
      rw [contactsAt_interior i hin hout, Finset.sum_insert (by simpa using hne), Finset.sum_singleton]
      simp only [remaining_contact_pair _ _ hne.symm, remaining_contact_pair_right _ _ hne,
        contactLabel_incoming, contactLabel_outgoing, contactEntry_incoming, contactEntry_outgoing]
      exact square_two_entry (pathSitePort_interior i (not_or.mpr ⟨hfirst, hlast⟩)) t (x i) (y i)

set_option maxRecDepth 8192 in
open scoped Classical in
private theorem parentSiteContact_apply {n : ℕ} (hn : 2 ≤ n) (e : Contact n) (t : ℝ)
    (x y : PathSiteConfig n) (r s : PathMediatorRungs n) :
    pathParentSiteContact e.1 e.2 t ((pathParentToSites hn).symm (x, r)) ((pathParentToSites hn).symm (y, s)) =
      if contactSpectatorsAgree hn e x y r s then contactEntry x y t e else 0 := by
  let a := contactAuxBlock e
  let b := contactDataBlock e
  let A := siteSquareOne (m := 63) auxSiteLadder (t : ℂ) contactA
  let P := (pathParentToSites hn).symm (x, r)
  let Q := (pathParentToSites hn).symm (y, s)
  have he : a ≠ b := Sum.inr_ne_inl
  have hx : ((P a : Fin 64), (P b : Fin 8)) =
      (contactLabel x e, (pathSitePort (contactSite e)).coordinateData (x (contactSite e))) :=
    Prod.ext (parent_label hn x r e) (pathParentToSites_symm_data hn x r (contactSite e))
  have hy : ((Q a : Fin 64), (Q b : Fin 8)) =
      (contactLabel y e, (pathSitePort (contactSite e)).coordinateData (y (contactSite e))) :=
    Prod.ext (parent_label hn y s e) (pathParentToSites_symm_data hn y s (contactSite e))
  have hxy : A (P a, P b) (Q a, Q b) = contactEntry x y t e := congrArg₂ A hx hy
  exact (liftSitePair_apply (ι := fun j : PathParentBlock n => Fin (pathParentBlockLength j + 1))
    a b he A P Q).trans (ite_congr rfl (fun _ => hxy) (fun _ => rfl))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 600000 in
open scoped Classical in
private theorem parentContactsAt_apply {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (t : ℝ)
    (x y : PathSiteConfig n) (r s : PathMediatorRungs n) :
    (∑ e ∈ contactsAt i, pathParentSiteContact e.1 e.2 t)
      ((pathParentToSites hn).symm (x, r)) ((pathParentToSites hn).symm (y, s)) =
      if siteSpectatorsAgree i x y r s then (pathSitePort i).square t (x i) (y i) else 0 := by
  classical
  simp only [Matrix.sum_apply, parentSiteContact_apply]
  by_cases h : siteSpectatorsAgree i x y r s
  · rw [ite_eq_left h, site_entry_eq_contact_sum hn]
    refine Finset.sum_congr rfl fun e he => ?_
    have h' := contactSpectatorsAgree_iff hn e x y r s
    rw [mem_contactsAt.mp he, and_iff_right h] at h'
    exact ite_cond_congr (propext h')
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun e he => ?_
    have h' := contactSpectatorsAgree_iff hn e x y r s
    rw [mem_contactsAt.mp he] at h'
    exact ite_eq_right (fun hey => h (h'.mp hey).1)

set_option maxRecDepth 8192 in
private theorem reindex_parentContactsAt {n : ℕ} (hn : 2 ≤ n) (i : Fin n) (t : ℝ) :
    Matrix.reindex (pathParentToSites hn) (pathParentToSites hn)
      (∑ e ∈ contactsAt i, pathParentSiteContact e.1 e.2 t) =
      liftSite i ((pathSitePort i).square t) ⊗ₖ (1 : Matrix (PathMediatorRungs n) (PathMediatorRungs n) ℂ) := by
  classical
  ext ⟨x, r⟩ ⟨y, s⟩
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, parentContactsAt_apply, Matrix.kronecker_apply,
    liftSite_apply_spectators, Matrix.one_apply]
  by_cases h₁ : ∀ j : {j // j ≠ i}, x j = y j <;> by_cases h₂ : r = s <;>
    simp [siteSpectatorsAgree, h₁, h₂]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem reindex_physicalSitePenalty_toSites {n : ℕ} (hn : 2 ≤ n) (t s : ℝ) :
    Matrix.reindex (pathParentToSites hn) (pathParentToSites hn)
      (matrixPullback (pathParentEncoding n) (pathPhysicalSitePenalty n t s)) =
      pathSitePenalty n t s ⊗ₖ (1 : Matrix (PathMediatorRungs n) (PathMediatorRungs n) ℂ) := by
  classical
  rw [pathPhysicalSitePenalty_compression, pathSitePenalty]
  let d (i : Fin n) := pathSiteDrive t s i
  let c (i : Fin n) : ℂ := ((1 / d i ^ 127 : ℝ) : ℂ)
  let F (e : Contact n) := c (contactSite e) • pathParentSiteContact e.1 e.2 (d (contactSite e))
  have hSum : (∑ e, F e) = ∑ i : Fin n, c i • ∑ e ∈ contactsAt i, pathParentSiteContact e.1 e.2 (d i) := by
    calc
      _ = ∑ i : Fin n, ∑ e ∈ contactsAt i, F e := by
        symm
        simpa only [contactsAt, Finset.mem_univ, Finset.filter_true] using
          Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.univ : Finset (Fin n)) contactSite F
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun e he => ?_
        simp only [F, mem_contactsAt.mp he]
  change Matrix.reindexLinearEquiv ℂ ℂ (pathParentToSites hn) (pathParentToSites hn) (∑ e, F e) = _
  rw [hSum, map_sum]
  simp only [map_smul, Matrix.coe_reindexLinearEquiv, reindex_parentContactsAt, ← Matrix.smul_kronecker]
  ext ⟨x, r⟩ ⟨y, q⟩
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul, c, d]

set_option maxRecDepth 8192 in
/-- The physical site squares compress exactly to the site penalty with identity on mediator rungs. -/
theorem pathPhysicalSitePenalty_compression_toClusters {n : ℕ} (hn : 2 ≤ n) (t s : ℝ) :
    Matrix.reindex (pathParentToClusters n) (pathParentToClusters n)
      (matrixPullback (pathParentEncoding n) (pathPhysicalSitePenalty n t s)) =
      pathLiftToClusters hn (pathSitePenalty n t s) := by
  have h : (pathParentToSites hn).trans (pathClusterEquiv hn) = pathParentToClusters n := by
    apply Equiv.ext
    intro x
    exact (pathClusterEquiv hn).apply_symm_apply _
  rw [← h, ← Matrix.reindex_trans, Equiv.trans_apply, reindex_physicalSitePenalty_toSites]
  rfl

end
end QMA1D
