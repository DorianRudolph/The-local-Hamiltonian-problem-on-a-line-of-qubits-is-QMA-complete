import QMA1D.RationalPathPhysicalEnergy

/-! Addressed coefficient templates for the blocks of the Part I path. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

inductive PartIXYZAddress
  | scalar
  | exchange (index : ℕ) (axis : PauliAxis)
  | field (index : ℕ) (axis : PauliAxis)

namespace PartIXYZAddress

def slot (field : Bool) (index : ℕ) (axis : PauliAxis) : PartIXYZAddress :=
  if field then .field index axis else .exchange index axis

def coeff {n : ℕ} (H : RationalXYZChain n) : PartIXYZAddress → ℚ
  | .scalar => H.scalar
  | .exchange j a => if hj : j<n-1 then H.exchange ⟨j,hj⟩ a else 0
  | .field j a => if hj : j<n then H.field ⟨j,hj⟩ a else 0

def shift (base : ℕ) (F : PartIXYZAddress → ℚ) : PartIXYZAddress → ℚ
  | .scalar => F .scalar
  | .exchange j a => if base≤j then F (.exchange (j-base) a) else 0
  | .field j a => if base≤j then F (.field (j-base) a) else 0

theorem shift_at (base j : ℕ) (F : PartIXYZAddress → ℚ) (field : Bool) (a : PauliAxis) :
    shift base F (slot field j a) = if base≤j then F (slot field (j-base) a) else 0 := by
  cases field <;> rfl

def terms {ι κ : Type} [Fintype ι] [Fintype κ] (c : ℚ)
    (bond : ι → ℕ × PauliAxis) (J : ι → ℚ)
    (site : κ → ℕ × PauliAxis) (h : κ → ℚ) : PartIXYZAddress → ℚ
  | .scalar => c
  | .exchange j a => ∑ i, if bond i = (j,a) then J i else 0
  | .field j a => ∑ i, if site i = (j,a) then h i else 0

theorem coeff_terms {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] (c : ℚ)
    (bond : ι → Fin (n-1) × PauliAxis) (J : ι → ℚ)
    (site : κ → Fin n × PauliAxis) (h : κ → ℚ) :
    coeff (rationalXYZOfTerms c bond J site h) =
      terms c (fun i => ((bond i).1.val,(bond i).2)) J (fun i => ((site i).1.val,(site i).2)) h := by
  have H {m : ℕ} {κ : Type} [Fintype κ] (f : κ → Fin m × PauliAxis) (g : κ → ℚ) (j : ℕ) (a : PauliAxis) :
      (if hj : j<m then (∑ i, if f i=(⟨j,hj⟩,a) then g i else 0) else 0) =
        ∑ i, if ((f i).1.val,(f i).2)=(j,a) then g i else 0 := by
    by_cases hj : j<m
    · simp only [hj,dite_true]
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      simp only [Prod.mk.injEq, Prod.ext_iff, Fin.ext_iff, Fin.val_mk]
    · simp only [hj,dite_false]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      apply if_neg
      intro he
      have he' : (f i).1.val = j := congrArg Prod.fst he
      exact hj (he' ▸ (f i).1.isLt)
  funext x
  cases x with
  | scalar => rfl
  | exchange j a => exact H bond J j a
  | field j a => exact H site h j a

theorem shift_terms {ι κ : Type} [Fintype ι] [Fintype κ] (base : ℕ) (c : ℚ)
    (bond : ι → ℕ × PauliAxis) (J : ι → ℚ) (site : κ → ℕ × PauliAxis) (h : κ → ℚ) :
    shift base (terms c bond J site h) =
      terms c (fun i => (base+(bond i).1,(bond i).2)) J (fun i => (base+(site i).1,(site i).2)) h := by
  have H {κ : Type} [Fintype κ] (f : κ → ℕ × PauliAxis) (g : κ → ℚ) (j : ℕ) (a : PauliAxis) :
      (if base≤j then (∑ i, if f i=(j-base,a) then g i else 0) else 0) =
        ∑ i, if (base+(f i).1,(f i).2)=(j,a) then g i else 0 := by
    by_cases hh : base≤j
    · simp only [hh,ite_true]
      refine Finset.sum_congr rfl fun i _ => if_congr ?_ rfl rfl
      simp only [Prod.ext_iff]
      change ((f i).1=j-base ∧ (f i).2=a) ↔ (base+(f i).1=j ∧ (f i).2=a)
      exact and_congr (by omega) Iff.rfl
    · simp only [hh,ite_false]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      apply if_neg
      intro he
      have := congrArg Prod.fst he
      simp only [Prod.fst] at this
      omega
  funext x
  cases x with
  | scalar => rfl
  | exchange j a => exact H bond J j a
  | field j a => exact H site h j a

theorem coeff_add {n : ℕ} (F G : RationalXYZChain n) :
    coeff (F.add G) = fun a => coeff F a + coeff G a := by
  funext a
  cases a <;> simp only [coeff,RationalXYZChain.add] <;> split <;> simp

theorem coeff_scale {n : ℕ} (c : ℚ) (F : RationalXYZChain n) :
    coeff (F.scale c) = fun a => c * coeff F a := by
  funext a
  cases a <;> simp only [coeff,RationalXYZChain.scale] <;> split <;> simp

theorem coeff_sum {n : ℕ} {ι : Type*} [Fintype ι] (F : ι → RationalXYZChain n) :
    coeff (RationalXYZChain.sum F) = fun a => ∑ i, coeff (F i) a := by
  funext a
  cases a <;> simp only [coeff,RationalXYZChain.sum] <;> split <;> simp_all only [dite_true,dite_false,Finset.sum_const_zero]

theorem shift_add (base : ℕ) (F G : PartIXYZAddress → ℚ) :
    shift base (fun a => F a + G a) = fun a => shift base F a + shift base G a := by
  funext a
  cases a <;> simp only [shift] <;> split <;> simp

theorem shift_scale (base : ℕ) (c : ℚ) (F : PartIXYZAddress → ℚ) :
    shift base (fun a => c * F a) = fun a => c * shift base F a := by
  funext a
  cases a <;> simp only [shift] <;> split <;> simp

def supportedBelow (size : ℕ) (F : PartIXYZAddress → ℚ) : Prop :=
  ∀ field j a, size≤j → F (slot field j a)=0

theorem terms_support {ι κ : Type} [Fintype ι] [Fintype κ] (size : ℕ) (c : ℚ)
    (bond : ι → ℕ × PauliAxis) (J : ι → ℚ) (site : κ → ℕ × PauliAxis) (h : κ → ℚ)
    (hb : ∀ i, (bond i).1<size) (hs : ∀ i, (site i).1<size) :
    supportedBelow size (terms c bond J site h) := by
  intro b j a hj
  cases b <;> simp only [slot,Bool.false_eq_true,ite_true,ite_false, terms]
  · refine Finset.sum_eq_zero fun i _ => if_neg fun he => ?_
    have e : (bond i).1 = j := congrArg Prod.fst he
    exact (not_lt_of_ge hj) (e ▸ hb i)
  · refine Finset.sum_eq_zero fun i _ => if_neg fun he => ?_
    have e : (site i).1 = j := congrArg Prod.fst he
    exact (not_lt_of_ge hj) (e ▸ hs i)

theorem sumShift_at {m step : ℕ} (s : ℕ) (F : Fin m → PartIXYZAddress → ℚ)
    (hf : ∀ i, supportedBelow step (F i)) (j k : ℕ) (hk : k<step) (b : Bool) (a : PauliAxis) :
    (∑ i, shift (step*(i.val+s)) (F i) (slot b (step*j+k) a)) =
      if h : s≤j ∧ j-s<m then F ⟨j-s,h.2⟩ (slot b k a) else 0 := by
  have hOther (i : Fin m) (hne : i.val+s≠j) :
      shift (step*(i.val+s)) (F i) (slot b (step*j+k) a) = 0 := by
    rw [shift_at]
    by_cases hlt : i.val+s<j
    · have hstep := Nat.mul_le_mul_left step (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hstep
      have hbase : step*(i.val+s)≤step*j+k := by omega
      rw [if_pos hbase]
      exact hf i _ _ _ (by omega)
    · have hg : j + 1 ≤ i.val + s := by omega
      have hstep := Nat.mul_le_mul_left step hg
      rw [Nat.mul_succ] at hstep
      rw [if_neg (by omega)]
  by_cases h : s≤j ∧ j-s<m
  · rw [dif_pos h]
    let i : Fin m := ⟨j-s,h.2⟩
    rw [Finset.sum_eq_single i]
    · have he : i.val+s=j := by dsimp [i]; omega
      rw [he,shift_at,if_pos (Nat.le_add_right ..)]
      have hz : step*j+k-step*j=k := by omega
      rw [hz]
    · intro l _ hl
      apply hOther
      intro he
      apply hl
      apply Fin.ext
      change l.val=j-s
      omega
    · simp
  · rw [dif_neg h]
    refine Finset.sum_eq_zero fun l _ => hOther l (fun he => h ⟨by omega,?_⟩)
    have hl := l.isLt
    omega

end PartIXYZAddress

end QMA1D
