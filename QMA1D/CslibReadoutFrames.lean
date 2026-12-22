import QMA1D.CslibPauliRuntime
import QMA1D.XYZHadamardReadout

/-! Classical readout labels identify the exact matrix effects of the native
Hadamard columns, even when the data amplitudes interfere. -/

namespace QMA1D

open Cslib.Quantum Matrix

theorem glue_update_off {l N : ℕ} (e : Fin l ↪ Fin N) (z : Fin l → Bool)
    (base : Fin N → Bool) (q : Fin N) (b : Bool) (hq : ∀ i, e i≠q) :
    glue e z (Function.update base q b)=Function.update (glue e z base) q b := by
  funext j
  by_cases hj : j=q
  · subst j
    rw [glue_of_not _ _ _ hq,Function.update_self,Function.update_self]
  · rw [Function.update_of_ne hj]
    by_cases he : ∃ i, e i=j
    · obtain ⟨i,rfl⟩ := he
      simp only [glue_apply_emb]
    · have hJ i : e i≠j := fun h => he ⟨i,h⟩
      rw [glue_of_not _ _ _ hJ,glue_of_not _ _ _ hJ,Function.update_of_ne hj]

/-- Label a basis row by its data, readout flag and auxiliary record. -/
noncomputable def readoutFrame {l N : ℕ} (e : Fin l ↪ Fin N) (f r : Fin N)
    (hf : ∀ i, e i≠f) (hr : ∀ i, e i≠r) (hfr : f≠r) (base : Fin N → Bool) :
    ((Fin l → Bool) × Bool × Bool) ↪ (Fin N → Bool) where
  toFun z := Function.update (Function.update (glue e z.1 base) f z.2.1) r z.2.2
  inj' := by
    rintro ⟨x,b,c⟩ ⟨y,d,k⟩ he
    have hc := congrFun he r
    have hb := congrFun he f
    have heq : x=y := by
      funext i
      simpa [Function.update_of_ne (hr i),Function.update_of_ne (hf i)] using congrFun he (e i)
    simp only [Function.update_self] at hc
    simp only [Function.update_of_ne hfr,Function.update_self] at hb
    exact Prod.ext heq (Prod.ext hb hc)

@[simp] theorem readoutFrame_flag {l N : ℕ} (e : Fin l ↪ Fin N) (f r : Fin N)
    (hf : ∀ i, e i≠f) (hr : ∀ i, e i≠r) (hfr : f≠r) (base : Fin N → Bool)
    (z : (Fin l → Bool) × Bool × Bool) :
    readoutFrame e f r hf hr hfr base z f=z.2.1 := by
  change Function.update (Function.update (glue e z.1 base) f z.2.1) r z.2.2 f = _
  rw [Function.update_of_ne hfr,Function.update_self]

@[simp] theorem readoutFrame_data {l N : ℕ} (e : Fin l ↪ Fin N) (f r : Fin N)
    (hf : ∀ i, e i≠f) (hr : ∀ i, e i≠r) (hfr : f≠r) (base : Fin N → Bool)
    (z : (Fin l → Bool) × Bool × Bool) (i : Fin l) :
    readoutFrame e f r hf hr hfr base z (e i)=z.1 i := by
  change Function.update (Function.update (glue e z.1 base) f z.2.1) r z.2.2 (e i)=_
  rw [Function.update_of_ne (hr i),Function.update_of_ne (hf i),glue_apply_emb]

@[simp] theorem readoutFrame_record {l N : ℕ} (e : Fin l ↪ Fin N) (f r : Fin N)
    (hf : ∀ i, e i≠f) (hr : ∀ i, e i≠r) (hfr : f≠r) (base : Fin N → Bool)
    (z : (Fin l → Bool) × Bool × Bool) :
    readoutFrame e f r hf hr hfr base z r=z.2.2 :=
  Function.update_self ..

theorem readoutFrame_off {l N : ℕ} (e : Fin l ↪ Fin N) (f r : Fin N)
    (hf : ∀ i, e i≠f) (hr : ∀ i, e i≠r) (hfr : f≠r) (base : Fin N → Bool)
    (z : (Fin l → Bool) × Bool × Bool) (j : Fin N)
    (hJf : j≠f) (hJr : j≠r) (hJ : ∀ i, e i≠j) :
    readoutFrame e f r hf hr hfr base z j=base j := by
  change Function.update (Function.update (glue e z.1 base) f z.2.1) r z.2.2 j=_
  rw [Function.update_of_ne hJr,Function.update_of_ne hJf,glue_of_not _ _ _ hJ]

theorem readoutFrame_eq_of {l N : ℕ} (e : Fin l ↪ Fin N) (f r : Fin N)
    (hf : ∀ i, e i≠f) (hr : ∀ i, e i≠r) (hfr : f≠r) (base y : Fin N → Bool)
    (z : Fin l → Bool) (b c : Bool)
    (hData : ∀ i, y (e i)=z i) (hF : y f=b) (hR : y r=c)
    (hRest : ∀ q, q≠f → q≠r → (∀ i, e i≠q) → y q=base q) :
    readoutFrame e f r hf hr hfr base (z,b,c)=y := by
  funext q
  change Function.update (Function.update (glue e z base) f b) r c q=y q
  by_cases hR' : q=r
  · subst q
    rw [Function.update_self,hR]
  · rw [Function.update_of_ne hR']
    by_cases hF' : q=f
    · subst q
      rw [Function.update_self,hF]
    · rw [Function.update_of_ne hF']
      by_cases hE : ∃ i, e i=q
      · obtain ⟨i,rfl⟩ := hE
        rw [glue_apply_emb,hData]
      · have hn i : e i≠q := fun hi => hE ⟨i,hi⟩
        rw [glue_of_not _ _ _ hn,hRest q hF' hR' hn]

theorem readoutFrame_update_flag {l N : ℕ} (e : Fin l ↪ Fin N) (f r : Fin N)
    (hf : ∀ i, e i≠f) (hr : ∀ i, e i≠r) (hfr : f≠r) (base : Fin N → Bool)
    (z : Fin l → Bool) (b c a : Bool) :
    Function.update (readoutFrame e f r hf hr hfr base (z,b,c)) f a =
      readoutFrame e f r hf hr hfr base (z,a,c) := by
  funext j
  by_cases hj : j=f
  · subst j
    rw [Function.update_self,readoutFrame_flag]
  · rw [Function.update_of_ne hj]
    change Function.update (Function.update (glue e z base) f b) r c j=
      Function.update (Function.update (glue e z base) f a) r c j
    by_cases h : j=r
    · simp [h]
    · simp [Function.update_of_ne h,Function.update_of_ne hj]

private theorem ket_frame_apply {κ τ : Type*} [DecidableEq τ] [DecidableEq κ]
    (e : κ ↪ τ) (x y : κ) : (ket (e x)).ofLp (e y) = if y=x then 1 else 0 := by
  rw [ket_apply]
  simp [e.injective.eq_iff]

/-- Pull back the measured flag through the selected signed-Pauli columns. -/
theorem selectedReadout_effect_of_columns {κ τ : Type*} [Fintype κ] [Fintype τ]
    [DecidableEq κ] [DecidableEq τ] (V : Matrix τ κ ℂ) (P : Matrix κ κ ℂ)
    (H : P.IsHermitian) (HU : P*P=1) (neg : Bool) (ρ : κ × Bool ↪ τ) (out : τ → Bool)
    (hOut : ∀ z, out (ρ z)=z.2) (u : κ → κ) (c : κ → ℂ)
    (hP : ∀ y x, P y x=if y=u x then c x else 0)
    (hV : ∀ j k, V j k =
      (((1/2 : ℂ) • (ket (ρ (k,false)) + ket (ρ (k,true)) +
        ((if neg then -1 else 1)*c k) • (ket (ρ (u k,false)) - ket (ρ (u k,true)))))
        : EuclideanSpace ℂ τ).ofLp j) :
    matrixPullback V (basisReadout out)=signedPauliTest (if neg then -1 else 1) P := by
  classical
  have he (z : κ × Bool) (x : κ) : V (ρ z) x =
      pauliHadamardReadout (if neg then -P else P) z x := by
    rcases z with ⟨j,b⟩
    rw [hV]
    simp only [WithLp.ofLp_smul,WithLp.ofLp_add,WithLp.ofLp_sub,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
      ket_frame_apply,Prod.mk.injEq,smul_eq_mul]
    cases b <;> cases neg <;>
      simp [pauliHadamardReadout,hadamardReadoutBlock,Matrix.one_apply,hP,mul_ite,ite_mul] <;>
      split_ifs <;> ring
  have h0 (z : τ) (hz : z∉Set.range ρ) (x : κ) : V z x=0 := by
    have hn (r : κ × Bool) : z≠ρ r := fun h => hz ⟨r,h.symm⟩
    rw [hV]
    cases neg <;> simp [ket_apply,hn,WithLp.ofLp_smul,WithLp.ofLp_add,WithLp.ofLp_sub,
      Pi.smul_apply,Pi.add_apply,Pi.sub_apply]
  have hE := pushCoinDilation_pullback ρ V _ out he h0
  have h' : out ∘ ρ=Prod.snd := funext hOut
  rw [h',signedPauliHadamardReadout_effect P H HU neg] at hE
  exact hE

private noncomputable def fairRecordReadout {κ : Type*} [DecidableEq κ] :
    Matrix (κ × Bool × Bool) κ ℂ :=
  fun y x => if y.1=x then if y.2.1 && y.2.2 then (-1/2 : ℂ) else (1/2 : ℂ) else 0

private theorem fairRecordReadout_effect {κ : Type*} [Fintype κ] [DecidableEq κ] :
    matrixPullback (fairRecordReadout (κ := κ)) (basisReadout (fun z => z.2.1)) =
      ((1/2 : ℝ) : ℂ) • 1 := by
  classical
  ext x y : 1
  rw [readout_pullback_entry,Fintype.sum_prod_type]
  have hh (z : κ) :
      (∑ bc : Bool × Bool, if bc.1 then
        star (fairRecordReadout (z,bc) x)*fairRecordReadout (z,bc) y else 0) =
        if z=x ∧ z=y then (1/2 : ℂ) else 0 := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_bool]
    by_cases he : x=y
    · subst y
      by_cases h : z=x <;> norm_num [fairRecordReadout,h]
    · by_cases h : z=x
      · subst z
        norm_num [fairRecordReadout,he]
      · norm_num [fairRecordReadout,h]
  simp_rw [hh]
  by_cases he : x=y
  · subst y
    simp [Matrix.one_apply]
  · have hnot (z : κ) : ¬(z=x ∧ z=y) := fun h => he (h.1.symm.trans h.2)
    simp [hnot,Matrix.one_apply,he]

/-- The fair fallback is exactly half the identity. Both recorded branches
of its first Hadamard survive, including on entangled data. -/
theorem fairReadout_effect_of_columns {κ τ : Type*} [Fintype κ] [Fintype τ]
    [DecidableEq κ] [DecidableEq τ] (V : Matrix τ κ ℂ) (ρ : κ × Bool × Bool ↪ τ)
    (out : τ → Bool) (hOut : ∀ z, out (ρ z)=z.2.1)
    (hV : ∀ j k, V j k =
      (((1/2 : ℂ) • (ket (ρ (k,false,false)) + ket (ρ (k,true,false)) +
        (ket (ρ (k,false,true)) - ket (ρ (k,true,true))))) : EuclideanSpace ℂ τ).ofLp j) :
    matrixPullback V (basisReadout out)=((1/2 : ℝ) : ℂ) • 1 := by
  classical
  have he (z : κ × Bool × Bool) (x : κ) : V (ρ z) x=fairRecordReadout z x := by
    rcases z with ⟨j,b,c⟩
    rw [hV]
    simp only [WithLp.ofLp_smul,WithLp.ofLp_add,WithLp.ofLp_sub,Pi.smul_apply,Pi.add_apply,Pi.sub_apply,
      ket_frame_apply,Prod.mk.injEq,smul_eq_mul]
    cases b <;> cases c <;> by_cases h : j=x <;> simp [fairRecordReadout,h] <;> ring
  have h0 (z : τ) (hz : z∉Set.range ρ) (x : κ) : V z x=0 := by
    have hn (r : κ × Bool × Bool) : z≠ρ r := fun h => hz ⟨r,h.symm⟩
    rw [hV]
    simp [ket_apply,hn,WithLp.ofLp_smul,WithLp.ofLp_add,WithLp.ofLp_sub,
      Pi.smul_apply,Pi.add_apply,Pi.sub_apply]
  have hE := pushCoinDilation_pullback ρ V _ out he h0
  have h' : out ∘ ρ=(fun z => z.2.1) := funext hOut
  rw [h',fairRecordReadout_effect] at hE
  exact hE

end QMA1D
