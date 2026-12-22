import QMA1D.CslibXYZSlotEffect
import CslibFrontier.Computability.Circuit.Quantum.Verifier

/-! Padding the witness to a fixed number of sites per trial preserves
soundness even when the padding is entangled with the measured sites. -/

namespace QMA1D.PromiseStatement

open Finset Matrix

noncomputable section

private theorem rayleigh_scale_vector {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) (a : ℝ) :
    rayleigh A ((a : ℂ) • v)=a^2*rayleigh A v := by
  unfold rayleigh
  rw [Matrix.mulVec_smul,innerVec_smul_right]
  have h : innerVec ((a : ℂ) • v) (A.mulVec v) = (a : ℂ)*innerVec v (A.mulVec v) := by
    unfold innerVec
    simp only [Pi.smul_apply,smul_eq_mul,star_mul',Complex.star_def,Complex.conj_ofReal,Finset.mul_sum]
    exact sum_congr rfl fun i _ => by ring
  rw [h,← mul_assoc,← Complex.ofReal_mul,← pow_two]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

private theorem rayleigh_bound_scaled {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) {s : ℝ} (h : ∀ v, vecNormSq v=1 → rayleigh A v≤s) (v : ι → ℂ) :
    rayleigh A v≤s*vecNormSq v := by
  by_cases hv : vecNormSq v=0
  · have := vecNormSq_eq_zero hv
    subst v
    simp [rayleigh,innerVec,vecNormSq]
  · let r := Real.sqrt (vecNormSq v)
    let w : ι → ℂ := ((r⁻¹ : ℝ) : ℂ) • v
    have hr : 0<r := Real.sqrt_pos.mpr (lt_of_le_of_ne (vecNormSq_nonneg v) (fun h => hv h.symm))
    have hsq : r^2=vecNormSq v := Real.sq_sqrt (vecNormSq_nonneg v)
    have hw : vecNormSq w=1 := by
      rw [show w=((r⁻¹ : ℝ) : ℂ) • v from rfl,vecNormSq_smul,Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hr.le),inv_pow,hsq,inv_mul_cancel₀ hv]
    have hrepr : (r : ℂ) • w=v := by
      rw [show w=((r⁻¹ : ℝ) : ℂ) • v from rfl,smul_smul,← Complex.ofReal_mul,
        mul_inv_cancel₀ hr.ne',Complex.ofReal_one,one_smul]
    have he := rayleigh_scale_vector A w r
    rw [hrepr,hsq] at he
    rw [he,mul_comm s]
    exact mul_le_mul_of_nonneg_left (h w hw) (vecNormSq_nonneg v)

private theorem norm_slices {ι β : Type*} [Fintype ι] [Fintype β] (v : ι × β → ℂ) :
    vecNormSq v = ∑ b : β, vecNormSq (fun a => v (a,b)) := by
  simp only [vecNormSq_sum_normSq,Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Sum of the outcome probabilities for the mutually orthogonal slices of the
unused witness wires. -/
def xyzPaddedAcceptance {ι β : Type*} [Fintype ι] [Fintype β]
    (A : Matrix ι ι ℂ) (v : ι × β → ℂ) : ℝ :=
  ∑ b : β, rayleigh A (fun a => v (a,b))

theorem xyzPaddedAcceptance_promises {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    (A : Matrix ι ι ℂ) (b₀ : β) {c s : ℝ} :
    ((∃ v, vecNormSq v=1 ∧ c≤rayleigh A v) →
      ∃ v, vecNormSq v=1 ∧ c≤xyzPaddedAcceptance (β := β) A v) ∧
    ((∀ v, vecNormSq v=1 → rayleigh A v≤s) →
      ∀ v, vecNormSq v=1 → xyzPaddedAcceptance (β := β) A v≤s) := by
  classical
  constructor
  · rintro ⟨v,hv,hc⟩
    let V : ι × β → ℂ := fun z => if z.2=b₀ then v z.1 else 0
    have he (f : (ι → ℂ) → ℝ) (hf : f 0=0) :
        ∑ b : β, f (fun a => V (a,b)) = f v := by
      rw [Finset.sum_eq_single b₀]
      · simp [V]
      · intro b _ hb
        have h0 : (fun a => V (a,b))=0 := by funext a; simp [V,hb]
        rw [h0,hf]
      · simp
    refine ⟨V,?_,?_⟩
    · rw [norm_slices,he vecNormSq (by simp [vecNormSq,innerVec]),hv]
    · unfold xyzPaddedAcceptance
      rw [he (rayleigh A) (by simp [rayleigh,innerVec])]
      exact hc
  · intro h v hv
    unfold xyzPaddedAcceptance
    calc
      _ ≤ ∑ b : β, s*vecNormSq (fun a => v (a,b)) :=
        sum_le_sum fun b _ => rayleigh_bound_scaled A h _
      _ = s := by rw [← mul_sum,← norm_slices,hv,mul_one]

/-- The extension of a witness effect by identity on unused witness wires. -/
def xyzPaddedEffect {ι β : Type*} [DecidableEq β] (A : Matrix ι ι ℂ) : Matrix (ι × β) (ι × β) ℂ :=
  fun i j => if i.2=j.2 then A i.1 j.1 else 0

theorem xyzPaddedEffect_rayleigh {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq β]
    (A : Matrix ι ι ℂ) (v : ι × β → ℂ) :
    rayleigh (xyzPaddedEffect A) v = xyzPaddedAcceptance A v := by
  classical
  unfold rayleigh innerVec xyzPaddedAcceptance
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, xyzPaddedEffect,
    ite_mul, zero_mul, Complex.re_sum]
  have h (i : ι) (j : β) (k : ι) :
      ∑ b : β, (if j=b then A i k*v (k,b) else 0) = A i k*v (k,j) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl
      simp [Ne.symm hl]
    · simp
  simp only [h,rayleigh,innerVec,Matrix.mulVec,dotProduct,Complex.re_sum]
  exact Finset.sum_comm (f := fun i : ι => fun j : β =>
    (star (v (i,j)) * ∑ k : ι, A i k*v (k,j)).re)

/-- Extending each independent measurement by spectator identity is
equivalent to extending the amplified measurement by the joint identity. -/
theorem repeatedTestAcceptance_padded_entry {ι β : Type*} [Fintype ι] [Fintype β]
    [DecidableEq ι] [DecidableEq β] (A : Matrix ι ι ℂ) (m : ℕ) (T : ℝ)
    (x y : Fin m → ι × β) :
    repeatedTestAcceptance (xyzPaddedEffect (β := β) A) m T x y =
      if Prod.snd ∘ x=Prod.snd ∘ y then
        repeatedTestAcceptance A m T (Prod.fst ∘ x) (Prod.fst ∘ y) else 0 := by
  classical
  simp only [repeatedTestAcceptance,Matrix.sum_apply,repeatedTestOutcome,siteTensor_apply]
  have hFactor (b : Fin m → Bool) (i : Fin m) :
      (if b i then xyzPaddedEffect (β := β) A else 1-xyzPaddedEffect A) (x i) (y i) =
      if (x i).2=(y i).2 then (if b i then A else 1-A) (x i).1 (y i).1 else 0 := by
    cases hb : b i <;> by_cases he : (x i).2=(y i).2 <;>
      simp [hb,he,xyzPaddedEffect,Matrix.one_apply,Prod.ext_iff]
  simp_rw [hFactor]
  by_cases he : Prod.snd ∘ x=Prod.snd ∘ y
  · have hh (i : Fin m) : (x i).2=(y i).2 := congrFun he i
    simp [he,hh,Function.comp_def]
  · have hh : ∃ i : Fin m, (x i).2≠(y i).2 := by
      by_contra! h
      exact he (funext h)
    obtain ⟨i,hi⟩ := hh
    rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro b hb
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

/-- Product configurations are reindexed site by site before grouping the
physical and spectator registers. -/
def xyzGroupedPadding {κ ι β : Type*} (e : κ ≃ ι × β) (m : ℕ) :
    (Fin m → κ) ≃ (Fin m → ι) × (Fin m → β) :=
  (Equiv.piCongrRight (fun _ : Fin m => e)).trans (Equiv.arrowProdEquivProdArrow ..)

theorem repeatedTestAcceptance_padded {κ ι β : Type*} [Fintype κ] [Fintype ι] [Fintype β]
    [DecidableEq κ] [DecidableEq ι] [DecidableEq β] (e : κ ≃ ι × β)
    (A : Matrix ι ι ℂ) (m : ℕ) (T : ℝ) :
    repeatedTestAcceptance (Matrix.reindex e.symm e.symm (xyzPaddedEffect (β := β) A)) m T =
      Matrix.reindex (xyzGroupedPadding e m).symm (xyzGroupedPadding e m).symm
        (xyzPaddedEffect (β := Fin m → β) (repeatedTestAcceptance A m T)) := by
  classical
  ext x y : 1
  let x' (i : Fin m) := e (x i)
  let y' (i : Fin m) := e (y i)
  have he (b : Fin m → Bool) (i : Fin m) :
      (if b i then Matrix.reindex e.symm e.symm (xyzPaddedEffect (β := β) A)
      else 1-Matrix.reindex e.symm e.symm (xyzPaddedEffect A)) (x i) (y i) =
      (if b i then xyzPaddedEffect A else 1-xyzPaddedEffect A) (x' i) (y' i) := by
    cases hb : b i
    · simp [Matrix.reindex_apply,Matrix.one_apply,x',y']
    · rfl
  have hh : repeatedTestAcceptance
        (Matrix.reindex e.symm e.symm (xyzPaddedEffect (β := β) A)) m T x y =
      repeatedTestAcceptance (xyzPaddedEffect (β := β) A) m T x' y' := by
    simp only [repeatedTestAcceptance,Matrix.sum_apply,repeatedTestOutcome,siteTensor_apply,he]
  rw [hh,repeatedTestAcceptance_padded_entry]
  rfl

/-- Group the physical and padding wires across all trials. -/
def xyzPaddedWitnessSplit {n l : ℕ} (h : n≤l) (m : ℕ) :
    (Fin m → SpinConfig 2 l) ≃ (Fin m → SpinConfig 2 n) × (Fin m → SpinConfig 2 (l-n)) :=
  let e : Fin n ⊕ Fin (l-n) ≃ Fin l := finSumFinEquiv.trans (finCongr (by omega))
  (Equiv.piCongrRight fun _ : Fin m =>
    (Equiv.arrowCongr e.symm (Equiv.refl (Fin 2))).trans (Equiv.sumArrowEquivProdArrow ..)).trans
      (Equiv.arrowProdEquivProdArrow ..)

def xyzWitnessBits {n l : ℕ} (h : n≤l) (m : ℕ) :
    (Fin (m*l) → Bool) ≃ (Fin m → SpinConfig 2 n) × (Fin m → SpinConfig 2 (l-n)) :=
  (Equiv.arrowCongr (finCongr (repeatedRegisterWidth_eq l m).symm) (Equiv.refl Bool)).trans
    ((repeatedRegisterEquiv l m).trans
      ((Equiv.piCongrRight fun _ : Fin m => Equiv.arrowCongr (Equiv.refl (Fin l)) finTwoEquiv.symm).trans
        (xyzPaddedWitnessSplit h m)))

private theorem qubit_norm_reindex {w : ℕ} {ι : Type*} [Fintype ι]
    (e : ι ≃ (Fin w → Bool)) (v : Cslib.Quantum.Qubits w) :
    vecNormSq (v.ofLp ∘ e)=‖v‖^2 := by
  rw [vecNormSq_sum_normSq,EuclideanSpace.norm_sq_eq]
  simp_rw [Function.comp_apply,← Complex.sq_norm]
  exact e.sum_comp (fun y : Fin w → Bool => ‖v.ofLp y‖^2)

/-- Reindexing the physical and spectator witness coordinates preserves the
amplified promises. -/
theorem xyzRuntimeEffect_qubit_promises_of_equiv {x : OpenXYZInput} {n : ℕ}
    {H : RationalXYZChain n} {a b : ℚ} (h : OpenXYZValid x H a b)
    {β : Type*} [Fintype β] (b₀ : β)
    (e : (Fin (openXYZRoundsForLength (encOpenXYZBits x).length*(encOpenXYZBits x).length) → Bool) ≃
      (Fin (openXYZRoundsForLength (encOpenXYZBits x).length) → SpinConfig 2 n) × β) :
    let l := (encOpenXYZBits x).length
    let m := openXYZRoundsForLength l
    let T := dyadicVerifierThreshold m (xyzSlotNormalization l) a b
    let A := repeatedTestAcceptance (xyzRuntimeEffect (H.onMesh l) (xyzSelectorBits l)) m T
    let p (v : Cslib.Quantum.Qubits (m*l)) := xyzPaddedAcceptance A (v.ofLp ∘ e.symm)
    (Emin (xyzHam H)≤(a : ℝ) → ∃ v, ‖v‖=1 ∧ (2/3 : ℝ)≤p v) ∧
    ((b : ℝ)≤Emin (xyzHam H) → ∀ v, ‖v‖=1 → p v≤1/3) := by
  intro l m T A p
  have he := xyzRuntimeEffect_promises h
  have hp := xyzPaddedAcceptance_promises A b₀ (c := 2/3) (s := 1/3)
  constructor
  · intro hY
    obtain ⟨v,hv,hYes⟩ := hp.1 (he.1 hY)
    let u : Cslib.Quantum.Qubits (m*l) := WithLp.toLp 2 (v ∘ e)
    have hV : u.ofLp ∘ e.symm=v := by funext i; simp [u,Function.comp_apply]
    have hN := qubit_norm_reindex e.symm u
    rw [hV,hv] at hN
    refine ⟨u,?_,?_⟩
    · nlinarith [norm_nonneg u]
    · change (2/3 : ℝ)≤xyzPaddedAcceptance A (u.ofLp ∘ e.symm)
      rw [hV]
      exact hYes
  · intro hN v hv
    have hNorm := qubit_norm_reindex e.symm v
    rw [hv,one_pow] at hNorm
    exact hp.2 (he.2 hN) _ hNorm

/-- The ideal amplified outcome has the promised bounds on the exact
length-indexed witness space of the phase verifier. -/
theorem xyzRuntimeEffect_qubit_promises {x : OpenXYZInput} {n : ℕ} {H : RationalXYZChain n} {a b : ℚ}
    (h : OpenXYZValid x H a b) :
    let l := (encOpenXYZBits x).length
    let m := openXYZRoundsForLength l
    let T := dyadicVerifierThreshold m (xyzSlotNormalization l) a b
    let A := repeatedTestAcceptance (xyzRuntimeEffect (H.onMesh l) (xyzSelectorBits l)) m T
    let e := xyzWitnessBits h.sites_le_bits m
    let p (v : Cslib.Quantum.Qubits (m*l)) := xyzPaddedAcceptance A (v.ofLp ∘ e.symm)
    (Emin (xyzHam H)≤(a : ℝ) → ∃ v, ‖v‖=1 ∧ (2/3 : ℝ)≤p v) ∧
    ((b : ℝ)≤Emin (xyzHam H) → ∀ v, ‖v‖=1 → p v≤1/3) := by
  intro l m T A e p
  exact xyzRuntimeEffect_qubit_promises_of_equiv h (fun _ _ => 0) e

end
end QMA1D.PromiseStatement
