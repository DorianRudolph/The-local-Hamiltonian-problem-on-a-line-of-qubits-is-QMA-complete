import CslibFrontier.Computability.Circuit.Quantum.Parallel
import QMA1D.CoherentCoinDilation

/-! The acceptance effect of a bank of Cslib trials placed on disjoint wires. -/

namespace QMA1D

open Cslib.Quantum Matrix

section

variable {m w N : ℕ}

/-- The wires of repetition `i` in a layout indexed by rounds and wires. -/
def trialBlock (e : Fin m × Fin w ↪ Fin N) (i : Fin m) : Fin w ↪ Fin N :=
  ⟨fun j => e (i,j),fun _ _ h => congrArg Prod.snd (e.injective h)⟩

/-- Fill all trial wires from their local basis strings. -/
noncomputable def trialBlockGlue (e : Fin m × Fin w ↪ Fin N) (x : Fin N → Bool) :
    (Fin m → Fin w → Bool) ↪ (Fin N → Bool) :=
  ⟨fun y => glue e (fun j => y j.1 j.2) x,by
    intro y z h
    funext i j
    have hh := congrFun h (e (i,j))
    simpa using hh⟩

@[simp] theorem trialBlockGlue_on (e : Fin m × Fin w ↪ Fin N) (x : Fin N → Bool)
    (y : Fin m → Fin w → Bool) (i : Fin m) :
    trialBlockGlue e x y ∘ trialBlock e i=y i := by
  funext j
  exact glue_apply_emb e (fun j => y j.1 j.2) x (i,j)

theorem agreeOff_of_trialBlockGlue (e : Fin m × Fin w ↪ Fin N) (x : Fin N → Bool)
    (y : Fin m → Fin w → Bool) :
    AgreeOff e (trialBlockGlue e x y) x := agreeOff_glue e (fun j => y j.1 j.2) x

theorem mem_range_trialBlockGlue (e : Fin m × Fin w ↪ Fin N) (x y : Fin N → Bool) :
    y∈Set.range (trialBlockGlue e x) ↔ AgreeOff e y x := by
  constructor
  · rintro ⟨z,rfl⟩
    exact agreeOff_of_trialBlockGlue e x z
  · intro h
    refine ⟨fun i j => y (e (i,j)),?_⟩
    exact glue_comp_of_agreeOff h

private theorem trialBlock_pairwise (e : Fin m × Fin w ↪ Fin N) :
    (List.ofFn (trialBlock e)).Pairwise (fun a b => ∀ i j, a i≠b j) := by
  rw [List.pairwise_ofFn]
  intro i j hij u v h
  exact (ne_of_lt hij) (congrArg Prod.fst (e.injective h))

/-- The gate list applying the same local circuit independently in each round. -/
def trialBlockCircuit (e : Fin m × Fin w ↪ Fin N) (C : Circuit w) : Circuit N :=
  (List.ofFn (trialBlock e)).flatMap (Circuit.mapWires · C)

theorem trialBlockCircuit_matrix (e : Fin m × Fin w ↪ Fin N) (C : Circuit w) (y x : Fin N → Bool) :
    (Circuit.matrix (trialBlockCircuit e C) : Matrix _ _ ℂ) y x =
      if AgreeOff e y x then
        ∏ i : Fin m, (Circuit.matrix C : Matrix _ _ ℂ) (y ∘ trialBlock e i) (x ∘ trialBlock e i)
      else 0 := by
  classical
  rw [trialBlockCircuit,Circuit.matrix_flatMap_mapWires C _ (trialBlock_pairwise e)]
  have he : (∀ j, (∀ a∈List.ofFn (trialBlock e), ∀ i, a i≠j) → y j=x j) ↔ AgreeOff e y x := by
    constructor
    · intro h j hj
      apply h j
      intro a ha i
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha
      exact hj (k,i)
    · intro h j hj
      apply h j
      intro i
      exact hj (trialBlock e i.1) (List.mem_ofFn.mpr ⟨i.1,rfl⟩) i.2
  by_cases h : AgreeOff e y x
  · rw [ite_eq_left (he.mpr h),ite_eq_left h,List.map_ofFn,List.prod_ofFn]
    rfl
  · rw [ite_eq_right (he.not.mpr h),ite_eq_right h]

/-- Pulling a count threshold back through the independent trial bank gives
the repeated local acceptance effect, also for entangled input columns. -/
theorem trialBlockCircuit_countEffect {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : Fin m × Fin w ↪ Fin N) (C : Circuit w) (base : Fin N → Bool)
    (init : κ → Fin w → Bool)
    (out : (Fin w → Bool) → Bool) (T : ℕ) :
    let V : Matrix (Fin w → Bool) κ ℂ := fun y x => (Circuit.matrix C : Matrix _ _ ℂ) y (init x)
    let W : Matrix (Fin N → Bool) (Fin m → κ) ℂ := fun y x =>
      (Circuit.matrix (trialBlockCircuit e C) : Matrix _ _ ℂ) y
        (trialBlockGlue e base (init ∘ x))
    Vᴴ*V=1 →
    matrixPullback W (basisReadout (fun y =>
      decide ((T : ℝ)≤binarySuccessCount (fun i : Fin m => out (y ∘ trialBlock e i))))) =
      repeatedTestAcceptance (matrixPullback V (basisReadout out)) m (T : ℝ) := by
  intro V W hV
  let ρ := trialBlockGlue e base
  let o (y : Fin N → Bool) := decide ((T : ℝ)≤binarySuccessCount (fun i : Fin m => out (y ∘ trialBlock e i)))
  have hRows (y : Fin m → Fin w → Bool) (x : Fin m → κ) :
      W (ρ y) x=siteTensor (fun _ : Fin m => V) y x := by
    change (Circuit.matrix (trialBlockCircuit e C) : Matrix _ _ ℂ) (ρ y) (ρ (init ∘ x)) = _
    rw [trialBlockCircuit_matrix,if_pos
      ((agreeOff_of_trialBlockGlue e base y).trans
        (agreeOff_of_trialBlockGlue e base (init ∘ x)).symm)]
    simp only [ρ,trialBlockGlue_on,siteTensor_apply]
    rfl
  have hOff (y : Fin N → Bool) (hy : y∉Set.range ρ) (x : Fin m → κ) : W y x=0 := by
    change (Circuit.matrix (trialBlockCircuit e C) : Matrix _ _ ℂ) y (ρ (init ∘ x)) = 0
    rw [trialBlockCircuit_matrix]
    apply if_neg
    intro h
    exact hy ((mem_range_trialBlockGlue e base y).mpr
      (h.trans (agreeOff_of_trialBlockGlue e base (init ∘ x))))
  have hEffect := pushCoinDilation_pullback ρ W (siteTensor (fun _ : Fin m => V)) o hRows hOff
  have hDiag : basisReadout (o ∘ ρ)=coherentRepeatedReadout out m T := by
    unfold basisReadout coherentRepeatedReadout
    congr 1
    funext y
    change (if o (ρ y) then (1:ℂ) else 0) = if (T : ℝ)≤binarySuccessCount (out ∘ y) then 1 else 0
    simp only [o,ρ,trialBlockGlue_on,decide_eq_true_eq]
    rfl
  rw [hDiag,coherentRepeatedReadout_effect V hV] at hEffect
  exact hEffect

/-- Orthogonal labels of the computational output make the pullback of a
coherent sum of equally weighted branches the weighted sum of their effects. -/
theorem tagged_trial_effect {σ τ ι : Type*} [Fintype σ] [Fintype τ] [DecidableEq τ]
    (tag : τ → σ) (U : σ → Matrix τ ι ℂ) (o : τ → Bool) (c : ℂ)
    (h : ∀ r y x, tag y≠r → U r y x=0) :
    matrixPullback (c • ∑ r, U r) (basisReadout o) =
      (star c*c) • ∑ r, matrixPullback (U r) (basisReadout o) := by
  classical
  ext x y : 1
  simp only [readout_pullback_entry,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  have hSum (z : τ) (i : ι) : (∑ r, U r z i)=U (tag z) z i := by
    rw [Finset.sum_eq_single (tag z)]
    · intro r _ hr
      exact h r z i (Ne.symm hr)
    · simp
  simp_rw [hSum]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ)]
  apply Finset.sum_congr rfl
  intro z _
  by_cases ho : o z=true
  · simp only [ho,ite_true,star_mul,mul_comm (star (U (tag z) z x)) (star c)]
    rw [Finset.sum_eq_single (tag z)]
    · ring
    · intro r _ hr
      simp [h r z x (Ne.symm hr)]
    · simp
  · have ho' : o z=false := Bool.eq_false_iff.mpr ho
    simp [ho']


end
end QMA1D
