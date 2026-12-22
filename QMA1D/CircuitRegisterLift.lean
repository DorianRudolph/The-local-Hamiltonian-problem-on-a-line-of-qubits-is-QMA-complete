import QMA1D.ReversibleCircuitGates

/-! Embed a finite gate list into a larger register and preserve its action on each spectator slice. -/

namespace QMA1D

open Matrix

def pairCircuitRegisterSplit (n m : ℕ) : (Fin (n+m) → Bool) ≃ (Fin n → Bool) × (Fin m → Bool) where
  toFun z := (fun i => z (Fin.castAdd m i),fun j => z (Fin.natAdd n j))
  invFun z := Fin.addCases z.1 z.2
  left_inv z := by funext i; exact Fin.addCases (fun j => by simp) (fun j => by simp) i
  right_inv z := by cases z; simp

def CircuitPairInstruction.liftLeft {n : ℕ} (m : ℕ) (g : CircuitPairInstruction n) : CircuitPairInstruction (n+m) :=
  ⟨Fin.castAdd m g.left,Fin.castAdd m g.right,fun h => g.distinct (Fin.ext (congrArg (fun k : Fin (n+m) => k.val) h)),g.gate⟩

private theorem wirePairMatrix_liftLeft {n m : ℕ} (G : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin n)
    (x y : Fin n → Bool) (a b : Fin m → Bool) :
    wirePairMatrix G (Fin.castAdd m i) (Fin.castAdd m j)
      ((pairCircuitRegisterSplit n m).symm (x,a)) ((pairCircuitRegisterSplit n m).symm (y,b)) =
        if a=b then wirePairMatrix G i j x y else 0 := by
  have hl (z s) (i : Fin n) : (pairCircuitRegisterSplit n m).symm (z,s) (Fin.castAdd m i)=z i := by
    simp [pairCircuitRegisterSplit]
  have hr (z s) (i : Fin m) : (pairCircuitRegisterSplit n m).symm (z,s) (Fin.natAdd n i)=s i := by
    simp [pairCircuitRegisterSplit]
  have h (k : Fin m) (l : Fin n) : Fin.natAdd n k ≠ Fin.castAdd m l := by
    intro he
    have hV := congrArg Fin.val he
    have hL := l.isLt
    simp only [Fin.val_natAdd,Fin.val_castAdd] at hV
    omega
  have hs : (∀ k : Fin (n+m), k≠Fin.castAdd m i → k≠Fin.castAdd m j →
      (pairCircuitRegisterSplit n m).symm (x,a) k=(pairCircuitRegisterSplit n m).symm (y,b) k) ↔
      (∀ k : Fin n, k≠i → k≠j → x k=y k) ∧ a=b := by
    constructor
    · intro he
      constructor
      · intro k hi hj
        simpa only [hl] using he (Fin.castAdd m k) (fun h => hi (Fin.ext (congrArg (fun k : Fin (n+m) => k.val) h)))
          (fun h => hj (Fin.ext (congrArg (fun k : Fin (n+m) => k.val) h)))
      · funext k
        simpa only [hr] using he (Fin.natAdd n k) (h k i) (h k j)
    · rintro ⟨hData,rfl⟩ k
      refine Fin.addCases ?_ ?_ k
      · intro l hi hj
        simp only [hl]
        exact hData l (fun e => hi (congrArg (Fin.castAdd m) e)) (fun e => hj (congrArg (Fin.castAdd m) e))
      · intro l _ _
        simp only [hr]
  simp only [wirePairMatrix,Matrix.of_apply,hl,hs]
  split_ifs <;> simp_all

theorem CircuitPairInstruction.liftLeft_vector {n m : ℕ} (g : CircuitPairInstruction n)
    (x : (Fin (n+m) → Bool) → ℂ) (z : Fin n → Bool) (b : Fin m → Bool) :
    (circuitPairTransform (g.liftLeft m) *ᵥ x) ((pairCircuitRegisterSplit n m).symm (z,b)) =
      (circuitPairTransform g *ᵥ (fun t => x ((pairCircuitRegisterSplit n m).symm (t,b)))) z := by
  rw [Matrix.mulVec,Matrix.mulVec,dotProduct,dotProduct]
  let e := pairCircuitRegisterSplit n m
  rw [← Fintype.sum_equiv e.symm _ _ (fun y => rfl),Fintype.sum_prod_type]
  simp only [e,circuitPairTransform,CircuitPairInstruction.liftLeft,wirePairMatrix_liftLeft,ite_mul,zero_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hz
    simp [Ne.symm hz]
  · simp

theorem pairCircuitVector_liftLeft {n m : ℕ} (g : List (CircuitPairInstruction n))
    (x : (Fin (n+m) → Bool) → ℂ) (z : Fin n → Bool) (b : Fin m → Bool) :
    pairCircuitVector (g.map (CircuitPairInstruction.liftLeft m)) x ((pairCircuitRegisterSplit n m).symm (z,b)) =
      pairCircuitVector g (fun t => x ((pairCircuitRegisterSplit n m).symm (t,b))) z := by
  induction g generalizing x z with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.map_cons,pairCircuitVector,List.foldl_cons]
    rw [show (gs.map (CircuitPairInstruction.liftLeft m)).foldl (fun x g => circuitPairTransform g *ᵥ x)
      (circuitPairTransform (g.liftLeft m) *ᵥ x) ((pairCircuitRegisterSplit n m).symm (z,b))=
      pairCircuitVector gs (fun t => (circuitPairTransform (g.liftLeft m) *ᵥ x)
        ((pairCircuitRegisterSplit n m).symm (t,b))) z from ih _ _]
    simp only [CircuitPairInstruction.liftLeft_vector,pairCircuitVector]

def CircuitPairInstruction.relabel {n m : ℕ} (e : Fin n ≃ Fin m) (g : CircuitPairInstruction n) :
    CircuitPairInstruction m :=
  ⟨e g.left,e g.right,fun h => g.distinct (e.injective h),g.gate⟩

private theorem wirePairMatrix_relabel {n m : ℕ} (e : Fin n ≃ Fin m)
    (G : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin n) (x y : Fin m → Bool) :
    wirePairMatrix G (e i) (e j) x y = wirePairMatrix G i j (x ∘ e) (y ∘ e) := by
  have he : (∀ k : Fin m, k≠e i → k≠e j → x k=y k) ↔
      (∀ k : Fin n, k≠i → k≠j → x (e k)=y (e k)) := by
    constructor
    · intro h k hi hj
      exact h (e k) (fun h => hi (e.injective h)) (fun h => hj (e.injective h))
    · intro h k hi hj
      obtain ⟨q,rfl⟩ := e.surjective k
      exact h q (fun h => hi (congrArg e h)) (fun h => hj (congrArg e h))
  simp only [wirePairMatrix,Matrix.of_apply,Function.comp_apply,he]

private theorem circuitPairTransform_relabel {n m : ℕ} (e : Fin n ≃ Fin m)
    (g : CircuitPairInstruction n) (x : (Fin m → Bool) → ℂ) (z : Fin m → Bool) :
    (circuitPairTransform (g.relabel e) *ᵥ x) z =
      (circuitPairTransform g *ᵥ fun y => x (y ∘ e.symm)) (z ∘ e) := by
  let E : (Fin m → Bool) ≃ (Fin n → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  simp only [Matrix.mulVec,dotProduct,circuitPairTransform,CircuitPairInstruction.relabel,wirePairMatrix_relabel]
  apply Fintype.sum_equiv E
  intro y
  have h : E y ∘ e.symm=y := by funext i; simp [E]
  rw [h]
  rfl

theorem pairCircuitVector_relabel {n m : ℕ} (e : Fin n ≃ Fin m) (g : List (CircuitPairInstruction n))
    (x : (Fin m → Bool) → ℂ) (z : Fin m → Bool) :
    pairCircuitVector (g.map (CircuitPairInstruction.relabel e)) x z =
      pairCircuitVector g (fun y => x (y ∘ e.symm)) (z ∘ e) := by
  induction g generalizing x z with
  | nil => simp [pairCircuitVector, Function.comp_def]
  | cons a g ih =>
    change pairCircuitVector (g.map (CircuitPairInstruction.relabel e)) (circuitPairTransform (a.relabel e) *ᵥ x) z = _
    rw [ih]
    change _ = pairCircuitVector g (circuitPairTransform a *ᵥ (fun y => x (y ∘ e.symm))) (z ∘ e)
    apply congrArg (fun v => pairCircuitVector g v (z ∘ e))
    funext y
    rw [circuitPairTransform_relabel]
    simp [Function.comp_def]

def CircuitPairInstruction.liftRight {n : ℕ} (m : ℕ) (g : CircuitPairInstruction n) :
    CircuitPairInstruction (m+n) :=
  (g.liftLeft m).relabel finAddFlip

theorem pairCircuitVector_liftRight {n m : ℕ} (g : List (CircuitPairInstruction m))
    (x : (Fin (n+m) → Bool) → ℂ) (a : Fin n → Bool) (z : Fin m → Bool) :
    pairCircuitVector (g.map (CircuitPairInstruction.liftRight n)) x ((pairCircuitRegisterSplit n m).symm (a,z)) =
      pairCircuitVector g (fun t => x ((pairCircuitRegisterSplit n m).symm (a,t))) z := by
  have hSwap (a : Fin n → Bool) (b : Fin m → Bool) :
      ((pairCircuitRegisterSplit n m).symm (a,b)) ∘ finAddFlip =
        (pairCircuitRegisterSplit m n).symm (b,a) := by
    funext i
    exact Fin.addCases (fun j => by simp [pairCircuitRegisterSplit,Function.comp_def])
      (fun j => by simp [pairCircuitRegisterSplit,Function.comp_def]) i
  have hSwap' (a : Fin n → Bool) (b : Fin m → Bool) :
      ((pairCircuitRegisterSplit m n).symm (b,a)) ∘ finAddFlip.symm =
        (pairCircuitRegisterSplit n m).symm (a,b) := by
    rw [← hSwap]
    funext i
    simp [Function.comp_def]
  have hMap : g.map (CircuitPairInstruction.liftRight n) =
      (g.map (CircuitPairInstruction.liftLeft n)).map (CircuitPairInstruction.relabel finAddFlip) := by
    rw [List.map_map]
    rfl
  rw [hMap]
  rw [pairCircuitVector_relabel, hSwap, pairCircuitVector_liftLeft]
  simp only [hSwap']

end QMA1D
