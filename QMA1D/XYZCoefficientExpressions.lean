import QMA1D.BinaryExpressionSums
import QMA1D.RationalPathParent
import QMA1D.ReferenceSourceXYZ

/-! Arithmetic expressions for the scalar, exchange, and field coefficients of an XYZ chain. -/

namespace QMA1D

open BinaryRationalExpression

structure XYZCoefficientExpressions (n : ℕ) where
  scalar : BinaryRationalExpression
  exchange : Fin (n-1) → PauliAxis → BinaryRationalExpression
  field : Fin n → PauliAxis → BinaryRationalExpression

structure BinaryXYZChain (n : ℕ) where
  scalar : BinaryRational
  exchange : Fin (n-1) → PauliAxis → BinaryRational
  field : Fin n → PauliAxis → BinaryRational

def BinaryXYZChain.value {n : ℕ} (H : BinaryXYZChain n) : RationalXYZChain n :=
  ⟨H.scalar.value,fun e a => (H.exchange e a).value,fun i a => (H.field i a).value⟩

namespace XYZCoefficientExpressions

def value {n : ℕ} (H : XYZCoefficientExpressions n) : RationalXYZChain n :=
  ⟨H.scalar.value,fun e a => (H.exchange e a).value,fun i a => (H.field i a).value⟩

def sizeBounded {n : ℕ} (H : XYZCoefficientExpressions n) (s : ℕ) : Prop :=
  H.scalar.size≤s ∧ (∀ e a, (H.exchange e a).size≤s) ∧ ∀ i a, (H.field i a).size≤s

def literalsBounded {n : ℕ} (H : XYZCoefficientExpressions n) (w : ℕ) : Prop :=
  H.scalar.literalsBounded w ∧ (∀ e a, (H.exchange e a).literalsBounded w) ∧ ∀ i a, (H.field i a).literalsBounded w

def constants {n : ℕ} (H : RationalXYZChain n) : XYZCoefficientExpressions n :=
  ⟨inputConstant H.scalar,fun e a => inputConstant (H.exchange e a),fun i a => inputConstant (H.field i a)⟩

@[simp] theorem constants_value {n : ℕ} (H : RationalXYZChain n) : (constants H).value=H := by
  cases H
  simp [constants,value]

theorem constants_size {n : ℕ} (H : RationalXYZChain n) : (constants H).sizeBounded 1 :=
  ⟨le_rfl,fun _ _ => le_rfl,fun _ _ => le_rfl⟩

theorem constants_literals {n w : ℕ} (H : RationalXYZChain n)
    (hS : RatFitsBits w H.scalar) (hEx : ∀ e a, RatFitsBits w (H.exchange e a))
    (hF : ∀ i a, RatFitsBits w (H.field i a)) : (constants H).literalsBounded w :=
  ⟨inputConstant_bound _ _ hS,fun e a => inputConstant_bound _ _ (hEx e a),fun i a => inputConstant_bound _ _ (hF i a)⟩

def add {n : ℕ} (H G : XYZCoefficientExpressions n) : XYZCoefficientExpressions n :=
  ⟨H.scalar.add G.scalar,fun e a => (H.exchange e a).add (G.exchange e a),fun i a => (H.field i a).add (G.field i a)⟩

@[simp] theorem add_value {n : ℕ} (H G : XYZCoefficientExpressions n) : (H.add G).value=H.value.add G.value := rfl

theorem add_size {n s t : ℕ} (H G : XYZCoefficientExpressions n) (hH : H.sizeBounded s) (hG : G.sizeBounded t) :
    (H.add G).sizeBounded (s+t+1) :=
  ⟨Nat.add_le_add_right (Nat.add_le_add hH.1 hG.1) _,fun e a => Nat.add_le_add_right (Nat.add_le_add (hH.2.1 e a) (hG.2.1 e a)) _,
    fun i a => Nat.add_le_add_right (Nat.add_le_add (hH.2.2 i a) (hG.2.2 i a)) _⟩

theorem add_literals {n w : ℕ} (H G : XYZCoefficientExpressions n) (hH : H.literalsBounded w) (hG : G.literalsBounded w) :
    (H.add G).literalsBounded w := ⟨⟨hH.1,hG.1⟩,fun e a => ⟨hH.2.1 e a,hG.2.1 e a⟩,fun i a => ⟨hH.2.2 i a,hG.2.2 i a⟩⟩

def scale {n : ℕ} (c : BinaryRationalExpression) (H : XYZCoefficientExpressions n) : XYZCoefficientExpressions n :=
  ⟨c.mul H.scalar,fun e a => c.mul (H.exchange e a),fun i a => c.mul (H.field i a)⟩

@[simp] theorem scale_value {n : ℕ} (c : BinaryRationalExpression) (H : XYZCoefficientExpressions n) :
    (H.scale c).value=H.value.scale c.value := rfl

theorem scale_size {n s : ℕ} (c : BinaryRationalExpression) (H : XYZCoefficientExpressions n) (hH : H.sizeBounded s) :
    (H.scale c).sizeBounded (c.size+s+1) :=
  ⟨Nat.add_le_add_right (Nat.add_le_add_left hH.1 _) _,fun e a => Nat.add_le_add_right (Nat.add_le_add_left (hH.2.1 e a) _) _,
    fun i a => Nat.add_le_add_right (Nat.add_le_add_left (hH.2.2 i a) _) _⟩

theorem scale_literals {n w : ℕ} (c : BinaryRationalExpression) (H : XYZCoefficientExpressions n)
    (hc : c.literalsBounded w) (hH : H.literalsBounded w) :
    (H.scale c).literalsBounded w := ⟨⟨hc,hH.1⟩,fun e a => ⟨hc,hH.2.1 e a⟩,fun i a => ⟨hc,hH.2.2 i a⟩⟩

def sumFin {n r : ℕ} (H : Fin r → XYZCoefficientExpressions n) : XYZCoefficientExpressions n :=
  ⟨BinaryRationalExpression.sumFin (fun k => (H k).scalar),
    fun e a => BinaryRationalExpression.sumFin (fun k => (H k).exchange e a),
    fun i a => BinaryRationalExpression.sumFin (fun k => (H k).field i a)⟩

@[simp] theorem sumFin_value {n r : ℕ} (H : Fin r → XYZCoefficientExpressions n) :
    (sumFin H).value=RationalXYZChain.sum (fun k => (H k).value) := by
  simp only [sumFin,value,RationalXYZChain.sum,BinaryRationalExpression.sumFin_value]

theorem sumFin_size {n r s : ℕ} (H : Fin r → XYZCoefficientExpressions n) (hH : ∀ k, (H k).sizeBounded s) :
    (sumFin H).sizeBounded (1+r*(s+1)) :=
  ⟨BinaryRationalExpression.sumFin_size_le _ _ (fun k => (hH k).1),
    fun e a => BinaryRationalExpression.sumFin_size_le _ _ (fun k => (hH k).2.1 e a),
    fun i a => BinaryRationalExpression.sumFin_size_le _ _ (fun k => (hH k).2.2 i a)⟩

theorem sumFin_literals {n r w : ℕ} (H : Fin r → XYZCoefficientExpressions n) (hw : 0<w)
    (hH : ∀ k, (H k).literalsBounded w) : (sumFin H).literalsBounded w :=
  ⟨BinaryRationalExpression.sumFin_bounded _ _ hw (fun k => (hH k).1),
    fun e a => BinaryRationalExpression.sumFin_bounded _ _ hw (fun k => (hH k).2.1 e a),
    fun i a => BinaryRationalExpression.sumFin_bounded _ _ hw (fun k => (hH k).2.2 i a)⟩

theorem sumFin_equiv_value {n r : ℕ} {ι : Type*} [Fintype ι] (e : Fin r ≃ ι) (H : ι → XYZCoefficientExpressions n) :
    (sumFin (fun k => H (e k))).value=RationalXYZChain.sum (fun k => (H k).value) := by
  rw [sumFin_value]
  simp only [RationalXYZChain.sum]
  congr 1
  · exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · funext i a
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  · funext i a
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

theorem size_mono {n s t : ℕ} {H : XYZCoefficientExpressions n} (h : H.sizeBounded s) (hSt : s≤t) : H.sizeBounded t :=
  ⟨h.1.trans hSt,fun e a => (h.2.1 e a).trans hSt,fun i a => (h.2.2 i a).trans hSt⟩

theorem literals_mono {n s t : ℕ} {H : XYZCoefficientExpressions n} (h : H.literalsBounded s) (hSt : s≤t) : H.literalsBounded t :=
  ⟨literalsBounded_mono h.1 hSt,fun e a => literalsBounded_mono (h.2.1 e a) hSt,fun i a => literalsBounded_mono (h.2.2 i a) hSt⟩

def ofTerms {n r s : ℕ} (c : BinaryRationalExpression) (b : Fin r → Fin (n-1) × PauliAxis)
    (J : Fin r → BinaryRationalExpression) (q : Fin s → Fin n × PauliAxis) (h : Fin s → BinaryRationalExpression) :
    XYZCoefficientExpressions n where
  scalar := c
  exchange e a := BinaryRationalExpression.sumFin (fun k => if b k=(e,a) then J k else inputConstant 0)
  field i a := BinaryRationalExpression.sumFin (fun k => if q k=(i,a) then h k else inputConstant 0)

theorem ofTerms_value {n r s : ℕ} (c : BinaryRationalExpression) (b : Fin r → Fin (n-1) × PauliAxis)
    (J : Fin r → BinaryRationalExpression) (q : Fin s → Fin n × PauliAxis) (h : Fin s → BinaryRationalExpression) :
    (ofTerms c b J q h).value=rationalXYZOfTerms c.value b (fun k => (J k).value) q (fun k => (h k).value) := by
  simp only [ofTerms,value,rationalXYZOfTerms,BinaryRationalExpression.sumFin_value,apply_ite,inputConstant_value]

theorem ofTerms_equiv_value {n r s : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    (u : Fin r ≃ ι) (v : Fin s ≃ κ) (c : BinaryRationalExpression) (b : ι → Fin (n-1) × PauliAxis)
    (J : ι → BinaryRationalExpression) (q : κ → Fin n × PauliAxis) (h : κ → BinaryRationalExpression) :
    (ofTerms c (fun k => b (u k)) (fun k => J (u k)) (fun k => q (v k)) (fun k => h (v k))).value=
      rationalXYZOfTerms c.value b (fun k => (J k).value) q (fun k => (h k).value) := by
  rw [ofTerms_value]
  simp only [rationalXYZOfTerms]
  congr 1
  · funext e a
    exact Fintype.sum_equiv u _ _ (fun _ => rfl)
  · funext i a
    exact Fintype.sum_equiv v _ _ (fun _ => rfl)

theorem ofTerms_size {n r s t : ℕ} (c : BinaryRationalExpression) (b : Fin r → Fin (n-1) × PauliAxis)
    (J : Fin r → BinaryRationalExpression) (q : Fin s → Fin n × PauliAxis) (h : Fin s → BinaryRationalExpression)
    (ht : 0<t) (hc : c.size≤t) (hJ : ∀ i, (J i).size≤t) (hh : ∀ i, (h i).size≤t) :
    (ofTerms c b J q h).sizeBounded (t+1+(r+s)*(t+1)) := by
  refine ⟨hc.trans (by omega),fun e a => ?_,fun i a => ?_⟩
  · have hs : (BinaryRationalExpression.sumFin (fun k => if b k=(e,a) then J k else inputConstant 0)).size≤1+r*(t+1) :=
      BinaryRationalExpression.sumFin_size_le _ _ (fun k => by split_ifs; exacts [hJ k,ht])
    exact hs.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_right r s)) 1).trans (by omega))
  · have hs : (BinaryRationalExpression.sumFin (fun k => if q k=(i,a) then h k else inputConstant 0)).size≤1+s*(t+1) :=
      BinaryRationalExpression.sumFin_size_le _ _ (fun k => by split_ifs; exacts [hh k,ht])
    exact hs.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_add_left s r)) 1).trans (by omega))

theorem ofTerms_literals {n r s w : ℕ} (c : BinaryRationalExpression) (b : Fin r → Fin (n-1) × PauliAxis)
    (J : Fin r → BinaryRationalExpression) (q : Fin s → Fin n × PauliAxis) (h : Fin s → BinaryRationalExpression)
    (hw : 0<w) (hc : c.literalsBounded w) (hJ : ∀ i, (J i).literalsBounded w) (hh : ∀ i, (h i).literalsBounded w) :
    (ofTerms c b J q h).literalsBounded w := by
  have h₀ := inputConstant_bound 0 w (ratFitsBits_mono hw (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ)))
  refine ⟨hc,fun e a => BinaryRationalExpression.sumFin_bounded _ _ hw (fun k => by split_ifs; exacts [hJ k,h₀]),
    fun i a => BinaryRationalExpression.sumFin_bounded _ _ hw (fun k => by split_ifs; exacts [hh k,h₀])⟩

def roundEntry (p : ℕ) (E : BinaryRationalExpression) : BinaryRational × ℕ :=
  let r := E.run
  let z := binaryDyadicRound p r.1
  (z.1,r.2+z.2+1)

def roundEntryBudget (p w s : ℕ) : ℕ :=
  let W := s*(w+1)
  s*stepBudget W+4*rationalInstructionBudget 2 (W+2*p+2)+2*p+9

theorem roundEntry_spec (p w s : ℕ) (E : BinaryRationalExpression) (h : E.literalsBounded w) (hS : E.size≤s) :
    (roundEntry p E).1.Canonical ∧ (roundEntry p E).1.value=roundDyadicRat p E.value ∧
      (roundEntry p E).2≤roundEntryBudget p w s := by
  obtain ⟨hc,he,hB,hC⟩ := E.run_spec w s h hS
  have hr := binaryDyadicRound_exact p E.run.1 hc
  have hR := binaryDyadicRound_cost p (s*(w+1)) E.run.1 hc hB
  refine ⟨binaryDyadicRound_canonical p _ hc,hr.trans (congrArg (roundDyadicRat p) he),?_⟩
  change E.run.2≤s*stepBudget (s*(w+1)) at hC
  change E.run.2+(binaryDyadicRound p E.run.1).2+1≤_
  dsimp only [roundEntryBudget]
  omega

def roundChain {n : ℕ} (p : ℕ) (H : XYZCoefficientExpressions n) : BinaryXYZChain n × ℕ :=
  let c := roundEntry p H.scalar
  let J := eagerFiniteMatrix (Matrix.of fun e a => roundEntry p (H.exchange e (responseAxisEquiv.symm a)))
  let h := eagerFiniteMatrix (Matrix.of fun i a => roundEntry p (H.field i (responseAxisEquiv.symm a)))
  (⟨c.1,fun e a => (J e (responseAxisEquiv a)).1,fun i a => (h i (responseAxisEquiv a)).1⟩,
    c.2+(∑ e, ∑ a, (J e a).2)+(∑ i, ∑ a, (h i a).2)+xyzCoefficientCount n)

theorem roundChain_spec {n : ℕ} (p w s : ℕ) (H : XYZCoefficientExpressions n)
    (hH : H.literalsBounded w) (hS : H.sizeBounded s) :
    let R := roundChain p H
    R.1.value=H.value.roundDown p ∧ R.2≤xyzCoefficientCount n*(roundEntryBudget p w s+1) := by
  intro R
  let c := roundEntry p H.scalar
  let J := eagerFiniteMatrix (Matrix.of fun e a => roundEntry p (H.exchange e (responseAxisEquiv.symm a)))
  let h := eagerFiniteMatrix (Matrix.of fun i a => roundEntry p (H.field i (responseAxisEquiv.symm a)))
  let W := roundEntryBudget p w s
  have hC := roundEntry_spec p w s H.scalar hH.1 hS.1
  have hJ (e : Fin (n-1)) (a : PauliAxis) := roundEntry_spec p w s (H.exchange e a) (hH.2.1 e a) (hS.2.1 e a)
  have hF (i : Fin n) (a : PauliAxis) := roundEntry_spec p w s (H.field i a) (hH.2.2 i a) (hS.2.2 i a)
  refine ⟨?_,?_⟩
  · simp only [R,roundChain,BinaryXYZChain.value,value,RationalXYZChain.roundDown,eagerFiniteMatrix_apply,Matrix.of_apply,Equiv.symm_apply_apply]
    congr 1
    · exact hC.2.1
    · funext e a
      exact (hJ e a).2.1
    · funext i a
      exact (hF i a).2.1
  · have hJCost : (∑ e : Fin (n-1), ∑ a : Fin 3, (J e a).2)≤(n-1)*(3*W) := by
      calc
        _ ≤ ∑ _ : Fin (n-1), ∑ _ : Fin 3, W := Finset.sum_le_sum (fun e _ => Finset.sum_le_sum (fun a _ => by
          simpa only [J,eagerFiniteMatrix_apply,Matrix.of_apply] using (hJ e (responseAxisEquiv.symm a)).2.2))
        _ = _ := by simp
    have hFCost : (∑ i : Fin n, ∑ a : Fin 3, (h i a).2)≤n*(3*W) := by
      calc
        _ ≤ ∑ _ : Fin n, ∑ _ : Fin 3, W := Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun a _ => by
          simpa only [h,eagerFiniteMatrix_apply,Matrix.of_apply] using (hF i (responseAxisEquiv.symm a)).2.2))
        _ = _ := by simp
    have hCc : c.2≤W := hC.2.2
    change c.2+(∑ e : Fin (n-1), ∑ a : Fin 3, (J e a).2)+(∑ i : Fin n, ∑ a : Fin 3, (h i a).2)+xyzCoefficientCount n≤_
    calc
      _ ≤ W+(n-1)*(3*W)+n*(3*W)+xyzCoefficientCount n := Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add hCc hJCost) hFCost) _
      _ = _ := by unfold xyzCoefficientCount; change _=(1+3*(n-1)+3*n)*(W+1); ring

theorem roundChain_canonical {n : ℕ} (p w s : ℕ) (H : XYZCoefficientExpressions n)
    (hH : H.literalsBounded w) (hS : H.sizeBounded s) :
    let R := (roundChain p H).1
    R.scalar.Canonical ∧ (∀ e a, (R.exchange e a).Canonical) ∧ ∀ i a, (R.field i a).Canonical := by
  intro R
  have hr (v : BinaryRationalExpression) (h₁ : v.literalsBounded w) (h₂ : v.size≤s) := (roundEntry_spec p w s v h₁ h₂).1
  simp only [R,roundChain,eagerFiniteMatrix_apply,Matrix.of_apply,Equiv.symm_apply_apply]
  exact ⟨hr _ hH.1 hS.1,fun e a => hr _ (hH.2.1 e a) (hS.2.1 e a),fun i a => hr _ (hH.2.2 i a) (hS.2.2 i a)⟩

end XYZCoefficientExpressions

end QMA1D
