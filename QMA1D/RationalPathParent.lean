import QMA1D.RationalXYZ
import QMA1D.MediatorRationalTables

/-! The three parent block types and their ordered Clifford coefficients are rational. -/

namespace QMA1D

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def rationalXYZOfTerms {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℚ)
    (bond : ι → Fin (N-1) × PauliAxis) (J : ι → ℚ)
    (site : κ → Fin N × PauliAxis) (h : κ → ℚ) : RationalXYZChain N where
  scalar := c
  exchange e a := ∑ i, if bond i=(e,a) then J i else 0
  field q a := ∑ i, if site i=(q,a) then h i else 0

def pathBlockQubitIndexRat {n : ℕ} : (b : PathParentBlock n) → Fin (pathParentBlockLength b) → ℕ
  | .inl i, q => 4229*i.val+q.val
  | .inr (.inl e), q => 4229*e.val+70+q.val
  | .inr (.inr (e,false)), q => 4229*e.val+7+q.val
  | .inr (.inr (e,true)), q => 4229*e.val+4166+q.rev.val

private theorem pathBlockQubitIndexRat_exact {n : ℕ} (hn : 1≤n) (b : PathParentBlock n) (q : Fin (pathParentBlockLength b)) :
    pathBlockQubitIndexRat b q=(pathBlockQubit hn b q).val := by
  rcases b with b|b|⟨b,_|_⟩ <;> rfl

def pathBlockQubitRat {n : ℕ} (hn : 1≤n) (b : PathParentBlock n) (q : Fin (pathParentBlockLength b)) : Fin (nPath n) :=
  ⟨pathBlockQubitIndexRat b q,(pathBlockQubitIndexRat_exact hn b q).symm ▸ (pathBlockQubit hn b q).isLt⟩

theorem pathBlockQubitRat_exact {n : ℕ} (hn : 1≤n) (b : PathParentBlock n) (q : Fin (pathParentBlockLength b)) :
    pathBlockQubitRat hn b q=pathBlockQubit hn b q := Fin.ext (pathBlockQubitIndexRat_exact hn b q)

def pathBlockBondRat {n : ℕ} (hn : 1≤n) (b : PathParentBlock n) (e : Fin (pathParentBlockLength b-1)) :
    Fin (nPath n-1) :=
  ⟨min (pathBlockQubitIndexRat b (bondLeft e)) (pathBlockQubitIndexRat b (bondRight e)),by
    rw [pathBlockQubitIndexRat_exact hn,pathBlockQubitIndexRat_exact hn]
    exact (pathBlockBond hn b e).isLt⟩

theorem pathBlockBondRat_exact {n : ℕ} (hn : 1≤n) (b : PathParentBlock n) (e : Fin (pathParentBlockLength b-1)) :
    pathBlockBondRat hn b e=pathBlockBond hn b e := by
  apply Fin.ext
  change min (pathBlockQubitIndexRat b (bondLeft e)) (pathBlockQubitIndexRat b (bondRight e))=
    min (pathBlockQubit hn b (bondLeft e)).val (pathBlockQubit hn b (bondRight e)).val
  rw [pathBlockQubitIndexRat_exact hn,pathBlockQubitIndexRat_exact hn]

def rationalPathRotatedBlock {n : ℕ} (hn : 1≤n) (b : PathParentBlock n)
    (H : RationalXYZChain (pathParentBlockLength b)) : RationalXYZChain (nPath n) :=
  let rot := cliffordPerm (pathBlockKind b)
  rationalXYZOfTerms H.scalar
    (fun z : Fin (pathParentBlockLength b-1) × PauliAxis => (pathBlockBondRat hn b z.1,(rot z.2).axis))
    (fun z => H.exchange z.1 z.2)
    (fun z : Fin (pathParentBlockLength b) × PauliAxis => (pathBlockQubitRat hn b z.1,(rot z.2).axis))
    (fun z => H.field z.1 z.2*((rot z.2).sign : ℚ))

def rationalLongitudinalXYZ {q : ℕ} (c : ℚ × (Fin q → ℚ)) : RationalXYZChain q :=
  rationalXYZOfTerms (c.1+∑ p, c.2 p/2) (fun x : Empty => x.elim) (fun x => x.elim)
    (fun p : Fin q => (p,.Z)) (fun p => -(c.2 p/2))

def rationalWeightedParent {q : ℕ} (u : Fin q → ℕ) : RationalXYZChain q where
  scalar := ((q-1 : ℕ) : ℚ)/4
  exchange e a := match a with
    | .X | .Y => -((u (bondLeft e) : ℚ)*(u (bondRight e) : ℚ))/
        (2*((u (bondLeft e) : ℚ)^2+(u (bondRight e) : ℚ)^2))
    | .Z => -1/4
  field j a := match a with
    | .X | .Y => 0
    | .Z =>
      let w (i : Fin q) := (u i : ℚ)^2
      let left := if hj : 0<j.val then
        (let p := w ⟨j.val-1,by omega⟩; (w j-p)/(4*(p+w j))) else 0
      let right := if hj : j.val+1<q then
        (let k := w ⟨j.val+1,hj⟩; -(k-w j)/(4*(w j+k))) else 0
      left+right

def rationalCentralWeightRoot (D : ℕ) (j : Fin D) : ℕ :=
  if j.val=0 ∨ j.val+1=D then 1 else 4*D+j.val+1

def rationalDataParent : RationalXYZChain 7 := ⟨6/4,fun _ _ => -1/4,fun _ _ => 0⟩

def rationalPathParentBlock {n : ℕ} : (b : PathParentBlock n) → RationalXYZChain (pathParentBlockLength b)
  | .inl _ => rationalDataParent
  | .inr (.inl _) => rationalWeightedParent (rationalCentralWeightRoot medD)
  | .inr (.inr _) => rationalWeightedParent (fun j : Fin 63 => j.val+1)

def rationalPathParentXYZ {n : ℕ} (hn : 1≤n) : RationalXYZChain (nPath n) :=
  RationalXYZChain.sum fun b : PathParentBlock n => rationalPathRotatedBlock hn b (rationalPathParentBlock b)

noncomputable section

theorem rationalXYZOfTerms_exact {N : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ] (c : ℚ)
    (bond : ι → Fin (N-1) × PauliAxis) (J : ι → ℚ)
    (site : κ → Fin N × PauliAxis) (h : κ → ℚ) :
    (rationalXYZOfTerms c bond J site h).interpret=
      xyzChainOfTerms (c : ℝ) bond (fun i => (J i : ℝ)) site (fun i => (h i : ℝ)) := by
  unfold rationalXYZOfTerms RationalXYZChain.interpret xyzChainOfTerms
  congr 1 <;> funext i a <;> simp only [Rat.cast_sum,apply_ite,Rat.cast_zero]

theorem rationalPathRotatedBlock_exact {n : ℕ} (hn : 1≤n) (b : PathParentBlock n)
    (H : RationalXYZChain (pathParentBlockLength b)) :
    (rationalPathRotatedBlock hn b H).interpret=pathRotatedBlockXYZ hn b H.interpret := by
  rw [rationalPathRotatedBlock,rationalXYZOfTerms_exact,pathRotatedBlockXYZ]
  simp only [pathBlockQubitRat_exact,pathBlockBondRat_exact,RationalXYZChain.interpret,Rat.cast_mul,Rat.cast_intCast]

theorem rationalLongitudinalXYZ_exact {q : ℕ} (c : ℚ × (Fin q → ℚ)) :
    (rationalLongitudinalXYZ c).interpret=longitudinalXYZ ((c.1 : ℝ),fun j => (c.2 j : ℝ)) := by
  simp only [rationalLongitudinalXYZ,rationalXYZOfTerms_exact,longitudinalXYZ,Rat.cast_add,Rat.cast_sum,
    Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg]
  congr 1
  funext k
  exact k.elim

theorem rationalWeightedParent_exact {q : ℕ} (u : Fin q → ℕ) (w : Fin q → ℝ)
    (hw : ∀ i, w i=(u i : ℝ)^2) : (rationalWeightedParent u).interpret=weightedChainXYZ q w := by
  have hS (e : Fin (q-1)) : Real.sqrt (w (bondLeft e)*w (bondRight e))=(u (bondLeft e) : ℝ)*(u (bondRight e) : ℝ) := by
    rw [hw,hw,← mul_pow,Real.sqrt_sq (by positivity)]
  unfold rationalWeightedParent RationalXYZChain.interpret weightedChainXYZ
  simp only [Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
  congr 1
  · funext e a
    cases a <;> simp only [Rat.cast_div,Rat.cast_neg,Rat.cast_mul,Rat.cast_pow,Rat.cast_add,Rat.cast_one,
      Rat.cast_natCast,Rat.cast_ofNat]
    all_goals first | rfl | change _ = -Real.sqrt (w (bondLeft e)*w (bondRight e)) /
      (2*(w (bondLeft e)+w (bondRight e))); rw [hS,hw,hw]
  · funext j a
    cases a <;> simp only [Rat.cast_zero,Rat.cast_add]
    all_goals try rfl
    split_ifs <;> simp only [Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_neg,Rat.cast_pow,
      Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_add,Rat.cast_zero,hw]

private theorem rationalPathParentBlock_exact {n : ℕ} (b : PathParentBlock n) :
    (rationalPathParentBlock b).interpret=pathParentBlockChain b := by
  rcases b with b|b|b
  · simp only [rationalPathParentBlock,rationalDataParent,RationalXYZChain.interpret,pathParentBlockChain,
      dataParentChain,Rat.cast_div,Rat.cast_ofNat,Rat.cast_neg,Rat.cast_one,Rat.cast_zero]
  · apply rationalWeightedParent_exact
    intro j
    by_cases h : j.val=0 ∨ j.val+1=medD <;> simp [rationalCentralWeightRoot,medWeights,centralWeight,h]
  · apply rationalWeightedParent_exact
    intro j
    simp only [auxWeights,Nat.cast_succ]

theorem rationalPathParentXYZ_exact {n : ℕ} (hn : 1≤n) :
    (rationalPathParentXYZ hn).interpret=pathRotatedParentXYZ hn := by
  simp only [rationalPathParentXYZ,RationalXYZChain.interpret_sum,rationalPathRotatedBlock_exact,rationalPathParentBlock_exact,
    pathRotatedParentXYZ,xyzChainSum,pathRotatedBlockXYZ,xyzChainOfTerms]
  congr 1
  · funext e a
    rw [Fintype.sum_sigma]
  · funext i a
    rw [Fintype.sum_sigma]

end
end QMA1D
