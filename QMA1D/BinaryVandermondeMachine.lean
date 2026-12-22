import QMA1D.BinaryVandermondeSolve
import QMA1D.BinaryExpressionSums
import QMA1D.RationalExpressionProgram

/-! A tape implementation of the Vandermonde solve for each fixed maximum
degree. All initial registers contain literal inputs or constants. -/

namespace QMA1D

open Turing BinaryRationalExpression

set_option maxHeartbeats 1500000

private def linearMultiplyExpressions (a : BinaryRational) :
    List BinaryRationalExpression → List BinaryRationalExpression
  | [] => [word rationalBinaryZero]
  | c::cs =>
    let r := linearMultiplyExpressions a cs
    ((word a).negate.mul c)::((r.headD (word rationalBinaryZero)).add c)::r.tail

private theorem linearMultiplyExpressions_run (a : BinaryRational) (cs : List BinaryRationalExpression) :
    (linearMultiplyExpressions a cs).map (fun c => c.run.1)=
      (binaryMultiplyLinear a (cs.map (fun c => c.run.1))).1 := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp only [linearMultiplyExpressions,binaryMultiplyLinear,List.map_cons,List.map_tail,
      BinaryRationalExpression.mul,BinaryRationalExpression.add,run,BinaryRationalFoldOp.applyBinary]
    have h : ((linearMultiplyExpressions a cs).headD (word rationalBinaryZero)).run.1=
        ((linearMultiplyExpressions a cs).map (fun c => c.run.1)).headD rationalBinaryZero := by
      exact (List.headD_map (f := fun c : BinaryRationalExpression => c.run.1)
        (l := linearMultiplyExpressions a cs) (a := word rationalBinaryZero)).symm
    rw [h,ih]

private def linearProductExpressions (a : BinaryRationalExpression) :
    List BinaryRational → List BinaryRationalExpression
  | [] => [a]
  | b::bs => linearMultiplyExpressions b (linearProductExpressions a bs)

private theorem linearProductExpressions_run (a : BinaryRationalExpression) (bs : List BinaryRational) :
    (linearProductExpressions a bs).map (fun c => c.run.1)=(binaryLinearProduct a.run.1 bs).1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [linearProductExpressions,linearMultiplyExpressions_run,ih,binaryLinearProduct]

private theorem zeroLiteral_fits (w : ℕ) (hw : 1 ≤ w) :
    (word rationalBinaryZero).literalsBounded w := by
  refine ⟨rationalBinaryZero_canonical,?_⟩
  rw [rationalBinaryZero_value]
  exact ratFitsBits_mono hw (by norm_num [RatFitsBits])

private theorem oneLiteral_fits (w : ℕ) (hw : 1 ≤ w) :
    (word BinaryRationalFoldOp.product.baseBinary).literalsBounded w := by
  obtain ⟨hc,he,hb⟩ := BinaryRationalFoldOp.baseBinary_spec .product
  exact ⟨hc,he.symm ▸ ratFitsBits_mono hw hb⟩

private theorem linearMultiplyExpressions_bounds (a : BinaryRational) (cs : List BinaryRationalExpression) (w S : ℕ)
    (hw : 1 ≤ w) (hA : (word a).literalsBounded w) (h : ∀ c∈cs, c.literalsBounded w ∧ c.size ≤ S) :
    ∀ x∈linearMultiplyExpressions a cs, x.literalsBounded w ∧ x.size ≤ 2*S+4 := by
  induction cs with
  | nil =>
    intro x hX
    obtain rfl : x=word rationalBinaryZero := List.mem_singleton.mp hX
    exact ⟨zeroLiteral_fits w hw,by simp only [size]; omega⟩
  | cons c cs ih =>
    obtain ⟨hc,hs⟩ := h c (List.mem_cons_self ..)
    have hT (x) (hx : x∈cs) := h x (List.mem_cons_of_mem _ hx)
    let r := linearMultiplyExpressions a cs
    let f := r.headD (word rationalBinaryZero)
    have hF : f.literalsBounded w ∧ f.size ≤ S+3 := by
      cases cs with
      | nil => exact ⟨zeroLiteral_fits w hw,by change 1 ≤ S+3; omega⟩
      | cons b bs =>
        have hb := hT b (List.mem_cons_self ..)
        change ((word a).negate.mul b).literalsBounded w ∧ ((word a).negate.mul b).size ≤ S+3
        exact ⟨⟨hA,hb.1⟩,by simp only [mul_size,size]; omega⟩
    intro x hx
    change x∈((word a).negate.mul c)::(f.add c)::r.tail at hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨⟨hA,hc⟩,by simp only [mul_size,size]; omega⟩
    rcases List.mem_cons.mp hx with rfl|hx
    · exact ⟨⟨hF.1,hc⟩,by simp only [add_size]; omega⟩
    exact ih hT _ (List.mem_of_mem_tail hx)

private theorem linearProductExpressions_bounds (a : BinaryRationalExpression) (bs : List BinaryRational) (w S : ℕ)
    (hw : 1 ≤ w) (ha : a.literalsBounded w) (hs : a.size ≤ S)
    (h : ∀ b∈bs, (word b).literalsBounded w) :
    ∀ x∈linearProductExpressions a bs, x.literalsBounded w ∧ x.size≤(S+4)*3^bs.length := by
  induction bs with
  | nil =>
    intro x hx
    obtain rfl : x=a := List.mem_singleton.mp hx
    exact ⟨ha,by simp; omega⟩
  | cons b bs ih =>
    intro x hx
    have hA := h b (List.mem_cons_self ..)
    let W := (S+4)*3^bs.length
    have hT : ∀ x∈linearProductExpressions a bs, x.literalsBounded w ∧ x.size ≤ W := ih (fun x hx =>
      h x (List.mem_cons_of_mem _ hx))
    obtain ⟨hc,hcS⟩ := linearMultiplyExpressions_bounds b _ w W hw hA hT x hx
    have hW : 4 ≤ W := (by omega : 4 ≤ S+4).trans (Nat.le_mul_of_pos_right _ (by positivity))
    refine ⟨hc,hcS.trans ?_⟩
    simp only [List.length_cons,pow_succ]
    calc
      2*W+4 ≤ W*3 := by omega
      _ = (S+4)*(3^bs.length*3) := by simp only [W,mul_assoc]

private def denominatorExpression (a : BinaryRational) : List BinaryRational → BinaryRationalExpression
  | [] => word BinaryRationalFoldOp.product.baseBinary
  | b::bs => ((word a).sub (word b)).mul (denominatorExpression a bs)

private theorem denominatorExpression_run (a : BinaryRational) (bs : List BinaryRational) :
    (denominatorExpression a bs).run.1=(binaryRationalFold .product (binaryRationalDifferences a bs).1).1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [denominatorExpression,binaryRationalDifferences,binaryRationalFold,BinaryRationalExpression.mul,
      BinaryRationalExpression.sub,BinaryRationalExpression.add,run,BinaryRationalFoldOp.applyBinary,ih]

private theorem denominatorExpression_bounds (a : BinaryRational) (bs : List BinaryRational) (w : ℕ)
    (hw : 1 ≤ w) (ha : (word a).literalsBounded w) (h : ∀ b∈bs, (word b).literalsBounded w) :
    (denominatorExpression a bs).literalsBounded w ∧ (denominatorExpression a bs).size ≤ 1+5*bs.length := by
  induction bs with
  | nil => exact ⟨oneLiteral_fits w hw,le_rfl⟩
  | cons b bs ih =>
    obtain ⟨hT,hS⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨⟨⟨ha,h b (List.mem_cons_self ..)⟩,hT⟩,?_⟩
    simp only [denominatorExpression,mul_size,BinaryRationalExpression.sub,BinaryRationalExpression.add,size,List.length_cons]
    omega

private def lagrangeExpressions (a v : BinaryRational) (bs : List BinaryRational) : List BinaryRationalExpression :=
  let c := (word v).div (denominatorExpression a bs)
  linearProductExpressions c bs

private theorem lagrangeExpressions_run (a v : BinaryRational) (bs : List BinaryRational) :
    (lagrangeExpressions a v bs).map (fun x => x.run.1)=(binaryLagrangePolynomial a v bs).1 := by
  simp only [lagrangeExpressions,linearProductExpressions_run,binaryLagrangePolynomial,
    BinaryRationalExpression.div,BinaryRationalExpression.mul,run,BinaryRationalFoldOp.applyBinary,
    denominatorExpression_run]

private def interpolationTermSize (N : ℕ) : ℕ := (8+5*N)*3^N

private theorem lagrangeExpressions_bounds (a v : BinaryRational) (bs : List BinaryRational) (w N : ℕ)
    (hw : 1 ≤ w) (ha : (word a).literalsBounded w) (hv : (word v).literalsBounded w)
    (h : ∀ b∈bs, (word b).literalsBounded w) (hN : bs.length ≤ N) :
    ∀ x∈lagrangeExpressions a v bs, x.literalsBounded w ∧ x.size ≤ interpolationTermSize N := by
  let c := (word v).div (denominatorExpression a bs)
  obtain ⟨hd,hS⟩ := denominatorExpression_bounds a bs w hw ha h
  have hc : c.literalsBounded w := ⟨hv,hd⟩
  have hs : c.size ≤ 4+5*N := by simp only [c,div_size,size]; omega
  intro x hx
  obtain ⟨hl,hlS⟩ := linearProductExpressions_bounds c bs w _ hw hc hs h x hx
  refine ⟨hl,hlS.trans ?_⟩
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_right (by decide) hN)
  omega

private def interpolantExpression {n : ℕ} (a v : Fin n → BinaryRational) (i j : Fin n) : BinaryRationalExpression :=
  let bs := (((Finset.univ : Finset (Fin n)).erase j).sort (·≤·)).map a
  ((lagrangeExpressions (a j) (v j) bs)[i.val]?).getD (word rationalBinaryZero)

private theorem interpolantExpression_run {n : ℕ} (a v : Fin n → BinaryRational) (i j : Fin n) :
    (interpolantExpression a v i j).run.1=(binaryVandermondeCoefficient a v i j).1 := by
  unfold interpolantExpression binaryVandermondeCoefficient
  dsimp only
  rw [← lagrangeExpressions_run,List.getElem?_map]
  cases (lagrangeExpressions (a j) (v j) (((Finset.univ.erase j).sort (·≤·)).map a))[i.val]? <;> rfl

private theorem interpolantExpression_bounds {n : ℕ} (a v : Fin n → BinaryRational) (i j : Fin n) (w N : ℕ)
    (hw : 1 ≤ w) (hn : n ≤ N) (ha : ∀ k, (word (a k)).literalsBounded w) (hv : (word (v j)).literalsBounded w) :
    (interpolantExpression a v i j).literalsBounded w ∧ (interpolantExpression a v i j).size ≤ interpolationTermSize N := by
  let s := (Finset.univ : Finset (Fin n)).erase j
  let bs := (s.sort (·≤·)).map a
  have hs : bs.length ≤ n := by
    simp only [bs,List.length_map,Finset.length_sort]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  have hl (x : BinaryRational) (hx : x∈bs) : (word x).literalsBounded w := by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    exact ha k
  let r := lagrangeExpressions (a j) (v j) bs
  have hb := lagrangeExpressions_bounds (a j) (v j) bs w N hw (ha j) hv hl (hs.trans hn)
  change (r[i.val]?.getD (word rationalBinaryZero)).literalsBounded w ∧
    (r[i.val]?.getD (word rationalBinaryZero)).size ≤ interpolationTermSize N
  cases hR : r[i.val]? with
  | none =>
    exact ⟨zeroLiteral_fits w hw,Nat.one_le_iff_ne_zero.mpr (by unfold interpolationTermSize; positivity)⟩
  | some x => exact hb x (List.mem_of_getElem? hR)

private theorem sumList_fold (xs : List BinaryRationalExpression) :
    (sumList xs).run.1=(binaryRationalFold .sum (xs.map (fun q => q.run.1))).1 := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    change (a.run.1.add (sumList xs).run.1).1=
      (a.run.1.add (binaryRationalFold .sum (xs.map (fun x => x.run.1))).1).1
    rw [ih]

structure VandermondeMachineInput (N : ℕ) where
  dimension : ℕ
  dimensionBound : dimension ≤ N
  nodes : Fin dimension → BinaryRational
  values : Fin dimension → BinaryRational
  width : ℕ
  widthValid : 1 ≤ width
  nodesFit : ∀ k, (nodes k).Canonical ∧ RatFitsBits width (nodes k).value
  valuesFit : ∀ k, (values k).Canonical ∧ RatFitsBits width (values k).value

private def vandermondeMachineRecords {N : ℕ} (p : VandermondeMachineInput N) :
    List (RationalExpressionTapeInput (N*(interpolationTermSize N+1))) :=
  List.ofFn fun i : Fin p.dimension =>
    let t := interpolantExpression p.nodes p.values i
    have ht (j) := interpolantExpression_bounds p.nodes p.values i j p.width N p.widthValid
      p.dimensionBound p.nodesFit (p.valuesFit j)
    let E := sumFin t
    have hL : E.literalsBounded p.width := sumFin_bounded t p.width p.widthValid (fun j => (ht j).1)
    have hS : E.size ≤ N*(interpolationTermSize N+1)+1 := by
      have h := sumFin_size_le t (interpolationTermSize N) (fun j => (ht j).2)
      exact h.trans (by have := Nat.mul_le_mul_right (interpolationTermSize N+1) p.dimensionBound; omega)
    ⟨E,p.width,hL,hS⟩

def vandermondeMachineEncoding {N : ℕ} (p : VandermondeMachineInput N) : List (Option (Option RationalProgramLetter)) :=
  encodedRows rationalExpressionProgramEncoding (vandermondeMachineRecords p)

def vandermondeMachineOutput {N : ℕ} (p : VandermondeMachineInput N) : List BinaryRational :=
  List.ofFn fun i : Fin p.dimension => (binaryVandermondeSolve p.nodes p.values i).1

/-- Solve the Vandermonde system for a fixed degree bound, by evaluated
Lagrange coefficients and the verified rational register interpreter. -/
noncomputable def binaryVandermondeSolve_polytime (N : ℕ) :
    TM2ComputableInPolyTime (vandermondeMachineEncoding (N := N)) (encodedRows binaryRationalWord)
      (vandermondeMachineOutput (N := N)) := by
  let G := rationalExpressionProgramBatch_polytime (N*(interpolationTermSize N+1))
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have he : (vandermondeMachineRecords p).map (fun q => q.expression.run.1)=vandermondeMachineOutput p := by
    simp only [vandermondeMachineRecords,vandermondeMachineOutput,List.map_ofFn,Function.comp_def,sumFin,
      sumList_fold,interpolantExpression_run,binaryVandermondeSolve]
  have h := G.outputsFun (vandermondeMachineRecords p)
  rw [he] at h
  exact h

end QMA1D
