import QMA1D.BinaryLagrangeTerm

/-! Charged coefficients of the mediator's Vandermonde solve. -/

namespace QMA1D

def binaryVandermondeCoefficient {n : ℕ} (a v : Fin n → BinaryRational) (i j : Fin n) : BinaryRational × ℕ :=
  let js := (Finset.univ.erase j).sort (·≤·)
  let P := binaryLagrangePolynomial (a j) (v j) (js.map a)
  (P.1[i.val]?.getD rationalBinaryZero,P.2+n^2+i.val+2)

theorem binaryVandermondeCoefficient_exact {n : ℕ} (a v : Fin n → BinaryRational) (i j : Fin n)
    (ha : ∀ k, (a k).Canonical) (hv : (v j).Canonical) :
    let c := (binaryVandermondeCoefficient a v i j).1
    c.Canonical ∧ c.value=(rationalLagrangeTerm (fun k => (a k).value) (fun k => (v k).value) j)[i.val]?.getD 0 := by
  let s := (Finset.univ : Finset (Fin n)).erase j
  let f := (s.sort (·≤·)).map a
  let P := binaryLagrangePolynomial (a j) (v j) f
  obtain ⟨hC,hE⟩ := binaryLagrangePolynomial_exact (a j) (v j) f (ha j) hv
    (fun x hx => by obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx; exact ha k)
  have hProd : (f.map (fun b => (a j).value-b.value)).prod=∏ k∈s, ((a j).value-(a k).value) := by
    rw [List.map_map]
    exact (((s.sort_perm_toList (·≤·)).map (fun k => (a j).value-(a k).value)).prod_eq).trans (Finset.prod_map_toList _ _)
  change P.1.map BinaryRational.value=_ at hE
  rw [hProd] at hE
  have he : P.1.map BinaryRational.value=rationalLagrangeTerm (fun k => (a k).value) (fun k => (v k).value) j := by
    rw [hE,rationalLagrangeTerm]
    simp only [f,List.map_map,Function.comp_def,s]
  change (P.1[i.val]?.getD rationalBinaryZero).Canonical ∧ (P.1[i.val]?.getD rationalBinaryZero).value=_
  rw [← he,List.getElem?_map]
  cases h : P.1[i.val]? with
  | none => exact ⟨rationalBinaryZero_canonical,rationalBinaryZero_value⟩
  | some x => exact ⟨hC x (List.mem_of_getElem? h),rfl⟩

theorem binaryVandermondeCoefficient_cost {n : ℕ} (a v : Fin n → BinaryRational) (i j : Fin n) (w : ℕ)
    (ha : ∀ k, (a k).Canonical ∧ RatFitsBits w (a k).value) (hv : (v j).Canonical ∧ RatFitsBits w (v j).value) :
    (binaryVandermondeCoefficient a v i j).2≤binaryLagrangePolynomialBudget n w+n^2+n+2 := by
  let s := (Finset.univ : Finset (Fin n)).erase j
  let f := (s.sort (·≤·)).map a
  have hn : f.length≤n := by
    simp only [f,List.length_map,Finset.length_sort]
    exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  have h := binaryLagrangePolynomial_cost (a j) (v j) f n w (ha j).1 hv.1 (ha j).2 hv.2
    (fun x hx => by obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx; exact ha k) hn
  change (binaryLagrangePolynomial (a j) (v j) f).2+n^2+i.val+2≤_
  have hI := i.isLt
  omega

def binaryVandermondeSolve {n : ℕ} (a v : Fin n → BinaryRational) (i : Fin n) : BinaryRational × ℕ :=
  let terms := List.ofFn (binaryVandermondeCoefficient a v i)
  let S := binaryRationalFold .sum (terms.map Prod.fst)
  (S.1,(terms.map Prod.snd).sum+S.2+n+2)

theorem binaryVandermondeSolve_exact {n : ℕ} (a v : Fin n → BinaryRational) (i : Fin n)
    (ha : ∀ k, (a k).Canonical) (hv : ∀ k, (v k).Canonical) :
    (binaryVandermondeSolve a v i).1.Canonical ∧
      (binaryVandermondeSolve a v i).1.value=rationalVandermondeSolve (fun k => (a k).value) (fun k => (v k).value) i := by
  let terms := List.ofFn (binaryVandermondeCoefficient a v i)
  let L := terms.map Prod.fst
  have h (j : Fin n) := binaryVandermondeCoefficient_exact a v i j ha (hv j)
  have hCanon (x : BinaryRational) (hx : x∈L) : x.Canonical := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    exact (h j).1
  obtain ⟨hS,hEq⟩ := binaryRationalFold_exact .sum L hCanon
  refine ⟨hS,?_⟩
  change (binaryRationalFold .sum L).1.value=_
  rw [hEq]
  change ((L.map BinaryRational.value).foldr (·+·) 0)=_
  rw [← List.sum_eq_foldr]
  simp only [L,terms,List.map_ofFn,Function.comp_def,List.sum_ofFn,rationalVandermondeSolve]
  exact Finset.sum_congr rfl fun j _ => (h j).2

theorem binaryVandermondeCoefficient_bits {n : ℕ} (a v : Fin n → BinaryRational) (i j : Fin n) (w : ℕ)
    (ha : ∀ k, (a k).Canonical ∧ RatFitsBits w (a k).value) (hv : (v j).Canonical ∧ RatFitsBits w (v j).value) :
    let D := binaryLagrangeDenominatorWidth n w
    RatFitsBits ((2*w+D+1)*3^n) (binaryVandermondeCoefficient a v i j).1.value := by
  intro D
  let s := (Finset.univ : Finset (Fin n)).erase j
  let f := (s.sort (·≤·)).map (fun k => (a k).value)
  let d := ∏ k∈s, ((a j).value-(a k).value)
  have hs : s.card≤n := (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
  have hf : f.length≤n := by simpa only [f,List.length_map,Finset.length_sort] using hs
  have hD₀ : RatFitsBits (1+s.card*(2*w+1)) d := ratFitsBits_finset_product s _ _ (fun k _ => by
    rw [two_mul]
    exact ratFitsBits_sub (ha j).2 (ha k).2)
  have hD : RatFitsBits D d := ratFitsBits_mono (Nat.add_le_add_left (Nat.mul_le_mul hs (by omega)) _) hD₀
  have hInit : RatFitsBits (w+D) ((v j).value/d) := ratFitsBits_div_total hv.2 hD
  have hF (y : ℚ) (hy : y∈f) : RatFitsBits w y := by obtain ⟨k,_,rfl⟩ := List.mem_map.mp hy; exact (ha k).2
  have hV := rationalLinearProduct_bits w (w+D) hInit hF
  rw [(binaryVandermondeCoefficient_exact a v i j (fun k => (ha k).1) hv.1).2]
  change RatFitsBits _ ((rationalLinearProduct ((v j).value/d) f)[i.val]?.getD 0)
  cases h : (rationalLinearProduct ((v j).value/d) f)[i.val]? with
  | none =>
    exact ratFitsBits_mono (Nat.mul_pos (by omega) (by positivity)) (by unfold RatFitsBits; decide : RatFitsBits 1 (0:ℚ))
  | some x =>
    have hW : (w+(w+D)+1)*3^f.length≤(2*w+D+1)*3^n :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hf)
    exact ratFitsBits_mono hW (hV x (List.mem_of_getElem? h))

theorem binaryVandermondeSolve_cost {n : ℕ} (a v : Fin n → BinaryRational) (i : Fin n) (w : ℕ)
    (ha : ∀ k, (a k).Canonical ∧ RatFitsBits w (a k).value)
    (hv : ∀ k, (v k).Canonical ∧ RatFitsBits w (v k).value) :
    let D := binaryLagrangeDenominatorWidth n w
    let W := (2*w+D+1)*3^n
    (binaryVandermondeSolve a v i).2≤
      n*(binaryLagrangePolynomialBudget n w+n^2+n+2)+1+n*(rationalInstructionBudget 0 (1+n*(W+1))+2)+n+2 := by
  intro D W
  let terms := List.ofFn (binaryVandermondeCoefficient a v i)
  let L := terms.map Prod.fst
  have hL : L.length=n := by simp [L,terms]
  have hBit (x : BinaryRational) (hx : x∈L) : x.Canonical ∧ RatFitsBits W x.value := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc
    exact ⟨(binaryVandermondeCoefficient_exact a v i j (fun k => (ha k).1) (hv j).1).1,
      binaryVandermondeCoefficient_bits a v i j w ha (hv j)⟩
  have hFold := binaryRationalFold_cost .sum L W (1+n*(W+1)) hBit (by rw [hL])
  rw [hL] at hFold
  have hCosts : (terms.map Prod.snd).sum≤n*(binaryLagrangePolynomialBudget n w+n^2+n+2) := by
    simp only [terms,List.map_ofFn,List.sum_ofFn,Function.comp_def]
    exact (Finset.sum_le_sum (g := fun _ => binaryLagrangePolynomialBudget n w+n^2+n+2)
      (fun j _ => binaryVandermondeCoefficient_cost a v i j w ha (hv j))).trans_eq (by simp)
  change (terms.map Prod.snd).sum+(binaryRationalFold .sum L).2+n+2≤_
  omega

end QMA1D
