import Mathlib.LinearAlgebra.Lagrange
import QMA1D.ReadoutBounds
import QMA1D.RationalLinearSolveBits
import QMA1D.RationalProgramBits

/-! A determinant-free solve for the rank-one correction of the mediator Vandermonde system. -/

namespace QMA1D

open Matrix Polynomial

set_option maxHeartbeats 1500000

def rationalPolyEval (x : ℚ) : List ℚ → ℚ
  | [] => 0
  | c::cs => c+x*rationalPolyEval x cs

def rationalMultiplyLinear (a : ℚ) : List ℚ → List ℚ
  | [] => [0]
  | c::cs =>
    let r := rationalMultiplyLinear a cs
    (-a*c)::(r.headD 0+c)::r.tail

theorem rationalMultiplyLinear_length (a : ℚ) (u : List ℚ) :
    (rationalMultiplyLinear a u).length=u.length+1 := by
  induction u with
  | nil => rfl
  | cons c cs ih =>
    simp only [rationalMultiplyLinear,List.length_cons,List.length_tail,ih]
    omega

theorem rationalMultiplyLinear_eval (a x : ℚ) (u : List ℚ) :
    rationalPolyEval x (rationalMultiplyLinear a u)=(x-a)*rationalPolyEval x u := by
  induction u with
  | nil => simp [rationalMultiplyLinear,rationalPolyEval]
  | cons c cs ih =>
    have hList : rationalMultiplyLinear a cs≠[] := by
      intro h
      have hh := rationalMultiplyLinear_length a cs
      rw [h] at hh
      simp at hh
    cases hR : rationalMultiplyLinear a cs with
    | nil => exact (hList hR).elim
    | cons h t =>
      simp only [rationalMultiplyLinear,hR,List.headD_cons,List.tail_cons,rationalPolyEval] at ih ⊢
      linarith only [congrArg (fun z => x*z) ih]

def rationalLinearProduct (a : ℚ) : List ℚ → List ℚ
  | [] => [a]
  | c::cs => rationalMultiplyLinear c (rationalLinearProduct a cs)

private theorem rationalLinearProduct_eval (a x : ℚ) (f : List ℚ) :
    rationalPolyEval x (rationalLinearProduct a f)=a*(f.map (x-·)).prod := by
  induction f with
  | nil => simp [rationalLinearProduct,rationalPolyEval]
  | cons c cs ih =>
    rw [rationalLinearProduct,rationalMultiplyLinear_eval,ih,List.map_cons,List.prod_cons]
    ring

theorem rationalLinearProduct_length (a : ℚ) (f : List ℚ) :
    (rationalLinearProduct a f).length=f.length+1 := by
  induction f with
  | nil => rfl
  | cons c cs ih => rw [rationalLinearProduct,rationalMultiplyLinear_length,ih,List.length_cons]

def rationalLagrangeTerm {n : ℕ} (a : Fin n → ℚ) (v : Fin n → ℚ) (j : Fin n) : List ℚ :=
  rationalLinearProduct (v j / ∏ k ∈ Finset.univ.erase j, (a j-a k))
    (((Finset.univ.erase j).sort (·≤·)).map a)

def rationalVandermondeSolve {n : ℕ} (a : Fin n → ℚ) (v : Fin n → ℚ) (i : Fin n) : ℚ :=
  ∑ j : Fin n, ((rationalLagrangeTerm a v j)[i.val]?.getD 0)

def rationalReadoutCorrection {n : ℕ} (a c z g : Fin n → ℚ) (h : ℚ) : Fin n → ℚ :=
  let v := rationalVandermondeSolve a (fun j => z j*g j)
  let w := rationalVandermondeSolve a (fun j => a j^n)
  let ℓ := fun x : Fin n → ℚ => ∑ r : Fin n, c r * h^(n-r.val) * x r
  let scale := ℓ v/(1-ℓ w)
  fun r => v r + scale*w r

private theorem rationalMultiplyLinear_head_bits (p q : ℕ) {a : ℚ} {u : List ℚ}
    (ha : RatFitsBits p a) (hu : ∀ x∈u, RatFitsBits q x) : RatFitsBits (p+q) ((rationalMultiplyLinear a u).headD 0) := by
  cases u with
  | nil => exact ratFitsBits_mono (by have := ratFitsBits_pos ha; omega) (by unfold RatFitsBits; decide : RatFitsBits 1 (0 : ℚ))
  | cons c cs => exact ratFitsBits_mul (ratFitsBits_neg ha) (hu c (List.mem_cons_self ..))

private theorem rationalMultiplyLinear_bits (p q : ℕ) {a : ℚ} {u : List ℚ}
    (ha : RatFitsBits p a) (hu : ∀ x∈u, RatFitsBits q x) :
    ∀ x∈rationalMultiplyLinear a u, RatFitsBits (2*q+p+1) x := by
  induction u with
  | nil =>
    intro x hx
    have he : x=0 := by simpa only [rationalMultiplyLinear,List.mem_singleton] using hx
    subst x
    exact ratFitsBits_mono (by omega) (by unfold RatFitsBits; decide : RatFitsBits 1 (0 : ℚ))
  | cons c cs ih =>
    have hc := hu c (List.mem_cons_self ..)
    have hcs (x : ℚ) (hx : x∈cs) := hu x (List.mem_cons_of_mem _ hx)
    intro x hx
    rw [rationalMultiplyLinear,List.mem_cons,List.mem_cons] at hx
    rcases hx with rfl|rfl|hx
    · exact ratFitsBits_mono (by omega) (ratFitsBits_mul (ratFitsBits_neg ha) hc)
    · exact ratFitsBits_mono (by omega) (ratFitsBits_add (rationalMultiplyLinear_head_bits p q ha hcs) hc)
    · exact ih hcs x (List.mem_of_mem_tail hx)

theorem rationalLinearProduct_bits (p q : ℕ) {a : ℚ} {f : List ℚ}
    (ha : RatFitsBits q a) (hf : ∀ x∈f, RatFitsBits p x) :
    ∀ x∈rationalLinearProduct a f, RatFitsBits ((p+q+1)*3^f.length) x := by
  induction f with
  | nil =>
    intro x hx
    have he : x=a := by simpa only [rationalLinearProduct,List.mem_singleton] using hx
    subst x
    exact ratFitsBits_mono (by simp; omega) ha
  | cons c cs ih =>
    have hc := hf c (List.mem_cons_self ..)
    have hp : p+1≤(p+q+1)*3^cs.length := by
      have h := Nat.le_mul_of_pos_right (p+q+1) (Nat.pow_pos (by decide : 0<3) : 0<(3 : ℕ)^cs.length)
      omega
    intro x hx
    refine ratFitsBits_mono ?_ (rationalMultiplyLinear_bits p _ hc (ih (fun u hu => hf u (List.mem_cons_of_mem _ hu))) x hx)
    rw [List.length_cons,pow_succ]
    conv_rhs => rw [← mul_assoc]
    omega

def rationalVandermondeBits (n p : ℕ) : ℕ :=
  1+n*((2*p+2+n*(2*p+1))*3^n+1)

theorem rationalVandermondeSolve_bits {n : ℕ} (a v : Fin n → ℚ) (p : ℕ) (hp : 0<p)
    (ha : ∀ i, RatFitsBits p (a i)) (hv : ∀ i, RatFitsBits p (v i)) (i : Fin n) :
    RatFitsBits (rationalVandermondeBits n p) (rationalVandermondeSolve a v i) := by
  unfold rationalVandermondeSolve rationalVandermondeBits
  have h (j : Fin n) : RatFitsBits ((2*p+2+n*(2*p+1))*3^n) ((rationalLagrangeTerm a v j)[i.val]?.getD 0) := by
    let s := (Finset.univ : Finset (Fin n)).erase j
    let d := ∏ k ∈ s, (a j-a k)
    let f := (s.sort (·≤·)).map a
    have hs : s.card≤n := (Finset.card_le_card (Finset.subset_univ _)).trans_eq (by simp)
    have hd : RatFitsBits (1+n*(2*p+1)) d :=
      ratFitsBits_mono (by gcongr) (ratFitsBits_finset_product s _ _ (fun k _ => by
        rw [two_mul]; exact ratFitsBits_sub (ha j) (ha k)))
    have hq : RatFitsBits (p+(1+n*(2*p+1))) (v j/d) := by
      by_cases h : d=0
      · rw [h,div_zero]
        exact ratFitsBits_mono (by omega) (by unfold RatFitsBits; decide : RatFitsBits 1 (0 : ℚ))
      · exact ratFitsBits_div (hv j) hd h
    have hf (x : ℚ) (hx : x∈f) : RatFitsBits p x := by
      obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
      exact ha k
    have hLen : f.length≤n := by simpa only [f,List.length_map,Finset.length_sort] using hs
    have hVal := rationalLinearProduct_bits p _ hq hf
    change RatFitsBits _ ((rationalLinearProduct (v j/d) f)[i.val]?.getD 0)
    cases hz : (rationalLinearProduct (v j/d) f)[i.val]? with
    | none =>
      rw [Option.getD_none]
      exact ratFitsBits_mono (Nat.mul_pos (by omega) (Nat.pow_pos (by decide)))
        (by unfold RatFitsBits; decide : RatFitsBits 1 (0 : ℚ))
    | some x =>
      rw [Option.getD_some]
      have hh := hVal x (List.mem_of_getElem? hz)
      refine ratFitsBits_mono ?_ hh
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hLen)
  simpa only [Finset.card_univ,Fintype.card_fin] using ratFitsBits_finset_sum Finset.univ _ _ (fun j _ => h j)

noncomputable section

private theorem rationalPolyEval_sum_range (x : ℚ) (u : List ℚ) :
    rationalPolyEval x u = ∑ r ∈ Finset.range u.length, x^r*u[r]?.getD 0 := by
  induction u with
  | nil => simp [rationalPolyEval]
  | cons c cs ih =>
    rw [rationalPolyEval,List.length_cons,Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,pow_zero,one_mul]
    rw [ih,Finset.mul_sum,add_comm]
    apply congrArg (·+c)
    exact Finset.sum_congr rfl fun r _ => by rw [pow_succ']; ring

private theorem rationalLagrangeTerm_eval {n : ℕ} (a : Fin n → ℚ) (v : Fin n → ℚ) (i j : Fin n)
    (ha : Function.Injective a) :
    rationalPolyEval (a i) (rationalLagrangeTerm a v j) = if i=j then v i else 0 := by
  rw [rationalLagrangeTerm,rationalLinearProduct_eval,List.map_map]
  let s := Finset.univ.erase j
  have hProd : (List.map ((a i - ·) ∘ a) (s.sort (·≤·))).prod =
      ∏ k ∈ s, (a i-a k) := by
    exact (((s.sort_perm_toList (·≤·)).map ((a i - ·) ∘ a)).prod_eq).trans (Finset.prod_map_toList _ _)
  rw [hProd]
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl]
    have hne : (∏ k ∈ Finset.univ.erase i, (a i-a k)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun k hk =>
        sub_ne_zero.mpr (fun h => (Finset.ne_of_mem_erase hk) (ha h).symm))
    exact div_mul_cancel₀ _ hne
  · have hi : i∈Finset.univ.erase j := Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩
    have hz : (∏ k ∈ Finset.univ.erase j, (a i-a k))=0 :=
      Finset.prod_eq_zero hi (sub_self (a i))
    rw [hz,mul_zero,if_neg h]

theorem rationalVandermondeSolve_exact {n : ℕ} (a : Fin n → ℚ) (v : Fin n → ℚ)
    (ha : Function.Injective a) : (Matrix.vandermonde a).mulVec (rationalVandermondeSolve a v)=v := by
  funext i
  have hn : 0<n := Nat.zero_lt_of_lt i.isLt
  have hLength (j : Fin n) : (rationalLagrangeTerm a v j).length=n := by
    rw [rationalLagrangeTerm,rationalLinearProduct_length,List.length_map,Finset.length_sort,
      Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  change (∑ r : Fin n, a i^r.val*∑ j : Fin n, (rationalLagrangeTerm a v j)[r.val]?.getD 0)=v i
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  have h (j : Fin n) : (∑ r : Fin n, a i^r.val*(rationalLagrangeTerm a v j)[r.val]?.getD 0) =
      rationalPolyEval (a i) (rationalLagrangeTerm a v j) := by
    rw [rationalPolyEval_sum_range,hLength]
    exact Fin.sum_univ_eq_sum_range (fun r : ℕ => a i^r * (rationalLagrangeTerm a v j)[r]?.getD 0) n
  simp only [h,rationalLagrangeTerm_eval a v i _ ha]
  simp

theorem rationalReadoutCorrection_solves {n : ℕ} (a c z g : Fin n → ℚ) (h : ℚ)
    (ha : Function.Injective a) (hz : ∀ j, z j≠0)
    (hScale : 1 - (∑ r : Fin n, c r*h^(n-r.val)*rationalVandermondeSolve a (fun j => a j^n) r)≠0) :
    (Matrix.of fun j r => (a j^r.val - c r*h^(n-r.val)*a j^n)/z j).mulVec
      (rationalReadoutCorrection a c z g h)=g := by
  let v := rationalVandermondeSolve a (fun j => z j*g j)
  let w := rationalVandermondeSolve a (fun j => a j^n)
  let ℓ := fun x : Fin n → ℚ => ∑ r : Fin n, c r*h^(n-r.val)*x r
  let ρ := ℓ v/(1-ℓ w)
  let u := rationalReadoutCorrection a c z g h
  have hU (r : Fin n) : u r=v r+ρ*w r := rfl
  have hH : ℓ u=ρ := by
    have hL : ℓ u=ℓ v+ρ*ℓ w := by
      dsimp only [ℓ]
      simp_rw [hU,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hL,show ℓ v=ρ*(1-ℓ w) by exact (div_mul_cancel₀ _ hScale).symm]
    ring
  have hV := rationalVandermondeSolve_exact a (fun j => z j*g j) ha
  have hW := rationalVandermondeSolve_exact a (fun j => a j^n) ha
  funext j
  change (∑ r, ((a j^r.val - c r*h^(n-r.val)*a j^n)/z j)*u r)=g j
  apply mul_right_cancel₀ (hz j)
  have he (r : Fin n) :
      (((a j^r.val - c r*h^(n-r.val)*a j^n)/z j)*u r)*z j =
        (a j^r.val-c r*h^(n-r.val)*a j^n)*u r := by
    rw [mul_right_comm,div_mul_cancel₀ _ (hz j)]
  rw [Finset.sum_mul]
  simp only [he,sub_mul,Finset.sum_sub_distrib]
  have hw (r : Fin n) : c r*h^(n-r.val)*a j^n*u r = a j^n*(c r*h^(n-r.val)*u r) := by ring
  simp only [hw,← Finset.mul_sum]
  change ((Matrix.vandermonde a).mulVec u) j-a j^n*ℓ u=g j*z j
  have huu : u=v+ρ • w := funext hU
  rw [hH,huu,Matrix.mulVec_add,Matrix.mulVec_smul,hV,hW]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

end
end QMA1D
