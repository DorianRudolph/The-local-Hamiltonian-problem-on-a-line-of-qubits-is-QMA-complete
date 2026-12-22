import QMA1D.BinaryGCD
import Mathlib.Data.Rat.Lemmas

/-! Computing reduced rational numerator and denominator magnitudes by binary arithmetic. -/

namespace QMA1D

structure BinaryRationalResult where
  numerator : List Bool
  denominator : List Bool
  cost : ℕ

def binaryRationalNormalize (xs ys : List Bool) : BinaryRationalResult :=
  let w := max xs.length ys.length
  let g := binaryGCDColumns w w xs ys
  let n := binaryDivideColumns g.1 xs
  let d := binaryDivideColumns g.1 ys
  ⟨n.quotient,d.quotient,g.2+n.cost+d.cost+w+1⟩

theorem binaryDivision_quotient (xs ys : List Bool) (hy : 0<binaryValueLE ys) :
    binaryValueLE (binaryDivideColumns ys xs).quotient=binaryValueLE xs/binaryValueLE ys := by
  obtain ⟨he,h⟩ := binaryDivideColumns_spec xs ys hy
  conv_rhs => rw [he,mul_comm (binaryValueLE (binaryDivideColumns ys xs).quotient),Nat.mul_add_div hy,
    Nat.div_eq_of_lt h,add_zero]

private theorem binaryGCDColumns_length {w f : ℕ} (xs ys : List Bool) (hx : xs.length≤w) (hy : ys.length≤w) :
    (binaryGCDColumns w f xs ys).1.length≤w := by
  induction f generalizing xs ys with
  | zero => exact hx
  | succ f ih =>
    rw [binaryGCDColumns]
    split
    · exact hx
    · dsimp only
      split
      · exact hy
      · let r := (binaryDivideColumns ys xs).remainder.take w
        let s := (binaryDivideColumns r ys).remainder.take w
        have ht := ih r s (by simp [r]) (by simp [s])
        cases he : binaryGCDColumns w f r s with
        | mk g cost =>
          simpa only [he] using ht

theorem binaryRationalNormalize_values (xs ys : List Bool) (hy : 0<binaryValueLE ys) :
    let a := binaryValueLE xs
    let b := binaryValueLE ys
    let r := binaryRationalNormalize xs ys
    binaryValueLE r.numerator=a/(a.gcd b) ∧ binaryValueLE r.denominator=b/(a.gcd b) := by
  intro a b r
  let w := max xs.length ys.length
  let g := (binaryGCDColumns w w xs ys).1
  have hg : binaryValueLE g=a.gcd b := (binaryGCDColumns_spec xs ys (le_max_left ..) (le_max_right ..)).1
  have hh : 0<binaryValueLE g := hg.symm ▸ Nat.gcd_pos_of_pos_right _ hy
  exact ⟨(binaryDivision_quotient xs g hh).trans (by rw [hg]),
    (binaryDivision_quotient ys g hh).trans (by rw [hg])⟩

theorem binaryRationalNormalize_exact (xs ys : List Bool) (hy : 0<binaryValueLE ys) :
    let R := binaryRationalNormalize xs ys
    let n := binaryValueLE R.numerator
    let d := binaryValueLE R.denominator
    0<d ∧ n.Coprime d ∧ (n : ℚ)/d=(binaryValueLE xs : ℚ)/binaryValueLE ys := by
  intro R n d
  let w := max xs.length ys.length
  let g := (binaryGCDColumns w w xs ys).1
  let a := binaryValueLE xs
  let b := binaryValueLE ys
  let D := a.gcd b
  have hg : binaryValueLE g=D := (binaryGCDColumns_spec xs ys (le_max_left _ _) (le_max_right _ _)).1
  have hD : 0<D := Nat.gcd_pos_of_pos_right _ hy
  have hg₀ : 0<binaryValueLE g := hg.symm ▸ hD
  have hn : n=a/D := (binaryDivision_quotient xs g hg₀).trans (by rw [hg])
  have hd : d=b/D := (binaryDivision_quotient ys g hg₀).trans (by rw [hg])
  have h₀ : n*D=a := by rw [hn]; exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have h₁ : d*D=b := by rw [hd]; exact Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hd₀ : 0<d := by
    by_contra! h
    have h' : d=0 := by omega
    rw [h',zero_mul] at h₁
    exact hy.ne' h₁.symm
  refine ⟨hd₀,?_,?_⟩
  · rw [hn,hd]
    exact Nat.coprime_div_gcd_div_gcd hD
  · change (n : ℚ)/d=(a : ℚ)/b
    have h₀Q : (n : ℚ)*(D : ℚ)=(a : ℚ) := by exact_mod_cast h₀
    have h₁Q : (d : ℚ)*(D : ℚ)=(b : ℚ) := by exact_mod_cast h₁
    rw [← h₀Q,← h₁Q,mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hD.ne')]

theorem binaryRationalNormalize_size_cost {w : ℕ} (xs ys : List Bool) (hx : xs.length≤w) (hy : ys.length≤w) :
    let R := binaryRationalNormalize xs ys
    R.numerator.length=xs.length ∧ R.denominator.length=ys.length ∧
    R.cost≤(w+2)*(2*(1+w*(16*w+8))+8*w+16) := by
  intro R
  let k := max xs.length ys.length
  let g := binaryGCDColumns k k xs ys
  let B := 1+w*(16*w+8)
  let C := 2*B+8*w+16
  have hk : k≤w := max_le hx hy
  have hG : g.1.length≤w := (binaryGCDColumns_length xs ys (le_max_left _ _) (le_max_right _ _)).trans hk
  have hQ : g.2≤(w+1)*C := by
    refine (binaryGCDColumns_cost (w := k) (f := k) xs ys (le_max_left _ _) (le_max_right _ _)).trans ?_
    dsimp only [C,B]
    gcongr
  have hDiv (u : List Bool) (hu : u.length≤w) : (binaryDivideColumns g.1 u).cost≤B := by
    refine (binaryDivideColumns_cost u g.1).2.2.trans ?_
    dsimp only [B]
    rw [show 16*w=8*(w+w) by omega]
    gcongr
  refine ⟨(binaryDivideColumns_cost xs g.1).1,(binaryDivideColumns_cost ys g.1).1,?_⟩
  change g.2+(binaryDivideColumns g.1 xs).cost+(binaryDivideColumns g.1 ys).cost+k+1≤(w+2)*C
  calc
    _ ≤ (w+1)*C+B+B+w+1 := by gcongr; exact hDiv xs hx; exact hDiv ys hy
    _ ≤ (w+1)*C+C := by dsimp only [C]; omega
    _ = _ := by ring

end QMA1D
