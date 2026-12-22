import QMA1D.BinaryDivision

/-! Euclid's algorithm on bounded binary words, with a cubic column budget. -/

namespace QMA1D

private theorem binaryValueLE_append (xs ys : List Bool) :
    binaryValueLE (xs++ys)=binaryValueLE xs+2^xs.length*binaryValueLE ys := by
  induction xs with
  | nil => simp [binaryValueLE]
  | cons a xs ih => simp only [List.cons_append,binaryValueLE,ih,List.length_cons,pow_succ]; ring

theorem binaryValueLE_take (xs : List Bool) (w : ℕ) (h : binaryValueLE xs<2^w) :
    binaryValueLE (xs.take w)=binaryValueLE xs := by
  by_cases hw : xs.length≤w
  · rw [List.take_of_length_le hw]
  · have he := binaryValueLE_append (xs.take w) (xs.drop w)
    rw [List.take_append_drop,List.length_take, min_eq_left (le_of_not_ge hw)] at he
    have hz : binaryValueLE (xs.drop w)=0 := by
      by_contra! hne
      have hh := Nat.le_mul_of_pos_right (2^w) (Nat.pos_of_ne_zero hne)
      omega
    rw [hz,mul_zero,add_zero] at he
    exact he.symm

def binaryZero (xs : List Bool) : Bool := xs.all (!·)

theorem binaryZero_spec (xs : List Bool) : binaryZero xs=true ↔ binaryValueLE xs=0 := by
  induction xs with
  | nil => decide
  | cons a xs ih =>
    cases a
    · change binaryZero xs=true ↔ 0+2*binaryValueLE xs=0
      rw [ih]
      omega
    · change false=true ↔ 1+2*binaryValueLE xs=0
      simp

theorem gcd_mod_right (a b : ℕ) : a.gcd b=b.gcd (a%b) :=
  (Nat.gcd_comm a b).trans ((Nat.gcd_rec b a).trans (Nat.gcd_comm _ _))

theorem binaryDivideColumns_remainder (xs ys : List Bool) (hy : 0<binaryValueLE ys) :
    binaryValueLE (binaryDivideColumns ys xs).remainder=binaryValueLE xs%binaryValueLE ys := by
  obtain ⟨he,hlt⟩ := binaryDivideColumns_spec xs ys hy
  rw [he,Nat.mul_comm (binaryValueLE (binaryDivideColumns ys xs).quotient),Nat.mul_add_mod,Nat.mod_eq_of_lt hlt]

theorem euclid_two_step_lt {b : ℕ} (_hb : 0<b) (r : ℕ) (hr : r<b) (hr₀ : 0<r) :
    2*(b%r)<b := by
  by_cases h : 2*r≤b
  · have hmod := Nat.mod_lt b hr₀
    omega
  · have he : b%r=b-r := by
      rw [Nat.mod_eq_sub_mod (Nat.le_of_lt hr),Nat.mod_eq_of_lt (by omega)]
    omega

/-- Two remainder operations per step guarantee one bit of progress. -/
def binaryGCDColumns (width : ℕ) : ℕ → List Bool → List Bool → List Bool × ℕ
  | 0, xs, _ => (xs,xs.length+1)
  | fuel+1, xs, ys =>
    if binaryZero ys then (xs,xs.length+ys.length+1)
    else
      let d := binaryDivideColumns ys xs
      let r := d.remainder.take width
      if binaryZero r then (ys,d.cost+4*width+8)
      else
        let e := binaryDivideColumns r ys
        let s := e.remainder.take width
        let (g,cost) := binaryGCDColumns width fuel r s
        (g,cost+d.cost+e.cost+8*width+16)

theorem binaryGCDColumns_value {w f : ℕ} (xs ys : List Bool)
    (hx : xs.length≤w) (hy : ys.length≤w) (hf : binaryValueLE ys<2^f) :
    binaryValueLE (binaryGCDColumns w f xs ys).1=Nat.gcd (binaryValueLE xs) (binaryValueLE ys) := by
  induction f generalizing xs ys with
  | zero =>
    have h : binaryValueLE ys=0 := by simpa using hf
    simp [binaryGCDColumns,h]
  | succ f ih =>
    rw [binaryGCDColumns]
    by_cases hz : binaryZero ys=true
    · simp [hz,(binaryZero_spec _).mp hz]
    rw [if_neg hz]
    let d := binaryDivideColumns ys xs
    let r := d.remainder.take w
    have hY : 0<binaryValueLE ys := Nat.pos_of_ne_zero (fun he => hz ((binaryZero_spec _).mpr he))
    have hYW : binaryValueLE ys<2^w := (binaryValueLE_lt_radix ys).trans_le (Nat.pow_le_pow_right (by decide) hy)
    have hD := binaryDivideColumns_spec xs ys hY
    have hR : binaryValueLE r=binaryValueLE xs%binaryValueLE ys :=
      (binaryValueLE_take d.remainder w (hD.2.trans hYW)).trans (binaryDivideColumns_remainder xs ys hY)
    have hRW : binaryValueLE r<binaryValueLE ys := hR ▸ Nat.mod_lt _ hY
    have hStep : Nat.gcd (binaryValueLE xs) (binaryValueLE ys)=Nat.gcd (binaryValueLE ys) (binaryValueLE r) := by
      rw [hR]
      exact gcd_mod_right _ _
    by_cases hzR : binaryZero r=true
    · change binaryValueLE ((if binaryZero r then _ else _) : List Bool × ℕ).1=_
      rw [if_pos hzR,hStep,(binaryZero_spec _).mp hzR,Nat.gcd_zero_right]
    change binaryValueLE ((if binaryZero r then _ else _) : List Bool × ℕ).1=_
    rw [if_neg hzR]
    let e := binaryDivideColumns r ys
    let s := e.remainder.take w
    have hR₀ : 0<binaryValueLE r := Nat.pos_of_ne_zero (fun he => hzR ((binaryZero_spec _).mpr he))
    have hE := binaryDivideColumns_spec ys r hR₀
    have hS : binaryValueLE s=binaryValueLE ys%binaryValueLE r :=
      (binaryValueLE_take e.remainder w (hE.2.trans (hRW.trans hYW))).trans
        (binaryDivideColumns_remainder ys r hR₀)
    have hSm := euclid_two_step_lt hY (binaryValueLE r) hRW hR₀
    rw [← hS] at hSm
    rw [pow_succ] at hf
    change binaryValueLE (binaryGCDColumns w f r s).1=_
    rw [ih r s (by simp [r]) (by simp [s]) (by omega),hStep,hS,← gcd_mod_right]

theorem binaryGCDColumns_cost {w f : ℕ} (xs ys : List Bool) (hx : xs.length≤w) (hy : ys.length≤w) :
    (binaryGCDColumns w f xs ys).2≤(f+1)*(2*(1+w*(16*w+8))+8*w+16) := by
  let B := 1+w*(16*w+8)
  let C := 2*B+8*w+16
  have hD (x y : List Bool) (hX : x.length≤w) (hY : y.length≤w) : (binaryDivideColumns y x).cost≤B := by
    refine (binaryDivideColumns_cost x y).2.2.trans ?_
    dsimp only [B]
    rw [show 16*w=8*(2*w) by omega]
    gcongr
    omega
  have hw : w+w+1≤C := by dsimp only [C]; omega
  change _≤(f+1)*C
  induction f generalizing xs ys with
  | zero => simp only [binaryGCDColumns,zero_add,one_mul]; omega
  | succ f ih =>
    rw [binaryGCDColumns]
    split
    · rw [show (f+1+1)*C=(f+1)*C+C by ring]
      omega
    · let d := binaryDivideColumns ys xs
      let r := d.remainder.take w
      let e := binaryDivideColumns r ys
      let s := e.remainder.take w
      have hr : r.length≤w := by simp [r]
      have hs : s.length≤w := by simp [s]
      have hD₁ := hD xs ys hx hy
      have hD₂ := hD ys r hy hr
      change d.cost≤B at hD₁
      change e.cost≤B at hD₂
      have hI := ih r s hr hs
      rw [show (f+1+1)*C=(f+1)*C+C by ring]
      change ((if binaryZero r then _ else _) : List Bool × ℕ).2≤_
      split
      · change d.cost+4*w+8≤_
        dsimp only [C]
        omega
      · change (binaryGCDColumns w f r s).2+d.cost+e.cost+8*w+16≤_
        calc
          _ ≤ (f+1)*C+B+B+8*w+16 := by gcongr
          _ = _ := by dsimp only [C]; ring

/-- Binary inputs of width at most `w` need at most `w` pairs of remainder steps. -/
theorem binaryGCDColumns_spec {w : ℕ} (xs ys : List Bool) (hx : xs.length≤w) (hy : ys.length≤w) :
    binaryValueLE (binaryGCDColumns w w xs ys).1=Nat.gcd (binaryValueLE xs) (binaryValueLE ys) ∧
    (binaryGCDColumns w w xs ys).2≤(w+1)*(2*(1+w*(16*w+8))+8*w+16) :=
  ⟨binaryGCDColumns_value xs ys hx hy
    ((binaryValueLE_lt_radix ys).trans_le (Nat.pow_le_pow_right (by decide) hy)),
   binaryGCDColumns_cost xs ys hx hy⟩

end QMA1D
