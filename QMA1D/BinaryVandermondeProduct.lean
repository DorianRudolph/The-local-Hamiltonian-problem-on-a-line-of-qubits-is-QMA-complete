import QMA1D.BinaryVandermondeMultiply

/-! Charged construction of the interpolation numerator polynomials. -/

namespace QMA1D

def binaryLinearProduct (a : BinaryRational) : List BinaryRational → List BinaryRational × ℕ
  | [] => ([a],1)
  | c::cs =>
    let tail := binaryLinearProduct a cs
    let next := binaryMultiplyLinear c tail.1
    (next.1,tail.2+next.2+2)

theorem binaryLinearProduct_exact (a : BinaryRational) (as : List BinaryRational) (ha : a.Canonical)
    (hf : ∀ c∈as, c.Canonical) :
    (∀ x∈(binaryLinearProduct a as).1, x.Canonical) ∧
      (binaryLinearProduct a as).1.map BinaryRational.value=rationalLinearProduct a.value (as.map BinaryRational.value) := by
  induction as with
  | nil => simp [binaryLinearProduct,rationalLinearProduct,ha]
  | cons c cs ih =>
    obtain ⟨hC,hE⟩ := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    obtain ⟨hN,hV⟩ := binaryMultiplyLinear_exact c (binaryLinearProduct a cs).1 (hf c (List.mem_cons_self ..)) hC
    exact ⟨hN,hV.trans (congrArg (rationalMultiplyLinear c.value) hE)⟩

theorem binaryLinearProduct_length (a : BinaryRational) (as : List BinaryRational) (ha : a.Canonical)
    (hf : ∀ c∈as, c.Canonical) : (binaryLinearProduct a as).1.length=as.length+1 := by
  have h := congrArg List.length (binaryLinearProduct_exact a as ha hf).2
  simpa only [List.length_map,rationalLinearProduct_length] using h

theorem binaryLinearProduct_bits (a : BinaryRational) (as : List BinaryRational) (p q : ℕ)
    (ha : a.Canonical) (haw : RatFitsBits q a.value) (hf : ∀ c∈as, c.Canonical ∧ RatFitsBits p c.value)
    (x : BinaryRational) (hx : x∈(binaryLinearProduct a as).1) :
    RatFitsBits ((p+q+1)*3^as.length) x.value := by
  have ht := rationalLinearProduct_bits p q haw (f := as.map BinaryRational.value)
    (fun z hz => by obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hz; exact (hf c hc).2)
  have hm := List.mem_map_of_mem (f := BinaryRational.value) hx
  rw [(binaryLinearProduct_exact a as ha (fun _ hc => (hf _ hc).1)).2] at hm
  simpa only [List.length_map] using ht x.value hm

theorem binaryLinearProduct_cost (a : BinaryRational) (as : List BinaryRational) (p q N : ℕ)
    (ha : a.Canonical) (haw : RatFitsBits q a.value) (hf : ∀ c∈as, c.Canonical ∧ RatFitsBits p c.value)
    (hN : as.length≤N) :
    let W := (p+q+1)*3^N
    (binaryLinearProduct a as).2≤1+as.length*(3+(N+1)*binaryLinearMultiplyStepBudget W) := by
  intro W
  induction as with
  | nil => simp [binaryLinearProduct]
  | cons c cs ih =>
    obtain ⟨hc,hcw⟩ := hf c (List.mem_cons_self ..)
    have ht (x : BinaryRational) (hx : x∈cs) := hf x (List.mem_cons_of_mem _ hx)
    have hLen : cs.length≤N := by simpa only [List.length_cons] using (Nat.le_succ cs.length).trans hN
    let tail := binaryLinearProduct a cs
    have hMark := binaryLinearProduct_exact a cs ha (fun _ hx => (ht _ hx).1)
    have hBound : (p+q+1)*3^cs.length≤W := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hLen)
    have hF (x : BinaryRational) (hx : x∈tail.1) : x.Canonical ∧ RatFitsBits W x.value :=
      ⟨hMark.1 x hx,ratFitsBits_mono hBound (binaryLinearProduct_bits a cs p q ha haw ht x hx)⟩
    have hP : p≤W := (by omega : p≤p+q+1).trans (Nat.le_mul_of_pos_right _ (by positivity))
    have hStep := binaryMultiplyLinear_cost c tail.1 W hc hF (ratFitsBits_mono hP hcw)
    have hTailLen : tail.1.length≤N+1 := (binaryLinearProduct_length a cs ha (fun _ hx => (ht _ hx).1)).trans_le
      (Nat.add_le_add_right hLen 1)
    have hNext := hStep.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hTailLen) 1)
    have hTail := ih ht hLen
    change tail.2≤_ at hTail
    change tail.2+(binaryMultiplyLinear c tail.1).2+2≤1+(cs.length+1)*(3+(N+1)*binaryLinearMultiplyStepBudget W)
    rw [Nat.add_mul,one_mul]
    omega

end QMA1D
