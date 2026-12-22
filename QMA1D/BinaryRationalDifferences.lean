import QMA1D.BinaryRationalFold

/-! Charged materialization of the differences defining each Lagrange denominator. -/

namespace QMA1D

def binaryRationalDifferences (a : BinaryRational) : List BinaryRational → List BinaryRational × ℕ
  | [] => ([],1)
  | b::bs =>
    let tail := binaryRationalDifferences a bs
    let d := a.add b.negate
    (d.1::tail.1,tail.2+d.2+3)

theorem binaryRationalDifferences_exact (a : BinaryRational) (bs : List BinaryRational) (ha : a.Canonical)
    (h : ∀ b∈bs, b.Canonical) :
    (∀ x∈(binaryRationalDifferences a bs).1, x.Canonical) ∧
      (binaryRationalDifferences a bs).1.map BinaryRational.value=bs.map (fun b => a.value-b.value) ∧
      (binaryRationalDifferences a bs).1.length=bs.length := by
  induction bs with
  | nil => simp [binaryRationalDifferences]
  | cons b bs ih =>
    obtain ⟨hc,he,hL⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hb := BinaryRational.negate_canonical (h b (List.mem_cons_self ..))
    have hd := a.add_exact _ ha.2.2.1 hb.2.2.1
    simp only [binaryRationalDifferences,List.mem_cons,List.map_cons,List.length_cons,hd,b.negate_exact,
      ← sub_eq_add_neg,he,hL,and_self,and_true]
    rintro x (rfl|hm)
    · exact BinaryRational.add_canonical ha hb
    · exact hc x hm

theorem binaryRationalDifferences_bits (a : BinaryRational) (bs : List BinaryRational) (w : ℕ)
    (ha : a.Canonical) (haw : RatFitsBits w a.value) (h : ∀ b∈bs, b.Canonical ∧ RatFitsBits w b.value) :
    ∀ x∈(binaryRationalDifferences a bs).1, x.Canonical ∧ RatFitsBits (2*w+1) x.value := by
  obtain ⟨hc,he,_⟩ := binaryRationalDifferences_exact a bs ha (fun _ hb => (h _ hb).1)
  intro x hx
  have hm := List.mem_map_of_mem (f := BinaryRational.value) hx
  rw [he] at hm
  obtain ⟨b,hb,hEq⟩ := List.mem_map.mp hm
  refine ⟨hc x hx,?_⟩
  rw [← hEq,two_mul]
  exact ratFitsBits_sub haw (h b hb).2

theorem binaryRationalDifferences_cost (a : BinaryRational) (bs : List BinaryRational) (w : ℕ)
    (ha : a.Canonical) (haw : RatFitsBits w a.value) (h : ∀ b∈bs, b.Canonical ∧ RatFitsBits w b.value) :
    (binaryRationalDifferences a bs).2≤1+bs.length*(rationalInstructionBudget 0 w+3) := by
  induction bs with
  | nil => simp [binaryRationalDifferences]
  | cons b bs ih =>
    obtain ⟨hb,hbw⟩ := h b (List.mem_cons_self ..)
    have hTail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hNeg : RatFitsBits w b.negate.value := by rw [b.negate_exact]; exact ratFitsBits_neg hbw
    have hAdd := BinaryRationalFoldOp.applyBinary_cost .sum w (BinaryRational.fits_of_canonical ha haw)
      (BinaryRational.fits_of_canonical (BinaryRational.negate_canonical hb) hNeg)
    change (a.add b.negate).2≤_ at hAdd
    change (binaryRationalDifferences a bs).2+(a.add b.negate).2+3≤1+(bs.length+1)*(rationalInstructionBudget 0 w+3)
    rw [Nat.add_mul,one_mul]
    omega

end QMA1D
