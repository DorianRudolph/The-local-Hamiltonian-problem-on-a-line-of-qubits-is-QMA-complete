import QMA1D.RationalFieldProgramBits
import QMA1D.RationalCompilerPrecisionBits

/-! Scalar arithmetic and pre-rounding coefficient widths in the Part II compiler. -/

namespace QMA1D

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem coreGroundDyadic_bits (p : ℕ) : RatFitsBits (2*p+4) (coreGroundDyadic p) := by
  unfold coreGroundDyadic
  have h := ratFitsBits_intCast _ (coreBisectionIndex_magnitude p) (by omega)
  exact ratFitsBits_mono (by omega) (ratFitsBits_div_total h (ratFitsBits_two_pow p))

theorem partIIProgramScale_bits (c₀ : ℚ) : ∃ C : ℕ, ∀ (m : ℕ) (δ : ℚ),
    RatFitsBits (C*(rationalInputBits m δ+1)) (partIIProgramScale c₀ δ m) := by
  let size (x : ℕ × ℚ) := rationalInputBits x.1 x.2
  let n (x : ℕ × ℚ) := (x.1+1 : ℚ)
  have hm : LinearRatBits size (fun x => (x.1 : ℚ)) := .of_fits fun x => rationalInputBits_nat le_rfl x.2
  have hn : LinearRatBits size n := hm.add (.constant 1)
  have hδ : LinearRatBits size Prod.snd := .of_fits fun x => rationalInputBits_gap _ _
  have h : LinearRatBits size (fun x => partIIProgramScale c₀ x.2 x.1) :=
    (((LinearRatBits.constant c₀).mul (.constant responseTargetRat)).mul hδ).div (hn.pow 3)
      (fun x => pow_ne_zero _ (by change (x.1 : ℚ)+1≠0; positivity))
  obtain ⟨C,h⟩ := h
  exact ⟨C,fun m δ => h (m,δ)⟩

theorem referenceUnitFieldRat_bits (m : ℕ) (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    RatFitsBits 1 (referenceUnitFieldRat m q a) := by
  unfold referenceUnitFieldRat
  dsimp only
  split_ifs <;> try (unfold RatFitsBits; decide)
  unfold referenceInteriorFieldRat
  split_ifs <;> norm_num [RatFitsBits]

private theorem referenceFixedSpinSignRat_bits (q : ℕ) (a : PauliAxis) : RatFitsBits 1 (referenceFixedSpinSignRat q a) := by
  unfold referenceFixedSpinSignRat
  split <;> unfold RatFitsBits <;> decide

theorem referenceOutputFieldsRat_bits {m w v : ℕ} (ε : ℚ) (D C : ReferenceRationalFields m)
    (hε : RatFitsBits v ε) (hD : ∀ q a, RatFitsBits w (D q a)) (hC : ∀ q a, RatFitsBits w (C q a))
    (q : Fin (referenceChainLength m)) (a : PauliAxis) :
    RatFitsBits (3*v+2*w+5) (referenceOutputFieldsRat m ε D C q a) := by
  have h := ratFitsBits_mul (referenceFixedSpinSignRat_bits q.val a)
    (ratFitsBits_add (ratFitsBits_add (referenceUnitFieldRat_bits m q a) (ratFitsBits_mul hε (hD q a)))
      (ratFitsBits_mul (ratFitsBits_pow hε 2) (hC q a)))
  exact ratFitsBits_mono (by omega) h

theorem referenceUnitShiftRat_bits (m p w : ℕ) (hm : RatFitsBits w (m : ℚ)) :
    RatFitsBits (2*w+2*p+11) (referenceUnitShiftRat m p) := by
  have h₁ : RatFitsBits 1 (1:ℚ) := by unfold RatFitsBits; decide
  have h₁₅ : RatFitsBits 4 (15:ℚ) := by unfold RatFitsBits; decide
  have h := ratFitsBits_sub (ratFitsBits_mul h₁₅ hm)
    (ratFitsBits_mul (ratFitsBits_add hm h₁) (coreGroundDyadic_bits p))
  exact ratFitsBits_mono (by omega) h

theorem partIIComputedCoefficients_bits (c₀ : ℚ) : ∃ A c d a b e f g h s j : ℕ, ∀ {m : ℕ} (δ : ℚ)
    (C p₀ w : ℕ) (J : Fin m → Fin 9 → ℚ) (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) GaussianRat)
    (hK : ∀ i a b, GaussianRatFitsBits w (K i a b)),
    let p := partIIComputationBits c₀ δ m C p₀
    let u := A*(rationalInputBits m δ+1)
    let v := referenceFieldProgramBitBound c d a b e f g h s j m p w
    let R := partIIComputedCoefficients c₀ δ C p₀ J K
    (∀ q a, RatFitsBits (3*u+2*v+5) (R.1 q a)) ∧
      RatFitsBits (2*u+v+2*(rationalInputBits m δ+1)+2*p+13) R.2 := by
  obtain ⟨A,hA⟩ := partIIProgramScale_bits c₀
  obtain ⟨c,d,a,b,e,f,g,h,s,j,hProg⟩ := referenceRationalProgram_bits
  refine ⟨A,c,d,a,b,e,f,g,h,s,j,?_⟩
  intro m δ C p₀ w J K hK p u v R
  let ε := partIIProgramScale c₀ δ m
  let P := referenceRationalProgram p J K
  have hε : RatFitsBits u ε := hA m δ
  obtain ⟨hD,hC,hS⟩ := hProg p w J K hK
  have hN := rationalInputBits_nat (n := m) (k := m) le_rfl δ
  have hUnit := referenceUnitShiftRat_bits m p _ hN
  refine ⟨fun q a => referenceOutputFieldsRat_bits ε P.drive P.controls hε hD hC q a,?_⟩
  have hs := ratFitsBits_sub (ratFitsBits_mul (ratFitsBits_pow hε 2) hS) hUnit
  exact ratFitsBits_mono (by omega) hs

end QMA1D
