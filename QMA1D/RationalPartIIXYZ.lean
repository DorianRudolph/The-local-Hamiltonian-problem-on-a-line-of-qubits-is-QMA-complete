import QMA1D.RationalPartIICompiler
import QMA1D.RationalDecisionThresholds
import QMA1D.RationalXYZ

/-! Read a rational XYZ input, compile the fixed exchanges and fields, and set decision thresholds. -/

namespace QMA1D

open Matrix
open scoped Matrix.Norms.L2Operator

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def referenceXYZInteractionsRat {m : ℕ} (H : RationalXYZChain (m+1)) (e : Fin m) (r : Fin 9) : ℚ :=
  let (a,b) := responseAxisPairEquiv.symm r
  if a=b then H.exchange e a else 0

def referenceXYZLocalTermsRat {m : ℕ} (H : RationalXYZChain (m+1)) (i : Fin (m+1)) :
    Matrix (Fin 2) (Fin 2) GaussianRat :=
  ∑ a : PauliAxis, gaussianRatScale (H.field i a) 1 • gaussianRatPauli a

def fixedPhysicalExchangeRat (e : ℕ) (a : PauliAxis) : ℚ :=
  if a∈fixedAxes ⟨e%13,Nat.mod_lt _ (by decide)⟩ then -1 else 0

def partIICompileXYZ {m : ℕ} (c₀ δ : ℚ) (C p₀ : ℕ) (H : RationalXYZChain (m+1)) :
    RationalXYZChain (referenceChainLength m) × ℚ :=
  let bits := partIIOutputGrid c₀ δ m
  let Q := partIIComputedCoefficients c₀ δ C p₀ (referenceXYZInteractionsRat H) (referenceXYZLocalTermsRat H)
  (⟨0,fun e => fixedPhysicalExchangeRat e.val,fun q a => roundNearestDyadicRat bits (Q.1 q a)⟩,
    roundNearestDyadicRat bits Q.2)

def partIICompileThresholds (m : ℕ) (c₀ ω a b : ℚ) : ℚ × ℚ :=
  let α := partIIEnergyScale c₀*(b-a)^2/(m+1 : ℚ)^6
  partIIDecisionThresholdsRat (partIIDecisionBits α a b) ω α a b

noncomputable section

theorem referenceXYZInteractionsRat_exact {m : ℕ} (H : RationalXYZChain (m+1)) (e : Fin m) (r : Fin 9) :
    (referenceXYZInteractionsRat H e r : ℝ)=referenceXYZInteractions H.interpret e r := by
  simp only [referenceXYZInteractionsRat,referenceXYZInteractions,RationalXYZChain.interpret]
  split <;> simp

theorem referenceXYZLocalTermsRat_exact {m : ℕ} (H : RationalXYZChain (m+1)) (i : Fin (m+1)) :
    (referenceXYZLocalTermsRat H i).map gaussianRatComplex=referenceXYZLocalTerms H.interpret i := by
  ext a b : 1
  simp only [referenceXYZLocalTermsRat,referenceXYZLocalTerms,Matrix.map_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,
    map_sum,map_mul,gaussianRatComplex_scale,map_one,mul_one,RationalXYZChain.interpret]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Complex.ofReal_ratCast,← gaussianRatPauli_exact x]
  rfl

theorem fixedPhysicalExchangeRat_exact (e : ℕ) (a : PauliAxis) :
    (fixedPhysicalExchangeRat e a : ℝ)=fixedPhysicalExchange e a := by
  unfold fixedPhysicalExchangeRat fixedPhysicalExchange
  split <;> norm_num

attribute [local irreducible] partIIComputedCoefficients referenceXYZInteractionsRat referenceXYZLocalTermsRat

theorem partIICompileXYZ_output :
    ∃ (c₀ : ℚ) (C p₀ : ℕ), 0<c₀ ∧ ∀ {m : ℕ} {δ : ℚ}, 0<δ → δ≤1 →
      ∀ H : RationalXYZChain (m+1), H.scalar=0 → (∀ e a, |H.exchange e a|≤1) → (∀ i a, |H.field i a|≤1) →
        let O := partIICompileXYZ c₀ δ C p₀ H
        PartIIOutputSpec (Emin H.interpret.toMatrix) ((partIIEnergyScale c₀ : ℝ)*(δ : ℝ)^2/(m+1 : ℝ)^6)
          (δ : ℝ) O.1.interpret O.2 := by
  obtain ⟨c₀,C,p₀,hc₀,hO⟩ := partIIComputedCoefficients_output
  refine ⟨c₀,C,p₀,hc₀,?_⟩
  intro m δ hd hd₁ H hS hEx hF O
  let X := H.interpret
  let J := referenceXYZInteractionsRat H
  let K := referenceXYZLocalTermsRat H
  have hExR (e : Fin m) (a : PauliAxis) : |X.exchange e a|≤1 := by
    change |(H.exchange e a : ℝ)|≤1
    exact_mod_cast hEx e a
  have hFR (i : Fin (m+1)) (a : PauliAxis) : |X.field i a|≤1 := by
    change |(H.field i a : ℝ)|≤1
    exact_mod_cast hF i a
  have hJ (e : Fin m) : ‖fun a => (J e a : ℝ)‖≤1 := by
    change ‖fun a => (referenceXYZInteractionsRat H e a : ℝ)‖≤1
    simp only [referenceXYZInteractionsRat_exact]
    exact referenceXYZInteractions_norm_le X hExR e
  have hK (i : Fin (m+1)) : ((K i).map gaussianRatComplex).IsHermitian ∧ ‖(K i).map gaussianRatComplex‖≤3 := by
    change ((referenceXYZLocalTermsRat H i).map gaussianRatComplex).IsHermitian ∧
      ‖(referenceXYZLocalTermsRat H i).map gaussianRatComplex‖≤3
    rw [referenceXYZLocalTermsRat_exact]
    exact ⟨referenceXYZLocalTerms_isHermitian X i,referenceXYZLocalTerms_norm_le X hFR i⟩
  have hT : Emin (referenceLogicalHamiltonian (fun e a => (J e a : ℝ)) (fun i => (K i).map gaussianRatComplex))=
      Emin X.toMatrix := by
    dsimp only [J,K]
    simp only [referenceXYZInteractionsRat_exact,referenceXYZLocalTermsRat_exact]
    exact referenceLogicalHamiltonian_xyz_energy X (by change (H.scalar : ℝ)=0; rw [hS,Rat.cast_zero])
  have h := hO hd hd₁ J K hJ hK
  dsimp only at h
  rw [hT] at h
  have hEQ : O.1.interpret = partIIRationalRoundedXYZ m (partIIOutputGrid c₀ δ m)
      (partIIComputedCoefficients c₀ δ C p₀ J K).1 := by
    simp only [O,partIICompileXYZ,RationalXYZChain.interpret,partIIRationalRoundedXYZ,fixedPhysicalExchangeRat_exact,Rat.cast_zero,J,K]
  rw [hEQ]
  exact h

theorem partIICompileThresholds_of_spec {m : ℕ} {a b c₀ : ℚ} (hc₀ : 0<c₀) (hab : a<b)
    (Ein : ℝ) (X : XYZChain (referenceChainLength m)) (ω : ℚ)
    (hSpec : PartIIOutputSpec Ein ((partIIEnergyScale c₀ : ℝ)*((b-a : ℚ) : ℝ)^2/(m+1 : ℝ)^6)
      ((b-a : ℚ) : ℝ) X ω) :
    let T := partIICompileThresholds m c₀ ω a b
    (Ein≤(a : ℝ) → Emin X.toMatrix≤(T.1 : ℝ)) ∧
    ((b : ℝ)≤Ein → (T.2 : ℝ)≤Emin X.toMatrix) ∧
    (partIIEnergyScale c₀ : ℝ)*((b : ℝ)-(a : ℝ))^3/(2*(m+1 : ℝ)^6)≤(T.2 : ℝ)-(T.1 : ℝ) := by
  intro T
  let α := partIIEnergyScale c₀*(b-a)^2/(m+1 : ℚ)^6
  have hα : 0<α := by unfold α partIIEnergyScale; positivity
  have hError := hSpec.energy_budget
  have hαR : (α : ℝ)=(partIIEnergyScale c₀ : ℝ)*((b : ℝ)-(a : ℝ))^2/(m+1 : ℝ)^6 := by
    simp only [α,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_sub,Rat.cast_add,Rat.cast_natCast,Rat.cast_one]
  simp only [Rat.cast_sub,← hαR] at hError
  have hh := partIIDecisionThresholdsRat_spec hα hab hError
  refine ⟨hh.1,hh.2.1,?_⟩
  refine le_trans ?_ hh.2.2
  rw [hαR]
  apply le_of_eq
  rw [mul_comm (2 : ℝ) ((m+1 : ℝ)^6),← div_div]
  ring

theorem partIICompileXYZ_decision_of_spec {m C p₀ : ℕ} {a b c₀ : ℚ} (hc₀ : 0<c₀) (hab : a<b)
    (H : RationalXYZChain (m+1))
    (hSpec : let O := partIICompileXYZ c₀ (b-a) C p₀ H
      PartIIOutputSpec (Emin H.interpret.toMatrix) ((partIIEnergyScale c₀ : ℝ)*((b-a : ℚ) : ℝ)^2/(m+1 : ℝ)^6)
        ((b-a : ℚ) : ℝ) O.1.interpret O.2) :
    let O := partIICompileXYZ c₀ (b-a) C p₀ H
    let X := O.1.interpret
    let T := partIICompileThresholds m c₀ O.2 a b
    (Emin H.interpret.toMatrix≤(a : ℝ) → Emin X.toMatrix≤(T.1 : ℝ)) ∧
    ((b : ℝ)≤Emin H.interpret.toMatrix → (T.2 : ℝ)≤Emin X.toMatrix) ∧
    (partIIEnergyScale c₀ : ℝ)*((b : ℝ)-(a : ℝ))^3/(2*(m+1 : ℝ)^6)≤(T.2 : ℝ)-(T.1 : ℝ) :=
  partIICompileThresholds_of_spec hc₀ hab _ _ _ hSpec

/-- The rational source and output give a matching pair of decision problems. -/
theorem partIICompileXYZ_decision :
    ∃ (c₀ : ℚ) (C p₀ : ℕ), 0<c₀ ∧ ∀ {m : ℕ} {a b : ℚ}, a<b → b-a≤1 →
      ∀ H : RationalXYZChain (m+1), H.scalar=0 → (∀ e a, |H.exchange e a|≤1) → (∀ i a, |H.field i a|≤1) →
        let O := partIICompileXYZ c₀ (b-a) C p₀ H
        let X := O.1.interpret
        let T := partIICompileThresholds m c₀ O.2 a b
        (Emin H.interpret.toMatrix≤(a : ℝ) → Emin X.toMatrix≤(T.1 : ℝ)) ∧
        ((b : ℝ)≤Emin H.interpret.toMatrix → (T.2 : ℝ)≤Emin X.toMatrix) ∧
        (partIIEnergyScale c₀ : ℝ)*((b : ℝ)-(a : ℝ))^3/(2*(m+1 : ℝ)^6)≤(T.2 : ℝ)-(T.1 : ℝ) := by
  obtain ⟨c₀,C,p₀,hc₀,h⟩ := partIICompileXYZ_output
  refine ⟨c₀,C,p₀,hc₀,?_⟩
  intro m a b hab hgap H hS hEx hF O X T
  have hSpec := h (sub_pos.mpr hab) hgap H hS hEx hF
  exact partIICompileXYZ_decision_of_spec hc₀ hab H hSpec

end
end QMA1D
