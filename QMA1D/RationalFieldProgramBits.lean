import QMA1D.RationalFieldKernelWidths
import QMA1D.ReferenceFieldAssemblyBits
import QMA1D.RationalFieldProgram

/-! Bounds on every rational family assembled by the Part II field program. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def ReferenceRationalProgram.fitsBits {m : ℕ} (Q : ReferenceRationalProgram m) (w : ℕ) : Prop :=
  (∀ i a, RatFitsBits w (Q.drive i a)) ∧ (∀ i a, RatFitsBits w (Q.controls i a)) ∧ RatFitsBits w Q.shift

private theorem rationalFinSum_bits {n : ℕ} (f : Fin n → ℚ) (w : ℕ) (h : ∀ i, RatFitsBits w (f i)) :
    RatFitsBits (1+n*(w+1)) (∑ i, f i) := by
  simpa only [Finset.card_univ,Fintype.card_fin] using ratFitsBits_finset_sum Finset.univ f w (fun i _ => h i)

def referenceFieldProgramBitBound (c d a b e f g h s j m p w : ℕ) : ℕ :=
  let W := responseCoreBasisBitBound c p
  let r := d+9*(max (p+3) 20+2)
  let gW := responseSparseGramBitBound responseInverseScale e f p
  let k := 1+6*(1+6*(6*(g+9*(max (p+3) 20+2))+4*gW+4)+1)
  let u := 2*rationalDeterminantBits 3 (max (a+8*w) (referenceFieldMatrixBitBound b W))
  let v := 2*rationalDeterminantBits 3 (max (h+32*k) (referenceFieldMatrixBitBound s W))
  let t := max u v
  let Ft := 1+3*(t+(1+2*(referenceControlCompressionBitBound j W+1))+3)
  let S := Ft+(91+(1+2*(w+1))+2)+1
  let E := Ft+Ft+1+(h+32*k)+1
  let R := 1+3*(t+1)
  max (1+m*(2+6*(2*r+3)))
    (max (3+(m+1)*(R+1)+m*(2*R+2)) (3+(m+1)*(S+1)+m*(E+1)))

theorem referenceRationalProgram_bits : ∃ c d a b e f g h s j : ℕ,
    ∀ {m : ℕ} (p w : ℕ) (J : Fin m → Fin 9 → ℚ) (K : Fin (m+1) → Matrix (Fin 2) (Fin 2) GaussianRat)
      (hK : ∀ i a b, GaussianRatFitsBits w (K i a b)),
        (referenceRationalProgram p J K).fitsBits (referenceFieldProgramBitBound c d a b e f g h s j m p w) := by
  obtain ⟨c,hC⟩ := responseRationalCoreBasis_bits
  obtain ⟨d,hD⟩ := responseRationalCalibration_bits
  obtain ⟨a,b,hSite⟩ := referenceRationalSiteFields_bits
  obtain ⟨g,e,f,hResp⟩ := responseComputedSecondOrder_bits
  obtain ⟨h,hPauli⟩ := responseRationalPauliCoordinate_bits
  obtain ⟨h',s,hByprod⟩ := referenceRationalByproductFields_bits
  obtain ⟨j,hTrace⟩ := referenceRationalFieldTrace_bits
  let C := max h h'
  refine ⟨c,d,a,b,e,f,g,C,s,j,?_⟩
  intro m p w J K hK
  let W := eagerFiniteMatrix (responseRationalCoreBasis p)
  let T (i : Fin m) := referenceRationalChartTarget (J i)
  let x (i : Fin m) := responseRationalComplexCoordinates (responseRationalCalibration p (T i))
  let site (i : Fin (m+1)) := referenceRationalSiteFields p (K i)
  let L (i : Fin m) := referenceRationalByproductFields p (T i) false
  let R (i : Fin m) := referenceRationalByproductFields p (T i) true
  let wW := responseCoreBasisBitBound c p
  let wx := d+9*(max (p+3) 20+2)
  let r := 1+6*(1+6*(6*(g+9*(max (p+3) 20+2))+4*responseSparseGramBitBound responseInverseScale e f p+4)+1)
  let u := 2*rationalDeterminantBits 3 (max (a+8*w) (referenceFieldMatrixBitBound b wW))
  let v := 2*rationalDeterminantBits 3 (max (C+32*r) (referenceFieldMatrixBitBound s wW))
  let wF := max u v
  let wTrace := 1+3*(wF+(1+2*(referenceControlCompressionBitBound j wW+1))+3)
  have hW (i j) : GaussianRatFitsBits wW (W i j) := by simpa only [W,eagerFiniteMatrix_apply] using hC p i j
  have hX (i j) : GaussianRatFitsBits wx (x i j) := ⟨hD p (T i) _,hD p (T i) _⟩
  have hF (i a) : RatFitsBits wF (site i a) := ratFitsBits_mono (le_max_left _ _) (hSite p w wW (K i) (hK i) (hC p) a)
  have hv : 2*rationalDeterminantBits 3 (max (h'+32*r) (referenceFieldMatrixBitBound s wW))≤v := by
    unfold v rationalDeterminantBits
    gcongr
    exact le_max_right h h'
  have hL (i a) : RatFitsBits wF (L i a) := ratFitsBits_mono (hv.trans (le_max_right _ _))
    (hByprod p (T i) r wW (hResp p (T i)) (hC p) false a)
  have hR (i a) : RatFitsBits wF (R i a) := ratFitsBits_mono (hv.trans (le_max_right _ _))
    (hByprod p (T i) r wW (hResp p (T i)) (hC p) true a)
  have hT (f : PauliAxis → ℚ) (hf : ∀ a, RatFitsBits wF (f a)) :
      RatFitsBits wTrace (referenceRationalFieldTrace W f) := hTrace W f wW wF hW hf
  have h₂ : RatFitsBits 2 (2:ℚ) := by unfold RatFitsBits; decide
  have hTarget : RatFitsBits 91 responseTargetRat := by
    unfold responseTargetRat
    rw [one_div]
    exact ratFitsBits_inv (ratFitsBits_two_pow 90) (by positivity)
  let S := wTrace+(91+(1+2*(w+1))+2)+1
  let E := wTrace+wTrace+1+(C+32*r)+1
  have hs (i : Fin (m+1)) : RatFitsBits S (referenceRationalFieldTrace W (site i)-responseTargetRat*(K i).trace.re/2) := by
    have h := GaussianRatFitsBits.trace (fun j => hK i j j)
    have he := ratFitsBits_div_total (ratFitsBits_mul hTarget h.1) h₂
    simpa only [Fintype.card_fin,S] using ratFitsBits_sub (hT _ (hF i)) he
  have he (i : Fin m) : RatFitsBits E (referenceRationalFieldTrace W (L i)+referenceRationalFieldTrace W (R i)+
      responseRationalPauliCoordinate (responseComputedSecondOrder p (T i)) (0,0)) := by
    have hP := hPauli _ r (hResp p (T i)) (0,0)
    have hP' := ratFitsBits_mono (Nat.add_le_add_right (le_max_left h h') _) hP
    exact ratFitsBits_add (ratFitsBits_add (hT _ (hL i)) (hT _ (hR i))) hP'
  simp only [ReferenceRationalProgram.fitsBits,referenceRationalProgram]
  refine ⟨fun i a => ?_,fun i a => ?_,?_⟩
  · exact ratFitsBits_mono (le_max_left _ _) (referenceMediatorDriveRat_bits x hX i a)
  · exact ratFitsBits_mono ((le_max_left _ _).trans (le_max_right _ _)) (referenceCoreControlsRat_bits site L R hF hL hR i a)
  · have h := ratFitsBits_add (rationalFinSum_bits _ S hs) (rationalFinSum_bits _ E he)
    have hBudget : (1+(m+1)*(S+1))+(1+m*(E+1))+1≤3+(m+1)*(S+1)+m*(E+1) := by omega
    exact ratFitsBits_mono (hBudget.trans ((le_max_right _ _).trans (le_max_right _ _))) h

end QMA1D
