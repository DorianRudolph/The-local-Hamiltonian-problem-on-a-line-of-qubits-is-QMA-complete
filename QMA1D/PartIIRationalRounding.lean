import QMA1D.PartIIOutput
import QMA1D.DyadicBitBounds

/-! Round rational approximations without assuming exact comparison to a mesh boundary. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def roundNearestDyadicRat (bits : ℕ) (q : ℚ) : ℚ :=
  roundDyadicRat bits (q+1/(2*(2 : ℚ)^bits))

theorem roundNearestDyadicRat_mesh (bits : ℕ) (q : ℚ) :
    ∃ z : ℤ, roundNearestDyadicRat bits q=(z : ℚ)/2^bits :=
  ⟨_,rfl⟩

noncomputable section

private theorem roundDyadic_lower (bits : ℕ) (x : ℝ) : (roundDyadic bits x : ℝ)≤x := by
  simp only [roundDyadic,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [← mul_comm x ((2 : ℝ)^bits)]
  exact Int.floor_le _

theorem roundNearestDyadicRat_error (bits : ℕ) (q : ℚ) :
    |(roundNearestDyadicRat bits q : ℝ)-(q : ℝ)|≤1/(2*(2 : ℝ)^bits) := by
  let η := 1/(2*(2 : ℝ)^bits)
  let x := (q : ℝ)+η
  have hCast : (roundNearestDyadicRat bits q : ℝ)=roundDyadic bits x := by
    rw [roundNearestDyadicRat,roundDyadicRat_eq]
    congr 1
    dsimp only [x,η]
    push_cast
    rfl
  have hPos : 0<(2 : ℝ)^bits := by positivity
  have hFactor : 1/(2 : ℝ)^bits=η+η := by dsimp only [η]; field_simp; ring
  have hLower := (abs_le.mp (roundDyadic_error bits x)).1
  have hUpper := roundDyadic_lower bits x
  rw [hCast,abs_le]
  rw [hFactor] at hLower
  dsimp only [x] at hLower hUpper
  exact ⟨by linarith only [hLower],by linarith only [hUpper]⟩

theorem roundNearestDyadicRat_close (bits : ℕ) (q : ℚ) (x : ℝ)
    (h : |(q : ℝ)-x|≤1/(2*(2 : ℝ)^bits)) :
    |(roundNearestDyadicRat bits q : ℝ)-x|≤1/(2 : ℝ)^bits := by
  refine (abs_sub_le _ (q : ℝ) _).trans ((add_le_add (roundNearestDyadicRat_error bits q) h).trans_eq ?_)
  field_simp
  ring

def partIIRationalRoundedXYZ (m bits : ℕ) (fields : Fin (referenceChainLength m) → PauliAxis → ℚ) :
    XYZChain (referenceChainLength m) where
  scalar := 0
  exchange e := fixedPhysicalExchange e.val
  field q a := roundNearestDyadicRat bits (fields q a)

/-- The executable rational rounding phase meets the spectral and field promises whenever
the incoming rational approximations have the specified componentwise precision. -/
theorem partII_roundRationalApproximations (M : ℝ) (hM : 0<M) :
    ∃ cstar : ℚ, 0<cstar ∧ ∀ {m : ℕ} {δ : ℝ}, 0<δ → δ≤1 →
      ∃ (ε : ℝ) (bits : ℕ), ∀ {K : Matrix (ReferenceLogicalState m) (ReferenceLogicalState m) ℂ}
        (P : PartIIFieldProgram M K) (fields : Fin (referenceChainLength m) → PauliAxis → ℚ) (shift : ℚ),
          let O := referenceOutputXYZ m (ε • P.drive+ε^2 • P.controls)
          (∀ q a, |(fields q a : ℝ)-O.field q a|≤1/(2*(2 : ℝ)^bits)) →
          |(shift : ℝ)-(ε^2*P.shift-referenceUnitShift m)|≤1/(2*(2 : ℝ)^bits) →
          PartIIOutputSpec (Emin K) ((cstar : ℝ)*δ^2/(m+1 : ℝ)^6) δ
            (partIIRationalRoundedXYZ m bits fields) (roundNearestDyadicRat bits shift) := by
  obtain ⟨cstar,hC,hUniform⟩ := partII_uniform_near_output_of_field_program M hM
  refine ⟨cstar,hC,fun {m δ} hδ hδ₁ => ?_⟩
  obtain ⟨ε,bits,hScalar,hOp,hField,hNear⟩ := hUniform (m := m) hδ hδ₁
  refine ⟨ε,bits,?_⟩
  intro K P fields shift O hFields hShift
  let R := partIIRationalRoundedXYZ m bits fields
  have hClose (q : Fin (referenceChainLength m)) (a : PauliAxis) :
      |R.field q a-O.field q a|≤1/(2 : ℝ)^bits :=
    roundNearestDyadicRat_close bits (fields q a) (O.field q a) (hFields q a)
  refine hNear P R (roundNearestDyadicRat bits shift) rfl (fun _ _ => rfl)
    (roundNearestDyadicRat_mesh bits shift) ?_ ?_ ?_ ?_
  · intro q a
    obtain ⟨z,hz⟩ := roundNearestDyadicRat_mesh bits (fields q a)
    refine ⟨z,?_⟩
    change (roundNearestDyadicRat bits (fields q a) : ℝ)=_
    simp only [hz,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat]
  · exact (xyzFields_opNorm_error O R rfl rfl hClose).trans
      ((le_of_eq (by ring)).trans hOp)
  · rw [abs_sub_comm]
    exact (roundNearestDyadicRat_close bits shift _ hShift).trans hScalar
  · intro q
    exact (xyzFieldLength_le_of_error O R q (hClose q)).trans
      (add_le_add (le_refl _) ((le_of_eq (by ring)).trans hField))

end
end QMA1D
