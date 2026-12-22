import QMA1D.HNNGateApproximation
import QMA1D.HNNDyadicSchedule
import QMA1D.AdjacentVerifierReduction
import QMA1D.DyadicBitBounds

/-! Executable rational eight-state instances for the finite adjacent circuit alphabet. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def hnnCompileGateTolerance (length duration : ℕ) : ℚ :=
  1/(48*(duration : ℚ)*114688*(hnnCompilePropagationWeight length : ℚ)*(length : ℚ)*2)

def hnnCompileGatePrecision (length duration : ℕ) : ℕ := sufficientDyadicBits 0 (hnnCompileGateTolerance length duration)

def hnnCompileRationalThresholds (length duration : ℕ) : ℚ × ℚ :=
  let B := 2*hnnCompileNormalizer length duration
  let η := 1/(48*(duration : ℚ))
  let p := hnnCompileRawThresholds duration
  ((p.1+η)/B,(p.2-η)/B)

def hnnCompileDyadicBond {width : ℕ} (hw : 2≤width) (ancillas : ℕ) (g : FiniteAdjacentCircuit width)
    (i : Fin ((2*width*(g.length+1)-2)+1)) : Matrix (Fin 64) (Fin 64) GaussianRat :=
  let rounds := g.length+1
  let L := 2*width*rounds
  let N := (hnnCompiledClockTrace width rounds).length+1
  let B := 2*hnnCompileNormalizer L N
  let p := hnnCompileGatePrecision L N
  have hL : 2≤L := (by omega : 2≤2*width).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos g.length))
  let gates (e : Fin ((L-2)+1)) := hnnDyadicGateSchedule g p (Fin.cast (by change (L-2)+1=L-1; omega) e)
  gaussianRatScale B⁻¹ 1 • hnnRationalGroupedBond width ancillas (L-2)
    (hnnCompileParentWeight L N) (hnnCompilePropagationWeight L) gates i

noncomputable section

private theorem hnnGateTolerance_effect {L N : ℕ} (hL : 0<L) (hN : 0<N) :
    let J := hnnCompilePropagationWeight L
    let p := hnnCompileGatePrecision L N
    (L : ℝ)*(114688*(J : ℝ)*(2/(2 : ℝ)^p))≤1/(48*(N : ℝ)) := by
  intro J p
  have hJ : 0<J := by dsimp only [J,hnnCompilePropagationWeight]; positivity
  have hLQ : 0<(L : ℚ) := Nat.cast_pos.mpr hL
  have hNQ : 0<(N : ℚ) := Nat.cast_pos.mpr hN
  have hJQ : 0<(J : ℚ) := Nat.cast_pos.mpr hJ
  have hMeshQ : 1/(2 : ℚ)^p≤hnnCompileGateTolerance L N :=
    sufficientDyadicBits_mesh 0 (by unfold hnnCompileGateTolerance; positivity)
  have hMesh := (Rat.cast_le (K := ℝ)).mpr hMeshQ
  have hK : 0≤(L : ℝ)*(114688*(J : ℝ)*2) := by positivity
  simp only [Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat,hnnCompileGateTolerance,
    Rat.cast_mul,Rat.cast_natCast] at hMesh
  have hNR : (N : ℝ)≠0 := (Nat.cast_pos.mpr hN).ne'
  have hLR : (L : ℝ)≠0 := (Nat.cast_pos.mpr hL).ne'
  have hJR : (J : ℝ)≠0 := (Nat.cast_pos.mpr hJ).ne'
  change 1/(2 : ℝ)^p≤1/(48*(N : ℝ)*114688*(J : ℝ)*(L : ℝ)*2) at hMesh
  calc
    _ = (L : ℝ)*(114688*(J : ℝ)*2)*(1/(2 : ℝ)^p) := by ring
    _ ≤ (L : ℝ)*(114688*(J : ℝ)*2)*(1/(48*(N : ℝ)*114688*(J : ℝ)*(L : ℝ)*2)) :=
      mul_le_mul_of_nonneg_left hMesh hK
    _ = _ := by field_simp [hNR,hLR,hJR]

private theorem hnnAlgebraicGateSchedule_run {width : ℕ} (hw : 2≤width) (g : FiniteAdjacentCircuit width)
    (w : EuclideanSpace ℂ (Fin width → Bool)) :
    hnnRunVerifierWires hw (show 0<g.length+1 by omega) (hnnAlgebraicGateSchedule g) w=
      hnnEvaluateAdjacentCircuit (hnnExactAdjacentCircuit g) w := by
  have h:=hnnRunVerifierWires_schedule_exact hw (hnnExactAdjacentCircuit g) w
  generalize he : hnnExactAdjacentCircuit g = G at h ⊢
  have hL : G.length=g.length := he ▸ hnnExactAdjacentCircuit_length g
  let r := G.length+1
  have hEq : r=g.length+1 := congrArg (·+1) hL
  let F : Fin (2*width*r-1) → Matrix (Fin 4) (Fin 4) ℂ := hnnScheduledGateMatrix G
  have hF (i : Fin (2*width*(g.length+1)-1)) : hnnAlgebraicGateSchedule g i=
      F (Fin.cast (congrArg (fun r : ℕ => 2*width*r-1) hEq.symm) i) := by
    subst G
    exact hnnAlgebraicGateSchedule_exact g i
  have hRun {r₁ r₂ : ℕ} (h : r₁=r₂) (hr₁ : 0<r₁) (hr₂ : 0<r₂)
      (V₁ : Fin (2*width*r₁-1) → Matrix (Fin 4) (Fin 4) ℂ)
      (V₂ : Fin (2*width*r₂-1) → Matrix (Fin 4) (Fin 4) ℂ)
      (hV : ∀ i, V₁ i=V₂ (Fin.cast (congrArg (fun r : ℕ => 2*width*r-1) h) i)) :
      hnnRunVerifierWires hw hr₁ V₁ w=hnnRunVerifierWires hw hr₂ V₂ w := by
    subst r₂
    have hV' : V₁=V₂ := funext hV
    rw [hV']
  exact (hRun hEq.symm _ _ _ F hF).trans h

/-- The compiler writes explicit rational thresholds and bond entries and preserves the
circuit promises with a quantified normalized gap. -/
theorem hnnCompileDyadicBond_promises {width : ℕ} (hw : 2≤width) (ancillas : ℕ) (ha : ancillas≤width)
    (g : FiniteAdjacentCircuit width) :
    let rounds := g.length+1
    let L := 2*width*rounds
    let N := (hnnCompiledClockTrace width rounds).length+1
    let Q := hnnCompileRationalThresholds L N
    let hL : 2≤L := (by omega : 2≤2*width).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos g.length))
    ∃ (K : HNNInput) (hLen : K.n=L), K.a=(Q.1 : ℝ) ∧ K.b=(Q.2 : ℝ) ∧
      (∀ i : Fin ((L-2)+1), K.bond (Fin.cast (by omega) i)=(hnnCompileDyadicBond hw ancillas g i).map gaussianRatComplex) ∧
      (adjacentVerifierAccepts ancillas (hnnExactAdjacentCircuit g) → Emin K.totalHamiltonian≤K.a) ∧
      (adjacentVerifierRejects ancillas (hnnExactAdjacentCircuit g) → K.b≤Emin K.totalHamiltonian) ∧
      K.δ=1/(48*(N : ℝ)*(hnnCompileNormalizer L N : ℝ)) := by
  intro rounds L N Q hL
  have hr : 0<rounds := Nat.succ_pos _
  have hL' : 0<L := (by decide : 0<2).trans_le hL
  have hN : 0<N := Nat.succ_pos _
  let D := hnnCompileParentWeight L N
  let J := hnnCompilePropagationWeight L
  let a := (hnnCompileRawThresholds N).1
  let b := (hnnCompileRawThresholds N).2
  let η : ℚ := 1/(48*(N : ℚ))
  let B : ℚ := 2*hnnCompileNormalizer L N
  let p := hnnCompileGatePrecision L N
  let G := hnnAlgebraicGateSchedule g
  let H := hnnCompiledVerifier hw hr ancillas G
  let U (i : Fin (L-1)) := (hnnDyadicGateSchedule g p i).map gaussianRatComplex
  have hG (i : Fin (L-1)) : (G i)ᴴ*G i=1 := hnnAlgebraicGateSchedule_isometry g i
  have hFirst (i : Fin (L-1)) (h : i.val<2*width) : G i=1 := hnnAlgebraicGateSchedule_first g i h
  have hNQ : 0<(N : ℚ) := Nat.cast_pos.mpr hN
  have hNR : 1≤(N : ℝ) := by exact_mod_cast hN
  have hη : 0<η := by dsimp only [η]; positivity
  have hηR : 0<(η : ℝ) := Rat.cast_pos.mpr hη
  have hGap : (b-η)-(a+η)=1/(24*(N : ℚ)) := by
    dsimp only [a,b,η,hnnCompileRawThresholds]
    field_simp [hNQ.ne']; ring
  have hAB : ((a+η : ℚ) : ℝ)<((b-η : ℚ) : ℝ) := Rat.cast_lt.mpr
    (sub_pos.mp (hGap.symm ▸ (by positivity : 0<(1 : ℚ)/(24*(N : ℚ)))))
  let R := hnnRawHamiltonianAt width ancillas L hL D J (a+η : ℚ) (b-η : ℚ) hAB U
  let n := L-2
  have hCast : n+1=L-1 := by dsimp only [n]; omega
  let G' (i : Fin (n+1)) := G (Fin.cast hCast i)
  let U' (i : Fin (n+1)) := U (Fin.cast hCast i)
  have hApprox (i : Fin (n+1)) (x y : Fin 4) : ‖U' i x y-G' i x y‖≤2/(2 : ℝ)^p :=
    hnnDyadicGateSchedule_error g p (Fin.cast hCast i) x y
  have hLoc := hnnGroupedHamiltonianBlock_gate_error width ancillas n D J (Nat.cast_nonneg J) U' G'
    (by positivity : 0≤2/(2 : ℝ)^p) hApprox
  have hR : R.n=n+2 := rfl
  have hRaw := hnnCompiledVerifier_integer_parameters hw hr ancillas G
  have hHn : H.n=L := (hnnCompiledVerifier_raw_gap hw hr ancillas G).1
  have hE : |Emin R.toMatrix-Emin H.toMatrix|≤(η : ℝ) := by
    change |Emin R.toMatrix-Emin (hnnCompiledVerifier hw hr ancillas G).toMatrix|≤_
    rw [hRaw]
    let A₁ := hnnBondArrayMatrix (n := n+2) (hnnGroupedHamiltonianBlock width ancillas n D J J U')
    let A₂ := hnnBondArrayMatrix (n := n+2) (hnnGroupedHamiltonianBlock width ancillas n D J J G')
    change |Emin A₁-Emin A₂|≤_
    letI : NeZero (8^(n+2)) := ⟨by positivity⟩
    have hM : opNorm (A₁-A₂)≤(L : ℝ)*(114688*(J : ℝ)*(2/(2 : ℝ)^p)) := by
      refine (hnnBondArrayMatrix_error _ _ (by positivity) hLoc).trans_eq ?_
      have hn : n+2=L := by dsimp only [n]; omega
      rw [hn]
    have hηEq : (η : ℝ)=1/(48*(N : ℝ)) := by simp [η]
    rw [hηEq]
    exact (emin_sub_abs_le_opNorm A₁ A₂).trans (hM.trans (hnnGateTolerance_effect hL' hN))
  have hRawYes : adjacentVerifierAccepts ancillas (hnnExactAdjacentCircuit g) → Emin H.toMatrix≤H.a := by
    intro h
    obtain ⟨w,hn,hc,h⟩ := h
    exact (hnnCompiledVerifier_wire_promises hw hr ancillas ha G hG hFirst).1
      ⟨w,hn,hc,by rwa [hnnAlgebraicGateSchedule_run hw g w]⟩
  have hRawNo : adjacentVerifierRejects ancillas (hnnExactAdjacentCircuit g) → H.b≤Emin H.toMatrix := by
    intro h
    apply (hnnCompiledVerifier_wire_promises hw hr ancillas ha G hG hFirst).2
    intro w hw'
    change (2/3 : ℝ)*‖w‖^2≤‖clockDataMask hnnWireReadoutRejects (hnnRunVerifierWires hw hr G w)‖^2
    rw [hnnAlgebraicGateSchedule_run hw g w]
    exact h w hw'
  have hHA : H.a=(a : ℝ) := congrArg RawHNNBondInput.a hRaw
  have hHB : H.b=(b : ℝ) := congrArg RawHNNBondInput.b hRaw
  have hBudget : (hnnCompileBondBudget L N : ℚ)≤hnnCompileNormalizer L N := by
    have hK : 1≤hnnCompileBondBudget L N := by
      have hh : 1≤5*D+114692*J+2 := (by decide : 1≤2).trans (Nat.le_add_left _ _)
      exact hh.trans (Nat.le_mul_of_pos_left _ (by decide))
    exact (ceilDyadicExponent_spec (by exact_mod_cast hK)).1
  have hNrm : (1 : ℝ)≤(hnnCompileNormalizer L N : ℝ) := by
    simp only [hnnCompileNormalizer,Rat.cast_pow,Rat.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  have hB : 1≤(B : ℝ) := by
    simp only [B,Rat.cast_mul,Rat.cast_ofNat]
    linarith only [hNrm]
  have hη₁ : (η : ℝ)≤1 := by
    simp only [η,Rat.cast_div,Rat.cast_mul,Rat.cast_natCast,Rat.cast_one,Rat.cast_ofNat]
    exact div_le_one_of_le₀ (by linarith) (by linarith)
  have hLocal (i : Fin (R.n-1)) : opNorm (R.bond i)≤(B : ℝ) := by
    let j := Fin.cast (show R.n-1=n+1 by rw [hR]; omega) i
    change opNorm (hnnGroupedHamiltonianBlock width ancillas n D J J U' j)≤_
    let M := hnnGroupedHamiltonianBlock width ancillas n D J J U' j
    let A := hnnGroupedHamiltonianBlock width ancillas n D J J G' j
    have hTri := operatorNorm_add_le (M-A) A
    rw [sub_add_cancel] at hTri
    have hA := hnnGroupedHamiltonianBlock_budget width ancillas n D J (Nat.cast_nonneg D) (Nat.cast_nonneg J)
      G' (fun i => hG _) j
    have hD : 114688*(J : ℝ)*(2/(2 : ℝ)^p)≤(η : ℝ) := by
      have hh := hnnGateTolerance_effect hL' hN
      dsimp only at hh
      refine le_trans (le_mul_of_one_le_left (by positivity) (show (1 : ℝ)≤L by exact_mod_cast hL')) ?_
      simpa only [J,p,η,Rat.cast_div,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat,Rat.cast_natCast] using hh
    have hBudgetR := (Rat.cast_le (K := ℝ)).mpr hBudget
    simp only [hnnCompileBondBudget,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Rat.cast_mul,Rat.cast_add,
      Rat.cast_ofNat,Rat.cast_natCast] at hBudgetR
    have hUpper : opNorm A≤(hnnCompileNormalizer L N : ℝ) := hA.trans (by simpa only [D,J] using hBudgetR)
    exact hTri.trans ((add_le_add ((hLoc j).trans hD) hUpper).trans (by
      simp only [B,Rat.cast_mul,Rat.cast_ofNat]
      linarith))
  have hGapR : R.b-R.a=1/(24*(N : ℝ)) := by
    change ((b-η : ℚ) : ℝ)-((a+η : ℚ) : ℝ)=_
    simpa only [Rat.cast_sub,Rat.cast_add,Rat.cast_div,Rat.cast_one,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast] using
      congrArg (fun x : ℚ => (x : ℝ)) hGap
  have hSmall : R.b-R.a≤(B : ℝ) := by rw [hGapR]; exact (div_le_one_of_le₀ (by linarith) (by linarith)).trans hB
  let K := normalizeRawHNN R B hB hLocal hSmall
  have hP := normalizeRawHNN_promises R B hB hLocal hSmall
  have hLen : K.n=L := by change n+2=L; dsimp only [n]; omega
  have hKA : K.a=(Q.1 : ℝ) := by simp only [K,normalizeRawHNN,R,hnnRawHamiltonianAt,hnnRawHamiltonian,
    Q,hnnCompileRationalThresholds,Rat.cast_div,B,η,a]
  have hKB : K.b=(Q.2 : ℝ) := by simp only [K,normalizeRawHNN,R,hnnRawHamiltonianAt,hnnRawHamiltonian,
    Q,hnnCompileRationalThresholds,Rat.cast_div,B,η,b]
  refine ⟨K,hLen,hKA,hKB,?_ ,fun h => hP.1.mpr ?_,fun h => hP.2.1.mpr ?_,?_⟩
  · intro i
    unfold hnnCompileDyadicBond
    rw [Matrix.map_smul' _ _ _ (map_mul _),gaussianRatComplex_scale,map_one,mul_one,
      hnnRationalGroupedBond_exact]
    change ((1/(B : ℝ) : ℝ) : ℂ) • hnnGroupedHamiltonianBlock width ancillas n D J J U' i = _
    simp only [B,Rat.cast_inv,Complex.ofReal_inv,Complex.ofReal_ratCast,Complex.ofReal_natCast,one_div]
    rfl
  · have hh := (abs_le.mp hE).2
    have h := hRawYes h
    rw [hHA] at h
    change Emin R.toMatrix≤((a+η : ℚ) : ℝ)
    rw [Rat.cast_add]
    linarith only [hh,h]
  · have hh := (abs_le.mp hE).1
    have h := hRawNo h
    rw [hHB] at h
    change ((b-η : ℚ) : ℝ)≤Emin R.toMatrix
    rw [Rat.cast_sub]
    linarith only [hh,h]
  · rw [hP.2.2,hGapR]
    simp only [B,Rat.cast_mul,Rat.cast_ofNat]
    have h (x y : ℝ) : (1/(24*x))/(2*y)=1/(48*x*y) := by rw [div_div]; ring
    exact h _ _

end
end QMA1D
