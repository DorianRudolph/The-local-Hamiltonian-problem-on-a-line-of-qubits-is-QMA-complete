import QMA1D.HNNDyadicCompiler

/-! The compiler's gate approximation needs only logarithmically many guard bits. -/

namespace QMA1D

theorem hnnCompileGatePrecision_bound {L N : ℕ} (hL : 0<L) (hN₀ : 0<N)
    (hN : N≤hnnClockScanLimit L+1) :
    hnnCompileGatePrecision L N≤(48*14*114688*1960000*2 : ℕ).log2+1+10*(L.log2+1) := by
  let D := 48*N*114688*hnnCompilePropagationWeight L*L*2
  let C := (48*14*114688*1960000*2 : ℕ)
  have hD₀ : 0<D := by
    have hJ : 0<hnnCompilePropagationWeight L := by unfold hnnCompilePropagationWeight; positivity
    dsimp only [D]
    positivity
  have he : hnnCompileGateTolerance L N=(1 : ℚ)/(D : ℚ) := by
    simp only [hnnCompileGateTolerance,D,Nat.cast_mul,Nat.cast_ofNat]
  have hDen : (hnnCompileGateTolerance L N).den=D := by
    rw [he]
    have h := Rat.den_div_eq_of_coprime (a := 1) (b := (D : ℤ)) (Int.natCast_pos.mpr hD₀)
      (by simp : Nat.Coprime (1 : ℤ).natAbs (D : ℤ).natAbs)
    simp only [Int.cast_one,Int.cast_natCast] at h
    exact Int.ofNat_inj.mp h
  have hL₁ : 1≤L := hL
  have hR : hnnClockScanLimit L+1≤14*L^3 := by
    have h₀ := Nat.pow_le_pow_right hL₁ (by decide : 0≤3)
    have h₁ := Nat.pow_le_pow_right hL₁ (by decide : 1≤3)
    have h₂ := Nat.pow_le_pow_right hL₁ (by decide : 2≤3)
    simp only [pow_zero,pow_one] at h₀ h₁
    unfold hnnClockScanLimit
    calc
      _ = 4*L^3+3*L^2+4*L+3 := by ring
      _ ≤ 4*L^3+3*L^3+4*L^3+3*L^3 := by gcongr; omega
      _ = _ := by ring
  have hJ := (hnnCompileWeights_poly L N hL₁ hN).1
  have hD : D≤C*L^10 := by
    calc
      _ ≤ 48*(14*L^3)*114688*(1960000*L^6)*L*2 := by dsimp only [D]; gcongr; exact hN.trans hR
      _ = _ := by dsimp only [C]; ring
  have hP (x : ℕ) : x<2^(x.log2+1) := Nat.lt_log2_self
  let p := C.log2+1+10*(L.log2+1)
  have hp : D<2^p := by
    refine hD.trans_lt ?_
    have hLC : L^10≤(2^(L.log2+1))^10 := Nat.pow_le_pow_left (hP L).le _
    calc
      C*L^10 ≤ C*(2^(L.log2+1))^10 := Nat.mul_le_mul_left _ hLC
      _ < 2^(C.log2+1)*(2^(L.log2+1))^10 :=
        Nat.mul_lt_mul_of_pos_right (hP C) (Nat.pow_pos (Nat.pow_pos (by decide)))
      _ = 2^p := by
        dsimp only [p]
        conv_rhs => rw [pow_add]
        rw [← pow_mul,Nat.mul_comm 10]
  have hLog := (Nat.log2_lt hD₀.ne').mpr hp
  unfold hnnCompileGatePrecision sufficientDyadicBits
  rw [hDen]
  change 0+D.log2+1≤p
  omega

end QMA1D
