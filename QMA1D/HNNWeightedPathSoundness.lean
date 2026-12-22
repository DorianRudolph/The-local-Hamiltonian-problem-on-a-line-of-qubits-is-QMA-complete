import QMA1D.HNNLegalPathSoundness

/-! Polynomial propagation and initialization penalties retain a constant fraction of the output gap. -/

namespace QMA1D

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

private theorem hnnClock_prefix_distance (f : ℕ → G) (n t : ℕ) (ht : t≤n) :
    ‖f t-f 0‖^2 ≤ (n : ℝ)*∑ j ∈ Finset.range n, ‖f (j+1)-f j‖^2 := by
  have hSum : (∑ j ∈ Finset.range t, (f (j+1)-f j)) = f t-f 0 := by
    induction t with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih (by omega)]; abel
  rw [← hSum]
  calc
    _ ≤ (∑ j ∈ Finset.range t, ‖f (j+1)-f j‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ (t : ℝ)*∑ j ∈ Finset.range t, ‖f (j+1)-f j‖^2 := by
      simpa only [Finset.card_range,Nat.cast_ofNat] using
        (sq_sum_le_card_mul_sum_sq (s := Finset.range t) (f := fun j => ‖f (j+1)-f j‖))
    _ ≤ _ := mul_le_mul (by exact_mod_cast ht)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono ht) (fun _ _ _ => sq_nonneg _))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem hnnLegalPath_weighted_soundness (P Q : G →L[ℂ] G)
    (hP : ∀ v, P (P v)=P v) (hQ : ‖Q‖≤1)
    (hReject : ∀ v, P v=v → (4/5 : ℝ)*‖v‖≤‖Q v‖)
    (f : ℕ → G) (n : ℕ) (hNorm : ∑ t ∈ Finset.range (n+1), ‖f t‖^2 = 1)
    {J : ℝ} (hJ : 10000*(n+1 : ℝ)≤J) :
    1/(2*(n+1 : ℝ)) ≤ J*(‖f 0-P (f 0)‖^2 +
      ∑ t ∈ Finset.range n, ‖f (t+1)-f t‖^2) + ‖Q (f n)‖^2 := by
  let N := (n+1 : ℝ)
  let s := (Real.sqrt N)⁻¹
  let S := ∑ t ∈ Finset.range n, ‖f (t+1)-f t‖^2
  let A := ‖f 0-P (f 0)‖^2
  have hN : 1≤N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hJ' : 0<J := by linarith
  have hS : 0≤S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hA : 0≤A := sq_nonneg _
  have hs : 0<s := inv_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have hs₂ : s^2=1/N := by
    dsimp only [s]
    rw [inv_pow,Real.sq_sqrt (by linarith),one_div]
  change 1/(2*N) ≤ J*(A+S)+‖Q (f n)‖^2
  by_contra! hSmall
  have hStep : S ≤ s^2/(10000*N) := by
    have hJ₀ : J*S ≤ J*(A+S) := by gcongr; linarith
    have hLower : (10000*N)*S ≤ J*S := mul_le_mul_of_nonneg_right hJ hS
    apply (le_div_iff₀ (by positivity : 0<10000*N)).mpr
    rw [mul_comm S,hs₂]
    have hOut : 0≤‖Q (f n)‖^2 := sq_nonneg _
    have hR : 1/(2*N)≤1/N := by gcongr; linarith
    linarith
  have hInit : ‖f 0-P (f 0)‖ ≤ s/100 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    have hJ₀ : 10000*A ≤ J*A := mul_le_mul_of_nonneg_right (by linarith) hA
    have hJ₁ : J*A ≤ J*(A+S) := by gcongr; linarith
    have hR : 1/(2*N)≤1/N := by gcongr; linarith
    have hOut : 0≤‖Q (f n)‖^2 := sq_nonneg _
    have hB : A≤s^2/10000 := by rw [hs₂]; linarith
    calc
      _ = A := rfl
      _ ≤ s^2/10000 := hB
      _ = _ := by ring
  have hClose (t : ℕ) (ht : t≤n) : ‖f t-f 0‖ ≤ s/100 := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    calc
      _ ≤ (n : ℝ)*S := hnnClock_prefix_distance f n t ht
      _ ≤ N*(s^2/(10000*N)) := mul_le_mul (by dsimp [N]; linarith) hStep hS (by linarith)
      _ = _ := by field_simp; norm_num
  obtain ⟨t,ht,htop⟩ := Finset.exists_max_image (Finset.range (n+1)) (fun k => ‖f k‖)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  have hMax : s ≤ ‖f t‖ := by
    refine (sq_le_sq₀ hs.le (norm_nonneg _)).mp ?_
    have hSum : 1 ≤ N*‖f t‖^2 := by
      rw [← hNorm]
      calc
        _ ≤ ∑ _ ∈ Finset.range (n+1), ‖f t‖^2 := Finset.sum_le_sum fun u hu =>
          pow_le_pow_left₀ (norm_nonneg _) (htop u hu) _
        _ = _ := by simp [N,nsmul_eq_mul,Nat.cast_add]
    rw [hs₂]
    exact (div_le_iff₀ (by linarith : 0<N)).mpr (by simpa only [mul_comm] using hSum)
  have hQBound (v : G) : ‖Q v‖≤‖v‖ :=
    (Q.le_opNorm v).trans (mul_le_of_le_one_left (norm_nonneg _) hQ)
  have hIni : s-s/100≤‖f 0‖ := by
    have h := norm_add_le (f t-f 0) (f 0)
    rw [sub_add_cancel] at h
    have hT := hClose t (by have := Finset.mem_range.mp ht; omega)
    linarith
  have hPnorm : (98/100 : ℝ)*s≤‖P (f 0)‖ := by
    have h := norm_add_le (f 0-P (f 0)) (P (f 0))
    rw [sub_add_cancel] at h
    linarith
  have hReject' := hReject (P (f 0)) (hP (f 0))
  have hDiff : ‖Q (P (f 0))-Q (f n)‖≤s/50 := by
    rw [← map_sub]
    refine (hQBound _).trans ?_
    rw [show P (f 0)-f n = -((f 0-P (f 0))+(f n-f 0)) by abel,norm_neg]
    exact (norm_add_le _ _).trans ((add_le_add hInit (hClose n le_rfl)).trans_eq (by ring))
  have hOut : (3/4 : ℝ)*s≤‖Q (f n)‖ := by
    have hTri := norm_add_le (Q (P (f 0))-Q (f n)) (Q (f n))
    rw [sub_add_cancel] at hTri
    linarith
  have hSqOut := (sq_le_sq₀ (by positivity : (0 : ℝ)≤(3/4)*s) (norm_nonneg _)).mpr hOut
  rw [mul_pow,hs₂] at hSqOut
  have hEnergy : 0≤J*(A+S) := by positivity
  have hGap : 1/(2*N)<(3/4 : ℝ)^2*(1/N) := by
    have hInv : 0 < (1 : ℝ)/N := by positivity
    rw [mul_comm 2 N,div_mul_eq_div_div]
    linarith
  linarith

end QMA1D
