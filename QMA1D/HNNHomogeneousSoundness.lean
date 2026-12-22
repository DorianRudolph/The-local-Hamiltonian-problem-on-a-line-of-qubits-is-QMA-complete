import QMA1D.HNNWeightedPathSoundness
import QMA1D.ClockPathUnitaryCoordinates

/-! Legal paths satisfy a homogeneous energy bound in cumulative clock coordinates. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]

theorem hnnLegalPath_weighted_homogeneous (P Q : G →L[ℂ] G)
    (hP : ∀ v, P (P v)=P v) (hQ : ‖Q‖≤1)
    (hReject : ∀ v, P v=v → (4/5 : ℝ)*‖v‖≤‖Q v‖)
    (f : ℕ → G) (n : ℕ) {J : ℝ} (hJ : 10000*(n+1 : ℝ)≤J) :
    (∑ t ∈ Finset.range (n+1),‖f t‖^2)/(2*(n+1 : ℝ)) ≤
      J*(‖f 0-P (f 0)‖^2 + ∑ t ∈ Finset.range n, ‖f (t+1)-f t‖^2) + ‖Q (f n)‖^2 := by
  let m := ∑ t ∈ Finset.range (n+1),‖f t‖^2
  have hm : 0≤m := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJ' : 0≤J := (by positivity : 0≤10000*(n+1 : ℝ)).trans hJ
  rcases hm.eq_or_lt with h0|hPos
  · change m/_ ≤ _
    rw [← h0,zero_div]
    exact add_nonneg (mul_nonneg hJ' (add_nonneg (sq_nonneg _)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (sq_nonneg _)
  · let r := (Real.sqrt m)⁻¹
    let x (t : ℕ) := (r : ℂ) • f t
    have hr : 0≤r := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hSq : r^2=m⁻¹ := by rw [inv_pow,Real.sq_sqrt hm]
    have hn (w : G) : ‖(r : ℂ) • w‖^2=r^2*‖w‖^2 := by
      rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg hr,mul_pow]
    have hNorm : ∑ t ∈ Finset.range (n+1),‖x t‖^2=1 := by
      simp only [x,hn,← Finset.mul_sum,hSq,← show m=∑ t ∈ Finset.range (n+1),‖f t‖^2 from rfl,
        inv_mul_cancel₀ hPos.ne']
    have h := hnnLegalPath_weighted_soundness P Q hP hQ hReject x n hNorm hJ
    have hF : J*(‖x 0-P (x 0)‖^2 + ∑ t ∈ Finset.range n, ‖x (t+1)-x t‖^2) + ‖Q (x n)‖^2 =
        r^2*(J*(‖f 0-P (f 0)‖^2 + ∑ t ∈ Finset.range n, ‖f (t+1)-f t‖^2)+‖Q (f n)‖^2) := by
      simp only [x,map_smul,← smul_sub,hn,← Finset.mul_sum]
      ring
    rw [hF,hSq,← div_eq_inv_mul] at h
    change m/(2*(n+1 : ℝ))≤_
    convert (le_div_iff₀ hPos).mp h using 1 <;> ring

namespace ClockPathGraph

variable {C : Type*} [Fintype C] (g : ClockPathGraph C)
variable {F : C → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

theorem pathMass_le_legalEnergy (s : g.PathStart)
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1 ∧ U e*(U e)ᴴ=1)
    (P Q : EuclideanSpace ℂ (F s.val) →L[ℂ] EuclideanSpace ℂ (F s.val))
    (hP : ∀ v, P (P v)=P v) (hQ : ‖Q‖≤1)
    (hReject : ∀ v, P v=v → (4/5 : ℝ)*‖v‖≤‖Q v‖)
    (v : (Σ i,F i) → ℂ) {J : ℝ} (hJ : 10000*(g.pathEndIndex s.val+1 : ℝ)≤J) :
    let n := g.pathEndIndex s.val
    let f := g.pathTransportedVector s U hU v
    g.pathMass v s/(2*(n+1 : ℝ)) ≤
      J*(‖f 0-P (f 0)‖^2 + g.pathDifferenceEnergy U v s) + ‖Q (f n)‖^2 := by
  have h := hnnLegalPath_weighted_homogeneous P Q hP hQ hReject (g.pathTransportedVector s U hU v)
    (g.pathEndIndex s.val) hJ
  rwa [g.pathTransportedVector_mass,g.pathTransportedVector_energy] at h

end ClockPathGraph
end QMA1D
