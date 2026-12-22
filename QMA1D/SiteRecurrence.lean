import QMA1D.CentralRecurrence

/-! The truncated one-port and two-port site recurrences from AI-12, Section 4. -/

namespace QMA1D

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The data vector in rung r, before normalization of the whole encoding. -/
def siteBlock (f : ℕ → ℂ) (t : ℂ) (A : Module.End ℂ V) (w : V) (r : ℕ) : V :=
  centralAmplitude f t r • (A ^ r) w

@[simp] theorem siteBlock_zero (f : ℕ → ℂ) (t : ℂ) (A : Module.End ℂ V) (w : V) :
    siteBlock f t A w 0 = w := by
  simp [siteBlock]

theorem siteBlock_step (f : ℕ → ℂ) (t : ℂ) (A : Module.End ℂ V) (w : V)
    {r : ℕ} (hf : f r ≠ 0) :
    f r • siteBlock f t A w (r + 1) + t • A (siteBlock f t A w r) = 0 := by
  simp only [siteBlock, pow_succ' A, mul_apply_eq_comp, map_smul, smul_smul]
  rw [← add_smul, centralAmplitude_step f t r hf, zero_smul]

/-- All retained rows at a site with one auxiliary port. Fixing the vacuum
coordinate fixes the entire solution. -/
theorem siteRecurrence_one_port {m : ℕ} (f : ℕ → ℂ) (t : ℂ) (A : Module.End ℂ V)
    (hf : ∀ r < m, f r ≠ 0) (ψ : Fin (m + 1) → V) :
    (∀ r : Fin m, f r • ψ r.succ + t • A (ψ r.castSucc) = 0) ↔
      ∀ r, ψ r = siteBlock f t A (ψ 0) r := by
  constructor
  · intro rows r
    induction r using Fin.induction with
    | zero => simp
    | succ r ih =>
      have hrow := rows r
      rw [ih] at hrow
      have hformula := siteBlock_step f t A (ψ 0) (hf r r.isLt)
      have heq : f (r : ℕ) • ψ r.succ = f (r : ℕ) • siteBlock f t A (ψ 0) ((r : ℕ) + 1) :=
        add_right_cancel (hrow.trans hformula.symm)
      change ψ r.succ = siteBlock f t A (ψ 0) ((r : ℕ) + 1)
      simpa only [inv_smul_smul₀ (hf r r.isLt)] using
        congrArg (fun w : V => (f (r : ℕ))⁻¹ • w) heq
  · intro h r
    rw [h r.succ, h r.castSucc]
    exact siteBlock_step f t A (ψ 0) (hf r r.isLt)

theorem siteBlock_comm (f : ℕ → ℂ) (t : ℂ) (A : Module.End ℂ V) (w : V)
    (r s : ℕ) : siteBlock f t A (siteBlock f t A w s) r =
      siteBlock f t A (siteBlock f t A w r) s := by
  simp only [siteBlock, map_smul, smul_smul, ← mul_apply_eq_comp, ← pow_add]
  rw [add_comm r s, mul_comm (centralAmplitude f t r)]

/-- The retained rows on either port commute. The unique solution for a given
vacuum is the product of the two one-port recurrences, with the same data map A. -/
theorem siteRecurrence_two_ports {m : ℕ} (f : ℕ → ℂ) (t : ℂ) (A : Module.End ℂ V)
    (hf : ∀ r < m, f r ≠ 0) (ψ : Fin (m + 1) → Fin (m + 1) → V) :
    ((∀ (r : Fin m) (s : Fin (m + 1)),
        f r • ψ r.succ s + t • A (ψ r.castSucc s) = 0) ∧
      (∀ (r : Fin (m + 1)) (s : Fin m),
        f s • ψ r s.succ + t • A (ψ r s.castSucc) = 0)) ↔
      ∀ r s, ψ r s = siteBlock f t A (siteBlock f t A (ψ 0 0) s) r := by
  constructor
  · rintro ⟨hl, hr⟩ r s
    have h₁ := (siteRecurrence_one_port f t A hf (fun k => ψ k s)).mp (fun k => hl k s) r
    have h₂ := (siteRecurrence_one_port f t A hf (ψ 0)).mp (hr 0) s
    simpa only [h₂] using h₁
  · intro h
    constructor
    · intro r s
      rw [h r.succ s, h r.castSucc s]
      exact siteBlock_step f t A (siteBlock f t A (ψ 0 0) s) (hf r r.isLt)
    · intro r s
      rw [h r s.succ, h r s.castSucc, siteBlock_comm f t A (ψ 0 0) r s.succ,
        siteBlock_comm f t A (ψ 0 0) r s.castSucc]
      exact siteBlock_step f t A (siteBlock f t A (ψ 0 0) r) (hf s s.isLt)

end
end QMA1D
