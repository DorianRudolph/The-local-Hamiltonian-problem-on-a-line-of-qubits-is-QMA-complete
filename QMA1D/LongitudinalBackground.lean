import QMA1D.PartIILongitudinalReduction

/-! Separate a common XYZ background from the variable longitudinal coordinates. -/

namespace QMA1D

noncomputable section

/-- Transport a chain across an equality of its lengths. -/
def xyzChainCast {n m : ℕ} (h : n = m) (H : XYZChain n) : XYZChain m := h ▸ H

theorem xyzChainCast_scalar {n m : ℕ} (h : n = m) (H : XYZChain n) :
    (xyzChainCast h H).scalar = H.scalar := by subst m; rfl

theorem xyzChainCast_exchange {n m : ℕ} (h : n = m) (H : XYZChain n) (e : Fin (m - 1)) (a : PauliAxis) :
    (xyzChainCast h H).exchange e a = H.exchange (Fin.cast (congrArg (· - 1) h.symm) e) a := by
  subst m
  rfl

theorem xyzChainCast_field {n m : ℕ} (h : n = m) (H : XYZChain n) (i : Fin m) (a : PauliAxis) :
    (xyzChainCast h H).field i a = H.field (Fin.cast h.symm i) a := by subst m; rfl

theorem xyzChainCast_energy {n m : ℕ} (h : n = m) (H : XYZChain n) :
    Emin (xyzChainCast h H).toMatrix = Emin H.toMatrix := by subst m; rfl

def longitudinalBackground {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (H : XYZChain n) : XYZChain n :=
  { H with field := fun i a => if p i ∧ a = .Z then 0 else H.field i a }

def longitudinalCoordinates {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (H : XYZChain n) (i : Fin n) : ℝ :=
  if p i then H.field i .Z else 0

theorem longitudinalBackground_coefficients {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (H : XYZChain n)
    (h : ∀ i a, |H.field i a| ≤ 1) : ∀ i a, |(longitudinalBackground p H).field i a| ≤ 1 := by
  intro i a
  change |if p i ∧ a = .Z then 0 else H.field i a| ≤ 1
  split <;> simp [h]

theorem longitudinalCoordinates_bound {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (H : XYZChain n)
    (h : ∀ i a, |H.field i a| ≤ 1) : ∀ i, |longitudinalCoordinates p H i| ≤ 1 := by
  intro i
  unfold longitudinalCoordinates
  split <;> simp [h]

theorem xyzAddLongitudinal_background {m : ℕ} (p : Fin (m + 1) → Prop) [DecidablePred p]
    (H K : XYZChain (m + 1)) (hScalar : H.scalar = K.scalar) (hExchange : H.exchange = K.exchange)
    (hField : ∀ i a, ¬(p i ∧ a = .Z) → H.field i a = K.field i a) :
    xyzAddLongitudinal (longitudinalBackground p H) (longitudinalCoordinates p K) = K := by
  have hField' : (xyzAddLongitudinal (longitudinalBackground p H) (longitudinalCoordinates p K)).field = K.field := by
    funext i a
    by_cases hi : p i
    · by_cases ha : a = .Z
      · subst a
        simp [xyzAddLongitudinal, longitudinalBackground, longitudinalCoordinates, hi]
      · simp [xyzAddLongitudinal, longitudinalBackground, longitudinalCoordinates, ha, hField i a (by simp [ha])]
    · simp [xyzAddLongitudinal, longitudinalBackground, longitudinalCoordinates, hi, hField i a (by simp [hi])]
  cases H
  cases K
  simp_all [xyzAddLongitudinal, longitudinalBackground]

end

end QMA1D
