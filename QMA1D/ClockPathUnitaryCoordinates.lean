import QMA1D.ClockPathEnergyComponents

/-! The path transports identify all data fibers with the initial fiber. -/

namespace QMA1D

open Matrix

noncomputable section

private theorem toEuclidean_sq {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖^2=vecNormSq v := by
  simp only [EuclideanSpace.norm_sq_eq,vecNormSq_sum_normSq,Complex.sq_norm]

def rectangularMatrixUnitary {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β ℂ) (hM : Mᴴ*M=1) (hM' : M*Mᴴ=1) :
    EuclideanSpace ℂ β ≃ₗᵢ[ℂ] EuclideanSpace ℂ α := by
  let f : EuclideanSpace ℂ β →ₗᵢ[ℂ] EuclideanSpace ℂ α :=
    { toLinearMap := M.toEuclideanLin
      norm_map' := by
        intro v
        apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        change ‖WithLp.toLp 2 (M.mulVec (WithLp.ofLp v))‖^2=‖WithLp.toLp 2 (WithLp.ofLp v)‖^2
        rw [toEuclidean_sq,toEuclidean_sq,vecNormSq_in_basis _ hM] }
  refine LinearIsometryEquiv.ofSurjective f ?_
  intro v
  refine ⟨WithLp.toLp 2 (Mᴴ.mulVec (WithLp.ofLp v)),?_⟩
  change WithLp.toLp 2 (M.mulVec (Mᴴ.mulVec (WithLp.ofLp v)))=v
  rw [Matrix.mulVec_mulVec,hM',Matrix.one_mulVec,WithLp.toLp_ofLp]

theorem rectangularMatrixUnitary_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (M : Matrix α β ℂ) (hM : Mᴴ*M=1) (hM' : M*Mᴴ=1) (v : β → ℂ) :
    rectangularMatrixUnitary M hM hM' (WithLp.toLp 2 v) = WithLp.toLp 2 (M.mulVec v) := rfl

namespace ClockPathGraph

variable {C : Type*} [Fintype C] (g : ClockPathGraph C)
variable {F : C → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- Identify the data space at time t with the initial data space by cumulative transport. -/
def pathPrefixUnitary (s : g.PathStart)
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1 ∧ U e*(U e)ᴴ=1) :
    (t : ℕ) → t≤g.pathEndIndex s.val →
      EuclideanSpace ℂ (F s.val) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (F (g.pathVertex s.val t))
  | 0, _ => LinearIsometryEquiv.refl ℂ _
  | t+1, ht =>
    let e := g.componentEdge s ⟨t,Nat.lt_of_succ_le ht⟩
    (pathPrefixUnitary s U hU t (Nat.le_of_succ_le ht)).trans
      (rectangularMatrixUnitary (U e) (hU e).1 (hU e).2)

def pathTransportedVector (s : g.PathStart)
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1 ∧ U e*(U e)ᴴ=1)
    (v : (Σ i,F i) → ℂ) (t : ℕ) : EuclideanSpace ℂ (F s.val) :=
  if ht : t≤g.pathEndIndex s.val then
    (g.pathPrefixUnitary s U hU t ht).symm (WithLp.toLp 2 (fun j => v ⟨g.pathVertex s.val t,j⟩))
  else 0

theorem pathTransportedVector_zero (s : g.PathStart)
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1 ∧ U e*(U e)ᴴ=1)
    (v : (Σ i,F i) → ℂ) :
    g.pathTransportedVector s U hU v 0=WithLp.toLp 2 (fun j => v ⟨s.val,j⟩) := by
  rw [pathTransportedVector,dif_pos (Nat.zero_le _)]
  rfl

theorem pathTransportedVector_mass (s : g.PathStart)
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1 ∧ U e*(U e)ᴴ=1)
    (v : (Σ i,F i) → ℂ) :
    (∑ t ∈ Finset.range (g.pathEndIndex s.val+1),‖g.pathTransportedVector s U hU v t‖^2)=g.pathMass v s := by
  rw [pathMass,← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro t _
  rw [pathTransportedVector,dif_pos (Nat.le_of_lt_succ t.isLt),LinearIsometryEquiv.norm_map,toEuclidean_sq]

theorem pathTransportedVector_difference (s : g.PathStart)
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1 ∧ U e*(U e)ᴴ=1)
    (v : (Σ i,F i) → ℂ) (t : Fin (g.pathEndIndex s.val)) :
    let e := g.componentEdge s t
    ‖g.pathTransportedVector s U hU v (t.val+1)-g.pathTransportedVector s U hU v t.val‖^2 =
      vecNormSq ((fun j => v ⟨e.target,j⟩) - (U e).mulVec (fun i => v ⟨e.source,i⟩)) := by
  dsimp only
  let e := g.componentEdge s t
  let P := g.pathPrefixUnitary s U hU t.val t.isLt.le
  let Q := g.pathPrefixUnitary s U hU (t.val+1) t.isLt
  have hQ (w : EuclideanSpace ℂ (F s.val)) :
      Q w = rectangularMatrixUnitary (U e) (hU e).1 (hU e).2 (P w) := rfl
  rw [← Q.norm_map (_ - _),map_sub]
  have hQT : t.val+1≤g.pathEndIndex s.val := Nat.succ_le_of_lt t.isLt
  rw [pathTransportedVector,dif_pos hQT]
  change ‖Q (Q.symm (WithLp.toLp 2 (fun j => v ⟨e.target,j⟩))) -
      Q (g.pathTransportedVector s U hU v t.val)‖^2=_
  rw [Q.apply_symm_apply,pathTransportedVector,dif_pos t.isLt.le,hQ]
  change ‖WithLp.toLp 2 (fun j => v ⟨e.target,j⟩) -
    rectangularMatrixUnitary (U e) (hU e).1 (hU e).2
      (P (P.symm (WithLp.toLp 2 (fun j => v ⟨e.source,j⟩))))‖^2=_
  rw [P.apply_symm_apply]
  exact toEuclidean_sq _

theorem pathTransportedVector_energy (s : g.PathStart)
    (U : (e : g.Edge) → Matrix (F e.target) (F e.source) ℂ)
    (hU : ∀ e, (U e)ᴴ*U e=1 ∧ U e*(U e)ᴴ=1)
    (v : (Σ i,F i) → ℂ) :
    (∑ t ∈ Finset.range (g.pathEndIndex s.val),
      ‖g.pathTransportedVector s U hU v (t+1)-g.pathTransportedVector s U hU v t‖^2) =
      g.pathDifferenceEnergy U v s := by
  rw [pathDifferenceEnergy,← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun t _ => g.pathTransportedVector_difference s U hU v t

end ClockPathGraph
end
end QMA1D
