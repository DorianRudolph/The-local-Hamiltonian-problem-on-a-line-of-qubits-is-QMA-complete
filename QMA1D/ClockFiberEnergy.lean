import QMA1D.QuantumTestAmplification

/-! Block matrix identities for a finite set of clock vertices and their data spaces. -/

namespace QMA1D

open Matrix

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {F : ι → Type*} [∀ i, Fintype (F i)] [∀ i, DecidableEq (F i)]

/-- Embed a data vector supported at one clock vertex. -/
def clockFiberEmbedding (a : ι) : Matrix (Σ i, F i) (F a) ℂ :=
  Matrix.of fun x i => if x=⟨a,i⟩ then 1 else 0

def clockFiberProjection (a : ι) : Matrix (Σ i, F i) (Σ i, F i) ℂ :=
  Matrix.diagonal fun x => if x.1=a then 1 else 0

theorem clockFiberEmbedding_adjoint_mulVec (a : ι) (v : (Σ i, F i) → ℂ) :
    (clockFiberEmbedding (F := F) a)ᴴ.mulVec v = fun j => v ⟨a,j⟩ := by
  funext j
  simp [clockFiberEmbedding,Matrix.mulVec,Matrix.conjTranspose_apply,dotProduct,apply_ite,ite_mul,eq_comm]

theorem clockFiberEmbedding_isometry (a : ι) :
    (clockFiberEmbedding (F := F) a)ᴴ * clockFiberEmbedding (F := F) a = 1 := by
  ext i j : 1
  simpa only [Matrix.mul_apply,Matrix.mulVec, dotProduct, Matrix.one_apply,clockFiberEmbedding,
    Matrix.of_apply, Sigma.mk.inj_iff, heq_eq_eq, true_and] using
    congrFun (clockFiberEmbedding_adjoint_mulVec (F := F) a (clockFiberEmbedding (F := F) a · j)) i

theorem clockFiberEmbedding_projector (a : ι) :
    clockFiberEmbedding (F := F) a * (clockFiberEmbedding a)ᴴ = clockFiberProjection (F := F) a := by
  ext x y : 1
  by_cases hx : x.1=a
  · rcases x with ⟨i,u⟩
    change i=a at hx
    subst i
    simp only [clockFiberEmbedding,clockFiberProjection,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Matrix.of_apply,Matrix.diagonal_apply,Sigma.mk.inj_iff,heq_eq_eq,true_and,ite_true]
    rw [Finset.sum_eq_single u]
    · simp [eq_comm,apply_ite]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  · have h (j : F a) : x≠⟨a,j⟩ := fun he => hx (congrArg Sigma.fst he)
    simp [clockFiberEmbedding,clockFiberProjection,Matrix.mul_apply,Matrix.diagonal_apply,h,hx]

def clockFiberForward (a b : ι) (U : Matrix (F b) (F a) ℂ) :
    Matrix (Σ i, F i) (Σ i, F i) ℂ :=
  clockFiberEmbedding b * U * (clockFiberEmbedding a)ᴴ

theorem clockFiberForward_active (a b : ι) (U : Matrix (F b) (F a) ℂ) (i : F b) (j : F a) :
    clockFiberForward a b U ⟨b,i⟩ ⟨a,j⟩=U i j := by
  simp [clockFiberForward,clockFiberEmbedding,Matrix.mul_apply,Matrix.conjTranspose_apply,
    apply_ite,ite_mul,mul_ite,Sigma.mk.inj_iff,heq_eq_eq]

theorem clockFiberForward_inactive (a b : ι) (U : Matrix (F b) (F a) ℂ) (x y : Σ i, F i)
    (h : x.1≠b ∨ y.1≠a) : clockFiberForward a b U x y=0 := by
  rcases h with hx|hy
  · have h (j : F b) : x≠⟨b,j⟩ := fun he => hx (congrArg Sigma.fst he)
    simp [clockFiberForward,clockFiberEmbedding,Matrix.mul_apply,h]
  · have h (j : F a) : y≠⟨a,j⟩ := fun he => hy (congrArg Sigma.fst he)
    simp [clockFiberForward,clockFiberEmbedding,Matrix.mul_apply,Matrix.conjTranspose_apply,h]

def clockFiberDifference (a b : ι) (U : Matrix (F b) (F a) ℂ) :
    Matrix (F b) (Σ i, F i) ℂ :=
  (clockFiberEmbedding b)ᴴ - U * (clockFiberEmbedding a)ᴴ

theorem clockFiberDifference_gram (a b : ι) (U : Matrix (F b) (F a) ℂ) (hU : Uᴴ*U=1) :
    (clockFiberDifference a b U)ᴴ * clockFiberDifference a b U =
      (clockFiberProjection a + clockFiberProjection b) -
        (clockFiberForward a b U + (clockFiberForward a b U)ᴴ) := by
  simp only [clockFiberDifference,clockFiberForward,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,Matrix.sub_mul,Matrix.mul_sub,← Matrix.mul_assoc,
    clockFiberEmbedding_projector]
  have h : ((clockFiberEmbedding a * Uᴴ) * U) * (clockFiberEmbedding a)ᴴ =
      clockFiberProjection a := by
    rw [Matrix.mul_assoc (clockFiberEmbedding a),hU,Matrix.mul_one,clockFiberEmbedding_projector]
  rw [h]
  abel

theorem clockFiberDifference_mulVec (a b : ι) (U : Matrix (F b) (F a) ℂ) (v : (Σ i, F i) → ℂ) :
    (clockFiberDifference a b U).mulVec v = (fun j => v ⟨b,j⟩) - U.mulVec (fun i => v ⟨a,i⟩) := by
  rw [clockFiberDifference,Matrix.sub_mulVec,← Matrix.mulVec_mulVec]
  simp only [clockFiberEmbedding_adjoint_mulVec]

theorem rayleigh_gram_eq_vecNormSq {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℂ) (v : β → ℂ) : rayleigh (Mᴴ*M) v = vecNormSq (M.mulVec v) := by
  rw [rayleigh,← Matrix.mulVec_mulVec,innerVec_conjTranspose_mulVec,Matrix.conjTranspose_conjTranspose,vecNormSq]

theorem clockFiberDifference_rayleigh (a b : ι) (U : Matrix (F b) (F a) ℂ) (hU : Uᴴ*U=1)
    (v : (Σ i, F i) → ℂ) :
    rayleigh ((clockFiberProjection a + clockFiberProjection b) -
      (clockFiberForward a b U + (clockFiberForward a b U)ᴴ)) v =
      vecNormSq ((fun j => v ⟨b,j⟩) - U.mulVec (fun i => v ⟨a,i⟩)) := by
  rw [← clockFiberDifference_gram _ _ _ hU,rayleigh_gram_eq_vecNormSq,clockFiberDifference_mulVec]

theorem clockFiberProjection_rayleigh (a : ι) (v : (Σ i, F i) → ℂ) :
    rayleigh (clockFiberProjection a) v = vecNormSq (fun j : F a => v ⟨a,j⟩) := by
  have h := rayleigh_gram_eq_vecNormSq (clockFiberEmbedding (F := F) a)ᴴ v
  rwa [Matrix.conjTranspose_conjTranspose,clockFiberEmbedding_projector,clockFiberEmbedding_adjoint_mulVec] at h

end
end QMA1D
