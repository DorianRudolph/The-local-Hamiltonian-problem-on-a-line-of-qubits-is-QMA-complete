import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! Finite product weights and the majority-test error for independent Bernoulli outcomes. -/

namespace QMA1D

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The success indicator of one outcome. -/
def binarySuccess (x : Bool) : ℝ := if x then 1 else 0

def bernoulliOutcomeWeight (p : ℝ) (x : Bool) : ℝ := if x then p else 1-p

/-- Product probability of a string of outcomes. -/
def bernoulliProductWeight (p : ι → ℝ) (x : ι → Bool) : ℝ := ∏ i, bernoulliOutcomeWeight (p i) (x i)

def binarySuccessCount (x : ι → Bool) : ℝ := ∑ i, binarySuccess (x i)

private theorem product_expectation (p : ι → ℝ) (f : ι → Bool → ℝ) :
    (∑ x : ι → Bool, bernoulliProductWeight p x * ∏ i, f i (x i)) =
      ∏ i, ∑ b : Bool, bernoulliOutcomeWeight (p i) b * f i b := by
  simp only [bernoulliProductWeight, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b => bernoulliOutcomeWeight (p i) b * f i b)).symm

theorem bernoulliProductWeight_total (p : ι → ℝ) : (∑ x : ι → Bool, bernoulliProductWeight p x) = 1 := by
  simpa [Fintype.sum_bool, bernoulliOutcomeWeight] using product_expectation p (fun _ _ => 1)

theorem bernoulliProductWeight_nonneg (p : ι → ℝ) (h : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) (x : ι → Bool) :
    0 ≤ bernoulliProductWeight p x := by
  refine Finset.prod_nonneg fun i _ => ?_
  cases x i <;> simp only [bernoulliOutcomeWeight, Bool.false_eq_true, ↓reduceIte]
  · exact sub_nonneg.mpr (h i).2
  · exact (h i).1

private def centeredBinary (p : ℝ) (b : Bool) : ℝ := binarySuccess b - p

private theorem centeredBinary_mean (p : ℝ) :
    (∑ b : Bool, bernoulliOutcomeWeight p b * centeredBinary p b) = 0 := by
  simp only [Fintype.sum_bool, bernoulliOutcomeWeight, centeredBinary, binarySuccess, Bool.false_eq_true,
    ↓reduceIte]
  ring

private theorem centeredBinary_variance (p : ℝ) :
    (∑ b : Bool, bernoulliOutcomeWeight p b * (centeredBinary p b)^2) = p * (1-p) := by
  simp only [Fintype.sum_bool, bernoulliOutcomeWeight, centeredBinary, binarySuccess, Bool.false_eq_true,
    ↓reduceIte]
  ring

private theorem product_expectation_one (p : ι → ℝ) (i : ι) (f : Bool → ℝ) :
    (∑ x : ι → Bool, bernoulliProductWeight p x * f (x i)) = ∑ b : Bool, bernoulliOutcomeWeight (p i) b * f b := by
  let g (j : ι) (b : Bool) := if j = i then f b else 1
  have hg (x : ι → Bool) : (∏ j, g j (x j)) = f (x i) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    have hOther (j : {k // k ≠ i}) : g j (x j) = 1 := if_neg j.property
    simp only [hOther, Finset.prod_const_one, mul_one]
    exact if_pos rfl
  have h := product_expectation p g
  simp only [hg] at h
  rw [h, Fintype.prod_eq_mul_prod_subtype_ne _ i]
  have hOther (j : {k // k ≠ i}) : (∑ b : Bool, bernoulliOutcomeWeight (p j) b * g j b) = 1 := by
    simp [g, j.property, bernoulliOutcomeWeight]
  simp only [hOther, Finset.prod_const_one, mul_one, g, if_pos rfl]

private theorem product_centered_cross (p : ι → ℝ) (i j : ι) (hij : i ≠ j) :
    (∑ x : ι → Bool, bernoulliProductWeight p x * (centeredBinary (p i) (x i) * centeredBinary (p j) (x j))) = 0 := by
  let g (k : ι) (b : Bool) := if k = i ∨ k = j then centeredBinary (p k) b else 1
  have hg (x : ι → Bool) : (∏ k, g k (x k)) = centeredBinary (p i) (x i) * centeredBinary (p j) (x j) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    let j' : {k // k ≠ i} := ⟨j, hij.symm⟩
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun k : {k // k ≠ i} => g k (x k)) j']
    have hOther (k : {k : {k // k ≠ i} // k ≠ j'}) : g k.val (x k.val) = 1 := by
      have hk : k.val.val ≠ j := fun he => k.property (Subtype.ext he)
      simp [g, k.val.property, hk]
    simp [g, j', hOther]
  have hExp := product_expectation p g
  simp only [hg] at hExp
  rw [hExp, Fintype.prod_eq_mul_prod_subtype_ne _ i]
  have hI : (∑ b : Bool, bernoulliOutcomeWeight (p i) b * g i b) = 0 := by
    simpa [g] using centeredBinary_mean (p i)
  rw [hI, zero_mul]

/-- The variance is the sum of the individual Bernoulli variances, also for unequal probabilities. -/
theorem binarySuccessCount_variance (p : ι → ℝ) :
    (∑ x : ι → Bool, bernoulliProductWeight p x * (binarySuccessCount x - ∑ i, p i)^2) =
      ∑ i, p i * (1-p i) := by
  have hExpansion (x : ι → Bool) : bernoulliProductWeight p x * (binarySuccessCount x - ∑ i, p i)^2 =
      ∑ i, ∑ j, bernoulliProductWeight p x * (centeredBinary (p i) (x i) * centeredBinary (p j) (x j)) := by
    simp only [binarySuccessCount, ← Finset.sum_sub_distrib, centeredBinary, pow_two, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [hExpansion]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · simp only [← pow_two]
    rw [product_expectation_one p i (fun b => (centeredBinary (p i) b)^2), centeredBinary_variance]
  · intro j _ hj
    exact product_centered_cross p i j hj.symm
  · simp

/-- With a threshold at least `t` away from the mean, the event in that tail has probability
at most `m/(4 t²)`. The same estimate applies to an arbitrary subevent of either tail. -/
theorem bernoulliProductWeight_tail (p : ι → ℝ) (h : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1)
    (s : Finset (ι → Bool)) {t : ℝ} (ht : 0 < t)
    (hTail : ∀ x ∈ s, t ≤ |binarySuccessCount x - ∑ i, p i|) :
    (∑ x ∈ s, bernoulliProductWeight p x) ≤ (Fintype.card ι : ℝ) / (4*t^2) := by
  have ht₂ : 0 < t^2 := sq_pos_of_pos ht
  apply (le_div_iff₀ (by positivity : 0 < 4*t^2)).mpr
  have hV : (∑ x : ι → Bool, bernoulliProductWeight p x * (binarySuccessCount x - ∑ i, p i)^2) ≤
      (Fintype.card ι : ℝ) / 4 := by
    rw [binarySuccessCount_variance]
    calc
      _ ≤ ∑ _ : ι, (1 / 4 : ℝ) := Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (p i - 1 / 2)]
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  have hV' : (∑ x ∈ s, bernoulliProductWeight p x) * t^2 ≤ (Fintype.card ι : ℝ) / 4 := by
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ x ∈ s, bernoulliProductWeight p x * (binarySuccessCount x - ∑ i, p i)^2 := by
        refine Finset.sum_le_sum fun x hx => mul_le_mul_of_nonneg_left ?_ (bernoulliProductWeight_nonneg p h x)
        rw [← sq_abs (binarySuccessCount x - ∑ i, p i)]
        exact pow_le_pow_left₀ ht.le (hTail x hx) _
      _ ≤ ∑ x : ι → Bool, bernoulliProductWeight p x * (binarySuccessCount x - ∑ i, p i)^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun x _ _ =>
          mul_nonneg (bernoulliProductWeight_nonneg p h x) (sq_nonneg _)
      _ ≤ _ := hV
  nlinarith

/-- Accept when at least the midpoint of the completeness and soundness counts succeeds. -/
def repeatedTestThreshold (m : ℕ) (s c : ℝ) : ℝ := (m : ℝ) * (s+c)/2

private theorem bernoulli_tail_third {m : ℕ} (hm : 0 < m) {s c : ℝ} (hsc : s < c)
    (hN : 3 ≤ (m : ℝ)*(c-s)^2) :
    (m : ℝ) / (4 * ((m : ℝ)*(c-s)/2)^2) ≤ 1/3 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hGap := sub_pos.mpr hsc
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    _ ≤ (m : ℝ) * ((m : ℝ)*(c-s)^2) / 3 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 3)).mpr
      linarith [mul_le_mul_of_nonneg_left hN hm'.le]
    _ = _ := by ring

/-- At most one third of the outcome weight accepts when every register's success probability
is at most the soundness cutoff. The success probabilities need not agree. -/
theorem bernoulli_majority_soundness {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {s c : ℝ} (hsc : s < c)
    (hN : 3 ≤ (m : ℝ)*(c-s)^2) (hP : ∀ i, p i ≤ s) :
    ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => repeatedTestThreshold m s c ≤ binarySuccessCount x),
      bernoulliProductWeight p x ≤ (1/3 : ℝ) := by
  let t := (m : ℝ)*(c-s)/2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : 0 < t := by dsimp only [t]; have := sub_pos.mpr hsc; positivity
  have hMean : (∑ i, p i) ≤ (m : ℝ) * s := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => hP i)
  have hTail (x : Fin m → Bool) (hx : x ∈ Finset.univ.filter
      (fun x : Fin m → Bool => repeatedTestThreshold m s c ≤ binarySuccessCount x)) :
      t ≤ |binarySuccessCount x - ∑ i, p i| := by
    have hx' := (Finset.mem_filter.mp hx).2
    unfold repeatedTestThreshold at hx'
    exact (by dsimp only [t]; linarith : t ≤ binarySuccessCount x - ∑ i, p i).trans (le_abs_self _)
  exact (bernoulliProductWeight_tail p hp _ ht hTail).trans (by
    simpa only [Fintype.card_fin] using bernoulli_tail_third hm hsc hN)

/-- At least two thirds of the outcome weight accepts when every register's success probability
is at least the completeness cutoff. -/
theorem bernoulli_majority_completeness {m : ℕ} (hm : 0 < m) (p : Fin m → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc (0 : ℝ) 1) {s c : ℝ} (hsc : s < c)
    (hN : 3 ≤ (m : ℝ)*(c-s)^2) (hP : ∀ i, c ≤ p i) :
    (2/3 : ℝ) ≤ ∑ x ∈ Finset.univ.filter (fun x : Fin m → Bool => repeatedTestThreshold m s c ≤ binarySuccessCount x),
      bernoulliProductWeight p x := by
  let t := (m : ℝ)*(c-s)/2
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have ht : 0 < t := by dsimp only [t]; have := sub_pos.mpr hsc; positivity
  have hMean : (m : ℝ) * c ≤ ∑ i, p i := by
    simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => hP i)
  let accept (x : Fin m → Bool) := repeatedTestThreshold m s c ≤ binarySuccessCount x
  have hTail (x : Fin m → Bool) (hx : x ∈ Finset.univ.filter (fun x => ¬accept x)) :
      t ≤ |binarySuccessCount x - ∑ i, p i| := by
    have hx' : binarySuccessCount x < repeatedTestThreshold m s c := lt_of_not_ge (Finset.mem_filter.mp hx).2
    unfold repeatedTestThreshold at hx'
    exact (by dsimp only [t]; linarith : t ≤ -(binarySuccessCount x - ∑ i, p i)).trans (neg_le_abs _)
  have hFail : ∑ x ∈ Finset.univ.filter (fun x => ¬accept x), bernoulliProductWeight p x ≤ (1/3 : ℝ) :=
    (bernoulliProductWeight_tail p hp _ ht hTail).trans (by
      simpa only [Fintype.card_fin] using bernoulli_tail_third hm hsc hN)
  have hTotal := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin m → Bool)))
    accept (bernoulliProductWeight p)
  rw [bernoulliProductWeight_total] at hTotal
  change (2/3 : ℝ) ≤ ∑ x ∈ Finset.univ.filter accept, bernoulliProductWeight p x
  linarith

end

end QMA1D
