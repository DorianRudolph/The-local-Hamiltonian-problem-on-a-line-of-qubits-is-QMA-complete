import Mathlib.Tactic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Extension
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryLog
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Fold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import QMA1D.RationalLongitudinalReduction
import QMA1D.ResponseRationalByproducts
import QMA1D.ResponseRationalCalibration

/-!
# Polynomial-Time Certificates for Part II Core Primitives

Proves `Turing.MultiTapeTM.ComputableInPolyTime` for all fixed-dimension algebraic and
iterative primitives used by Part II (`partIICompileXYZLongitudinal`):

- `GaussianInt`, `GaussianRat`, fixed-size `Fin`-indexed vectors/matrices, and `PauliAxis` maps;
- `sufficientDyadicBits`, `roundDyadicRat`, `roundNearestDyadicRat`, `rationalSqrtDyadic`;
- `coreBisectionIndex` and `coreGroundDyadic`;
- `responseProjectedCalibrationApprox` and `responseRationalCoreBasis` (including the
  logarithmic-step Newton iteration `eagerGramInverseSqrtNewton`);
- `responseSparseRationalGram responseInverseScale` (sparse 65472×24 integer Neumann iteration);
- `responseRationalCalibration` (clamped dyadic contraction iteration).
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048

namespace QMA1D.Part2

open Matrix Turing.MultiTapeTM QMA1D

/-! ## Section 1: Encodings & Basic Algebraic Primitives -/

/-- Binary encoding of `GaussianInt = Zsqrtd (-1)` as `(re, im) : ℤ × ℤ`. -/
def encGaussianInt : GaussianInt ↪ List Bool :=
  (⟨fun z => (z.re, z.im), fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; simp [h]⟩ : GaussianInt ↪ ℤ × ℤ).trans
    (encPair encIntBin encIntBin)

/-- Binary encoding of `GaussianRat = QuadraticAlgebra ℚ (-1) 0` as `(re, im) : ℚ × ℚ`. -/
def encGaussianRat : GaussianRat ↪ List Bool :=
  (⟨fun z => (z.re, z.im), fun a b h => by
    cases a; cases b; simp only [Prod.mk.injEq] at h; simp [h]⟩ : GaussianRat ↪ ℚ × ℚ).trans
    (encPair encRat encRat)

/-- Encoding of a fixed-size function `Fin k → α` via `List.ofFn`. -/
def encFinFun (k : ℕ) {α : Type} (encA : α ↪ List Bool) : (Fin k → α) ↪ List Bool :=
  (⟨List.ofFn, List.ofFn_injective⟩ : (Fin k → α) ↪ List α).trans (encList encA)

/-- Encoding of a fixed-size matrix `Matrix (Fin r) (Fin c) α`. -/
def encFinMat (r c : ℕ) {α : Type} (encA : α ↪ List Bool) : Matrix (Fin r) (Fin c) α ↪ List Bool :=
  encFinFun r (encFinFun c encA)

/-- Encoding of `PauliAxis → α` as a triple `(f .X, f .Y, f .Z)`. -/
def encAxisFun {α : Type} (encA : α ↪ List Bool) : (PauliAxis → α) ↪ List Bool :=
  (⟨fun f => (f .X, f .Y, f .Z), fun f g h => by
    funext a; cases a <;> simp_all⟩ : (PauliAxis → α) ↪ α × α × α).trans
    (encPair encA (encPair encA encA))

lemma length_encList_le_of_forall {α : Type} (encA : α ↪ List Bool) (l : List α) {M : ℕ}
    (h : ∀ a ∈ l, (encA a).length ≤ M) :
    (encList encA l).length ≤ l.length * (2 * M + 1) := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha := h a List.mem_cons_self
    have hl := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [Nat.add_mul, one_mul, Nat.add_comm (l.length * _)]
    exact Nat.add_le_add (by omega) hl

lemma length_encFinFun_le {k : ℕ} {α : Type} (encA : α ↪ List Bool) (f : Fin k → α) {M : ℕ}
    (h : ∀ i, (encA (f i)).length ≤ M) :
    (encFinFun k encA f).length ≤ k * (2 * M + 1) := by
  have h1 := length_encList_le_of_forall encA (List.ofFn f) (M := M) fun a ha => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact h i
  simpa only [encFinFun, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
    List.length_ofFn] using h1

lemma length_encFinMat_le {r c : ℕ} {α : Type} (encA : α ↪ List Bool) (A : Matrix (Fin r) (Fin c) α)
    {M : ℕ} (h : ∀ i j, (encA (A i j)).length ≤ M) :
    (encFinMat r c encA A).length ≤ r * (2 * (c * (2 * M + 1)) + 1) :=
  length_encFinFun_le _ A fun i => length_encFinFun_le encA (A i) fun j => h i j

/-! ### `GaussianInt` polynomial-time operations -/

private lemma gi_add_re (a b : GaussianInt) : (a + b).re = a.re + b.re := rfl
private lemma gi_add_im (a b : GaussianInt) : (a + b).im = a.im + b.im := rfl
private lemma gi_sub_re (a b : GaussianInt) : (a - b).re = a.re - b.re := rfl
private lemma gi_sub_im (a b : GaussianInt) : (a - b).im = a.im - b.im := rfl
private lemma gi_neg_re (a : GaussianInt) : (-a).re = -a.re := rfl
private lemma gi_neg_im (a : GaussianInt) : (-a).im = -a.im := rfl
private lemma gi_mul_re (a b : GaussianInt) : (a * b).re = a.re * b.re + (-1) * a.im * b.im := rfl
private lemma gi_mul_im (a b : GaussianInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl
private lemma gi_intCast_re (z : ℤ) : ((z : GaussianInt)).re = z := rfl
private lemma gi_intCast_im (z : ℤ) : ((z : GaussianInt)).im = 0 := rfl
private lemma gi_natCast_re (n : ℕ) : ((n : GaussianInt)).re = n := rfl
private lemma gi_natCast_im (n : ℕ) : ((n : GaussianInt)).im = 0 := rfl

private lemma gi_l1_add (u v : GaussianInt) :
    (u + v).re.natAbs + (u + v).im.natAbs ≤ (u.re.natAbs + u.im.natAbs) + (v.re.natAbs + v.im.natAbs) := by
  rw [gi_add_re, gi_add_im]
  have := Int.natAbs_add_le u.re v.re; have := Int.natAbs_add_le u.im v.im; omega

private lemma gi_l1_sub (u v : GaussianInt) :
    (u - v).re.natAbs + (u - v).im.natAbs ≤ (u.re.natAbs + u.im.natAbs) + (v.re.natAbs + v.im.natAbs) := by
  rw [gi_sub_re, gi_sub_im]
  have := Int.natAbs_sub_le u.re v.re; have := Int.natAbs_sub_le u.im v.im; omega

lemma gaussianInt_re_polytime : ComputableInPolyTime Zsqrtd.re encGaussianInt encIntBin :=
  (ComputableInPolyTime.fst encIntBin encIntBin).comp
    (ComputableInPolyTime.of_eq (f := fun z : GaussianInt => (z.re, z.im)) fun _ => rfl)

lemma gaussianInt_im_polytime : ComputableInPolyTime Zsqrtd.im encGaussianInt encIntBin :=
  (ComputableInPolyTime.snd encIntBin encIntBin).comp
    (ComputableInPolyTime.of_eq (f := fun z : GaussianInt => (z.re, z.im)) fun _ => rfl)

lemma gaussianInt_mk_polytime {α : Type} {enc : α ↪ List Bool} {r i : α → ℤ}
    (hr : ComputableInPolyTime r enc encIntBin) (hi : ComputableInPolyTime i enc encIntBin) :
    ComputableInPolyTime (fun x => (⟨r x, i x⟩ : GaussianInt)) enc encGaussianInt :=
  (hr.prod hi).of_enc_eq fun _ => rfl

lemma gaussianInt_add_polytime :
    ComputableInPolyTime (fun p : GaussianInt × GaussianInt => p.1 + p.2)
      (encPair encGaussianInt encGaussianInt) encGaussianInt := by
  have h1 := ComputableInPolyTime.fst encGaussianInt encGaussianInt
  have h2 := ComputableInPolyTime.snd encGaussianInt encGaussianInt
  exact (gaussianInt_mk_polytime
    (ComputableInPolyTime.intBin_add' (gaussianInt_re_polytime.comp h1) (gaussianInt_re_polytime.comp h2))
    (ComputableInPolyTime.intBin_add' (gaussianInt_im_polytime.comp h1) (gaussianInt_im_polytime.comp h2))).of_enc_eq
    fun p => congrArg encGaussianInt (by ext <;> rfl)

lemma gaussianInt_sub_polytime :
    ComputableInPolyTime (fun p : GaussianInt × GaussianInt => p.1 - p.2)
      (encPair encGaussianInt encGaussianInt) encGaussianInt := by
  have h1 := ComputableInPolyTime.fst encGaussianInt encGaussianInt
  have h2 := ComputableInPolyTime.snd encGaussianInt encGaussianInt
  exact (gaussianInt_mk_polytime
    (ComputableInPolyTime.intBin_sub' (gaussianInt_re_polytime.comp h1) (gaussianInt_re_polytime.comp h2))
    (ComputableInPolyTime.intBin_sub' (gaussianInt_im_polytime.comp h1) (gaussianInt_im_polytime.comp h2))).of_enc_eq
    fun p => congrArg encGaussianInt (by ext <;> rfl)

lemma gaussianInt_mul_polytime :
    ComputableInPolyTime (fun p : GaussianInt × GaussianInt => p.1 * p.2)
      (encPair encGaussianInt encGaussianInt) encGaussianInt := by
  have h1 := ComputableInPolyTime.fst encGaussianInt encGaussianInt
  have h2 := ComputableInPolyTime.snd encGaussianInt encGaussianInt
  have r1 := gaussianInt_re_polytime.comp h1
  have i1 := gaussianInt_im_polytime.comp h1
  have r2 := gaussianInt_re_polytime.comp h2
  have i2 := gaussianInt_im_polytime.comp h2
  have hre := ComputableInPolyTime.intBin_sub'
    (ComputableInPolyTime.intBin_mul' r1 r2) (ComputableInPolyTime.intBin_mul' i1 i2)
  have him := ComputableInPolyTime.intBin_add'
    (ComputableInPolyTime.intBin_mul' r1 i2) (ComputableInPolyTime.intBin_mul' i1 r2)
  exact (gaussianInt_mk_polytime hre him).of_enc_eq fun p => congrArg encGaussianInt (by
    ext <;> simp [gi_mul_re, gi_mul_im] <;> ring)

lemma gaussianInt_intCast_polytime :
    ComputableInPolyTime (fun z : ℤ => (z : GaussianInt)) encIntBin encGaussianInt :=
  (gaussianInt_mk_polytime (ComputableInPolyTime.id' (encIn := encIntBin))
    (ComputableInPolyTime.const (0 : ℤ))).of_enc_eq fun z => congrArg encGaussianInt (by ext <;> simp)

lemma gaussianInt_natCast_polytime :
    ComputableInPolyTime (fun n : ℕ => (n : GaussianInt)) encNat encGaussianInt :=
  (gaussianInt_intCast_polytime.comp ComputableInPolyTime.intBin_natCast).of_enc_eq
    fun n => congrArg encGaussianInt (by ext <;> simp)

lemma gaussianInt_add' {α : Type} {enc : α ↪ List Bool} {f g : α → GaussianInt}
    (hf : ComputableInPolyTime f enc encGaussianInt) (hg : ComputableInPolyTime g enc encGaussianInt) :
    ComputableInPolyTime (fun x => f x + g x) enc encGaussianInt :=
  (gaussianInt_add_polytime.comp (hf.prod hg)).of_enc_eq fun _ => rfl

lemma gaussianInt_sub' {α : Type} {enc : α ↪ List Bool} {f g : α → GaussianInt}
    (hf : ComputableInPolyTime f enc encGaussianInt) (hg : ComputableInPolyTime g enc encGaussianInt) :
    ComputableInPolyTime (fun x => f x - g x) enc encGaussianInt :=
  (gaussianInt_sub_polytime.comp (hf.prod hg)).of_enc_eq fun _ => rfl

lemma gaussianInt_mul' {α : Type} {enc : α ↪ List Bool} {f g : α → GaussianInt}
    (hf : ComputableInPolyTime f enc encGaussianInt) (hg : ComputableInPolyTime g enc encGaussianInt) :
    ComputableInPolyTime (fun x => f x * g x) enc encGaussianInt :=
  (gaussianInt_mul_polytime.comp (hf.prod hg)).of_enc_eq fun _ => rfl

/-! ### `GaussianRat` polynomial-time operations -/

lemma gaussianRat_re_polytime : ComputableInPolyTime QuadraticAlgebra.re encGaussianRat encRat :=
  (ComputableInPolyTime.fst encRat encRat).comp
    (ComputableInPolyTime.of_eq (f := fun z : GaussianRat => (z.re, z.im)) fun _ => rfl)

lemma gaussianRat_im_polytime : ComputableInPolyTime QuadraticAlgebra.im encGaussianRat encRat :=
  (ComputableInPolyTime.snd encRat encRat).comp
    (ComputableInPolyTime.of_eq (f := fun z : GaussianRat => (z.re, z.im)) fun _ => rfl)

lemma gaussianRat_mk_polytime {α : Type} {enc : α ↪ List Bool} {r i : α → ℚ}
    (hr : ComputableInPolyTime r enc encRat) (hi : ComputableInPolyTime i enc encRat) :
    ComputableInPolyTime (fun x => (⟨r x, i x⟩ : GaussianRat)) enc encGaussianRat :=
  (hr.prod hi).of_enc_eq fun _ => rfl

lemma gaussianRat_add_polytime :
    ComputableInPolyTime (fun p : GaussianRat × GaussianRat => p.1 + p.2)
      (encPair encGaussianRat encGaussianRat) encGaussianRat := by
  have h1 := ComputableInPolyTime.fst encGaussianRat encGaussianRat
  have h2 := ComputableInPolyTime.snd encGaussianRat encGaussianRat
  exact (gaussianRat_mk_polytime
    (ComputableInPolyTime.rat_add' (gaussianRat_re_polytime.comp h1) (gaussianRat_re_polytime.comp h2))
    (ComputableInPolyTime.rat_add' (gaussianRat_im_polytime.comp h1) (gaussianRat_im_polytime.comp h2))).of_enc_eq
    fun p => congrArg encGaussianRat (by ext <;> rfl)

lemma gaussianRat_sub_polytime :
    ComputableInPolyTime (fun p : GaussianRat × GaussianRat => p.1 - p.2)
      (encPair encGaussianRat encGaussianRat) encGaussianRat := by
  have h1 := ComputableInPolyTime.fst encGaussianRat encGaussianRat
  have h2 := ComputableInPolyTime.snd encGaussianRat encGaussianRat
  exact (gaussianRat_mk_polytime
    (ComputableInPolyTime.rat_sub' (gaussianRat_re_polytime.comp h1) (gaussianRat_re_polytime.comp h2))
    (ComputableInPolyTime.rat_sub' (gaussianRat_im_polytime.comp h1) (gaussianRat_im_polytime.comp h2))).of_enc_eq
    fun p => congrArg encGaussianRat (by ext <;> rfl)

lemma gaussianRat_neg_polytime :
    ComputableInPolyTime (fun z : GaussianRat => -z) encGaussianRat encGaussianRat :=
  (gaussianRat_mk_polytime
    (ComputableInPolyTime.rat_neg.comp gaussianRat_re_polytime)
    (ComputableInPolyTime.rat_neg.comp gaussianRat_im_polytime)).of_enc_eq
    fun z => congrArg encGaussianRat (by ext <;> rfl)

lemma gaussianRat_star_polytime :
    ComputableInPolyTime (fun z : GaussianRat => star z) encGaussianRat encGaussianRat :=
  (gaussianRat_mk_polytime
    gaussianRat_re_polytime
    (ComputableInPolyTime.rat_neg.comp gaussianRat_im_polytime)).of_enc_eq
    fun z => congrArg encGaussianRat (by ext <;> simp)

lemma gaussianRat_mul_polytime :
    ComputableInPolyTime (fun p : GaussianRat × GaussianRat => p.1 * p.2)
      (encPair encGaussianRat encGaussianRat) encGaussianRat := by
  have h1 := ComputableInPolyTime.fst encGaussianRat encGaussianRat
  have h2 := ComputableInPolyTime.snd encGaussianRat encGaussianRat
  have r1 := gaussianRat_re_polytime.comp h1
  have i1 := gaussianRat_im_polytime.comp h1
  have r2 := gaussianRat_re_polytime.comp h2
  have i2 := gaussianRat_im_polytime.comp h2
  have hre := ComputableInPolyTime.rat_sub'
    (ComputableInPolyTime.rat_mul' r1 r2) (ComputableInPolyTime.rat_mul' i1 i2)
  have him := ComputableInPolyTime.rat_add'
    (ComputableInPolyTime.rat_mul' r1 i2) (ComputableInPolyTime.rat_mul' i1 r2)
  exact (gaussianRat_mk_polytime hre him).of_enc_eq fun p => congrArg encGaussianRat (by
    ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring)

lemma gaussianRatScale_polytime :
    ComputableInPolyTime (fun p : ℚ × GaussianRat => gaussianRatScale p.1 p.2)
      (encPair encRat encGaussianRat) encGaussianRat := by
  have hq := ComputableInPolyTime.fst encRat encGaussianRat
  have hz := ComputableInPolyTime.snd encRat encGaussianRat
  exact (gaussianRat_mk_polytime
    (ComputableInPolyTime.rat_mul' hq (gaussianRat_re_polytime.comp hz))
    (ComputableInPolyTime.rat_mul' hq (gaussianRat_im_polytime.comp hz))).of_enc_eq
    fun p => congrArg encGaussianRat rfl

lemma gaussianIntRat_polytime :
    ComputableInPolyTime gaussianIntRat encGaussianInt encGaussianRat :=
  (gaussianRat_mk_polytime
    (ComputableInPolyTime.rat_intCast.comp gaussianInt_re_polytime)
    (ComputableInPolyTime.rat_intCast.comp gaussianInt_im_polytime)).of_enc_eq
    fun _ => rfl

lemma gaussianRat_add' {α : Type} {enc : α ↪ List Bool} {f g : α → GaussianRat}
    (hf : ComputableInPolyTime f enc encGaussianRat) (hg : ComputableInPolyTime g enc encGaussianRat) :
    ComputableInPolyTime (fun x => f x + g x) enc encGaussianRat :=
  (gaussianRat_add_polytime.comp (hf.prod hg)).of_enc_eq fun _ => rfl

lemma gaussianRat_sub' {α : Type} {enc : α ↪ List Bool} {f g : α → GaussianRat}
    (hf : ComputableInPolyTime f enc encGaussianRat) (hg : ComputableInPolyTime g enc encGaussianRat) :
    ComputableInPolyTime (fun x => f x - g x) enc encGaussianRat :=
  (gaussianRat_sub_polytime.comp (hf.prod hg)).of_enc_eq fun _ => rfl

lemma gaussianRat_mul' {α : Type} {enc : α ↪ List Bool} {f g : α → GaussianRat}
    (hf : ComputableInPolyTime f enc encGaussianRat) (hg : ComputableInPolyTime g enc encGaussianRat) :
    ComputableInPolyTime (fun x => f x * g x) enc encGaussianRat :=
  (gaussianRat_mul_polytime.comp (hf.prod hg)).of_enc_eq fun _ => rfl

lemma gaussianRatScale' {α : Type} {enc : α ↪ List Bool} {q : α → ℚ} {z : α → GaussianRat}
    (hq : ComputableInPolyTime q enc encRat) (hz : ComputableInPolyTime z enc encGaussianRat) :
    ComputableInPolyTime (fun x => gaussianRatScale (q x) (z x)) enc encGaussianRat :=
  (gaussianRatScale_polytime.comp (hq.prod hz)).of_enc_eq fun _ => rfl

/-! ### `Nat.log2`, `sufficientDyadicBits`, rounding, and `rationalSqrtDyadic` -/

lemma nat_log2_binary_to_unary : ComputableInPolyTime Nat.log2 encNat encUnary := by
  have hlen : ComputableInPolyTime (fun n : ℕ => (encNat n).length - 1) encNat encUnary :=
    ComputableInPolyTime.unary_sub' (ComputableInPolyTime.encoding_length encNat)
      (ComputableInPolyTime.const 1)
  refine hlen.of_enc_eq fun n => congrArg encUnary ?_
  change n.log2 = n.bits.length - 1
  rw [Nat.size_eq_bits_len]
  by_cases hn : n = 0
  · subst hn; simp
  · have h1 : n.size ≤ n.log2 + 1 := Nat.size_le.mpr ((Nat.log2_lt hn).mp (Nat.lt_succ_self _))
    have h2 : n.log2 + 1 ≤ n.size := by
      by_contra hlt
      have hle : n.size ≤ n.log2 := by omega
      have ha := (Nat.lt_size_self n).trans_le (Nat.pow_le_pow_right (by decide) hle)
      have hb := Nat.log2_self_le hn
      omega
    omega

lemma sufficientDyadicBits_polytime :
    ComputableInPolyTime (fun p : ℕ × ℚ => sufficientDyadicBits p.1 p.2)
      (encPair encUnary encRat) encUnary := by
  have hL := ComputableInPolyTime.fst encUnary encRat
  have hden := ComputableInPolyTime.rat_den.comp (ComputableInPolyTime.snd encUnary encRat)
  have hlog := nat_log2_binary_to_unary.comp hden
  unfold sufficientDyadicBits
  fun_prop

lemma roundDyadicRat_polytime' :
    ComputableInPolyTime (fun p : ℕ × ℚ => roundDyadicRat p.1 p.2)
      (encPair encUnary encRat) encRat := by
  have hPow := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const (2 : ℚ))
    (ComputableInPolyTime.fst encUnary encRat)
  have hMul := ComputableInPolyTime.rat_mul' hPow (ComputableInPolyTime.snd encUnary encRat)
  exact (ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_intCast.comp (ComputableInPolyTime.rat_floor.comp hMul)) hPow).of_enc_eq
    fun _ => rfl

lemma roundNearestDyadicRat_polytime :
    ComputableInPolyTime (fun p : ℕ × ℚ => roundNearestDyadicRat p.1 p.2)
      (encPair encUnary encRat) encRat := by
  have hb := ComputableInPolyTime.fst encUnary encRat
  have hq := ComputableInPolyTime.snd encUnary encRat
  have hPow := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const (2 : ℚ)) hb
  have hHalf := ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (1 : ℚ))
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (2 : ℚ)) hPow)
  exact (roundDyadicRat_polytime'.comp (hb.prod (ComputableInPolyTime.rat_add' hq hHalf))).of_enc_eq
    fun _ => rfl

lemma rat_max_polytime :
    ComputableInPolyTime (fun p : ℚ × ℚ => max p.1 p.2) (encPair encRat encRat) encRat :=
  (ComputableInPolyTime.ite'
    (ComputableInPolyTime.rat_le' (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))
    (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)).of_enc_eq fun p =>
    congrArg encRat (by by_cases h : p.1 ≤ p.2 <;> simp [h, max_eq_right, max_eq_left]; exact le_of_not_ge h)

lemma rat_min_polytime :
    ComputableInPolyTime (fun p : ℚ × ℚ => min p.1 p.2) (encPair encRat encRat) encRat :=
  (ComputableInPolyTime.ite'
    (ComputableInPolyTime.rat_le' (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _))
    (ComputableInPolyTime.fst _ _) (ComputableInPolyTime.snd _ _)).of_enc_eq fun p =>
    congrArg encRat (by by_cases h : p.1 ≤ p.2 <;> simp [h, min_eq_left, min_eq_right]; exact le_of_not_ge h)

lemma rat_abs_polytime : ComputableInPolyTime (fun q : ℚ => |q|) encRat encRat :=
  (ComputableInPolyTime.ite'
    (ComputableInPolyTime.rat_le' (ComputableInPolyTime.const (0 : ℚ)) (ComputableInPolyTime.id' (encIn := encRat)))
    (ComputableInPolyTime.id' (encIn := encRat))
    ComputableInPolyTime.rat_neg).of_enc_eq fun q =>
    congrArg encRat (by by_cases h : 0 ≤ q <;> simp [h, abs_of_nonneg, abs_of_neg]; linarith)

lemma clampCoordinate_rat_polytime :
    ComputableInPolyTime (fun p : ℚ × ℚ => clampCoordinate p.1 p.2) (encPair encRat encRat) encRat := by
  have hr := ComputableInPolyTime.fst encRat encRat
  have hx := ComputableInPolyTime.snd encRat encRat
  exact (rat_max_polytime.comp
    ((ComputableInPolyTime.rat_neg.comp hr).prod (rat_min_polytime.comp (hr.prod hx)))).of_enc_eq
    fun _ => rfl

lemma rationalSqrtDyadic_polytime :
    ComputableInPolyTime (fun p : ℚ × ℕ => rationalSqrtDyadic p.1 p.2)
      (encPair encRat encUnary) encRat := by
  have hx := ComputableInPolyTime.fst encRat encUnary
  have hp := ComputableInPolyTime.snd encRat encUnary
  have hnum : ComputableInPolyTime (fun p : ℚ × ℕ => p.1.num.natAbs) (encPair encRat encUnary) encNat :=
    ComputableInPolyTime.intBin_natAbs.comp (ComputableInPolyTime.rat_num.comp hx)
  have hden : ComputableInPolyTime (fun p : ℚ × ℕ => p.1.den) (encPair encRat encUnary) encNat :=
    ComputableInPolyTime.rat_den.comp hx
  have h2p : ComputableInPolyTime (fun p : ℚ × ℕ => 2 ^ (2 * p.2)) (encPair encRat encUnary) encNat :=
    ComputableInPolyTime.binary_two_pow.comp (by fun_prop)
  have hdiv : ComputableInPolyTime (fun p : ℚ × ℕ => p.1.num.natAbs * 2 ^ (2 * p.2) / p.1.den)
      (encPair encRat encUnary) encNat :=
    ComputableInPolyTime.binary_div' (ComputableInPolyTime.binary_mul' hnum h2p) hden
  have hsqrt : ComputableInPolyTime (fun p : ℚ × ℕ => rationalSqrtIndex p.1 p.2)
      (encPair encRat encUnary) encNat :=
    ComputableInPolyTime.binary_sqrt.comp hdiv
  have hpowQ : ComputableInPolyTime (fun p : ℚ × ℕ => (2 : ℚ) ^ p.2) (encPair encRat encUnary) encRat :=
    ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const (2 : ℚ)) hp
  exact ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_natCast.comp hsqrt) hpowQ

/-! ### Fixed-size `Fin` vector/matrix combinators -/

lemma encFinFun_apply_polytime {k : ℕ} {α : Type} (encA : α ↪ List Bool) (i : Fin k) (d : α) :
    ComputableInPolyTime (fun f : Fin k → α => f i) (encFinFun k encA) encA := by
  have hget : ComputableInPolyTime (fun l : List α => l.getD i.val d) (encList encA) encA :=
    ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.id' (encIn := encList encA))
      (ComputableInPolyTime.const i.val) d
  exact (hget.comp (ComputableInPolyTime.of_eq (f := List.ofFn) fun _ => rfl)).of_enc_eq fun f => by
    congr 1; simp [List.getD_eq_getElem?_getD, i.isLt]

lemma encFinFun_ofFn_polytime {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {k : ℕ}
    {f : α → Fin k → β} (hf : ∀ i : Fin k, ComputableInPolyTime (fun x => f x i) encIn encB) :
    ComputableInPolyTime f encIn (encFinFun k encB) := by
  suffices h : ∀ (l : List (Fin k)),
      ComputableInPolyTime (fun x => l.map (f x)) encIn (encList encB) by
    have hfin := h (List.finRange k)
    refine hfin.of_enc_eq fun x => ?_
    change encList encB (List.ofFn (f x)) = encList encB ((List.finRange k).map (f x))
    rw [List.ofFn_eq_map]
  intro l
  induction l with
  | nil => exact ComputableInPolyTime.const []
  | cons i l ih =>
    exact (ComputableInPolyTime.cons encB).comp ((hf i).prod ih)

lemma encFinMat_apply_polytime {r c : ℕ} {α : Type} (encA : α ↪ List Bool) (i : Fin r) (j : Fin c) (d : α) :
    ComputableInPolyTime (fun A : Matrix (Fin r) (Fin c) α => A i j) (encFinMat r c encA) encA :=
  (encFinFun_apply_polytime encA j d).comp
    (encFinFun_apply_polytime (encFinFun c encA) i (fun _ => d))

lemma encFinMat_of_polytime {α β : Type} {encIn : α ↪ List Bool} {encB : β ↪ List Bool} {r c : ℕ}
    {A : α → Matrix (Fin r) (Fin c) β}
    (hA : ∀ i : Fin r, ∀ j : Fin c, ComputableInPolyTime (fun x => A x i j) encIn encB) :
    ComputableInPolyTime A encIn (encFinMat r c encB) :=
  encFinFun_ofFn_polytime fun i => encFinFun_ofFn_polytime fun j => hA i j

lemma finSum_rat_polytime {α : Type} {enc : α ↪ List Bool} {k : ℕ} {f : Fin k → α → ℚ}
    (hf : ∀ i, ComputableInPolyTime (f i) enc encRat) :
    ComputableInPolyTime (fun x => ∑ i : Fin k, f i x) enc encRat := by
  suffices h : ∀ s : Finset (Fin k), ComputableInPolyTime (fun x => ∑ i ∈ s, f i x) enc encRat from
    h Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using ComputableInPolyTime.const (0 : ℚ)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using ComputableInPolyTime.rat_add' (hf i) ih

lemma finSum_gaussianInt_polytime {α : Type} {enc : α ↪ List Bool} {k : ℕ} {f : Fin k → α → GaussianInt}
    (hf : ∀ i, ComputableInPolyTime (f i) enc encGaussianInt) :
    ComputableInPolyTime (fun x => ∑ i : Fin k, f i x) enc encGaussianInt := by
  suffices h : ∀ s : Finset (Fin k),
      ComputableInPolyTime (fun x => ∑ i ∈ s, f i x) enc encGaussianInt from h Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using ComputableInPolyTime.const (0 : GaussianInt)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using gaussianInt_add' (hf i) ih

lemma finSum_gaussianRat_polytime {α : Type} {enc : α ↪ List Bool} {k : ℕ} {f : Fin k → α → GaussianRat}
    (hf : ∀ i, ComputableInPolyTime (f i) enc encGaussianRat) :
    ComputableInPolyTime (fun x => ∑ i : Fin k, f i x) enc encGaussianRat := by
  suffices h : ∀ s : Finset (Fin k),
      ComputableInPolyTime (fun x => ∑ i ∈ s, f i x) enc encGaussianRat from h Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using ComputableInPolyTime.const (0 : GaussianRat)
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using gaussianRat_add' (hf i) ih

/-! ## Section 2: `coreBisectionIndex` and `coreGroundDyadic` -/

private def coreBisectStep (st : ℕ × ℤ) : ℕ × ℤ :=
  let mid := 2 * st.2 + 1
  (st.1 + 1, if coreScaledCubic mid ((2 : ℤ) ^ (st.1 + 1)) ≤ 0 then mid else mid - 1)

private lemma coreBisectStep_iterate (p : ℕ) :
    coreBisectStep^[p] (0, -5) = (p, coreBisectionIndex p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

private lemma coreBisectStep_polytime :
    ComputableInPolyTime coreBisectStep (encPair encUnary encIntBin) (encPair encUnary encIntBin) := by
  let E := encPair encUnary encIntBin
  have ht := ComputableInPolyTime.fst encUnary encIntBin
  have hk := ComputableInPolyTime.snd encUnary encIntBin
  have ht1 : ComputableInPolyTime (fun st : ℕ × ℤ => st.1 + 1) E encUnary := by fun_prop
  have hd : ComputableInPolyTime (fun st : ℕ × ℤ => ((2 : ℤ) ^ (st.1 + 1))) E encIntBin :=
    (ComputableInPolyTime.intBin_natCast.comp
      (ComputableInPolyTime.binary_two_pow.comp ht1)).of_enc_eq fun st =>
        congrArg encIntBin (by push_cast; rfl)
  have hmid : ComputableInPolyTime (fun st : ℕ × ℤ => 2 * st.2 + 1) E encIntBin :=
    ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (2 : ℤ)) hk)
      (ComputableInPolyTime.const (1 : ℤ))
  have hmid2 := ComputableInPolyTime.intBin_mul' hmid hmid
  have hmid3 := ComputableInPolyTime.intBin_mul' hmid2 hmid
  have hd2 := ComputableInPolyTime.intBin_mul' hd hd
  have hd3 := ComputableInPolyTime.intBin_mul' hd2 hd
  have hcub : ComputableInPolyTime (fun st : ℕ × ℤ => coreScaledCubic (2 * st.2 + 1) ((2 : ℤ) ^ (st.1 + 1)))
      E encIntBin := by
    have t1 := hmid3
    have t2 := ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (2 : ℤ)) hmid2) hd
    have t3 := ComputableInPolyTime.intBin_mul'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (20 : ℤ)) hmid) hd2
    have t4 := ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (24 : ℤ)) hd3
    exact (ComputableInPolyTime.intBin_add'
      (ComputableInPolyTime.intBin_sub' (ComputableInPolyTime.intBin_sub' t1 t2) t3) t4).of_enc_eq
      fun st => congrArg encIntBin (by unfold coreScaledCubic; ring)
  have hcond := ComputableInPolyTime.intBin_le' hcub (ComputableInPolyTime.const (0 : ℤ))
  have hnext : ComputableInPolyTime
      (fun st : ℕ × ℤ => if coreScaledCubic (2 * st.2 + 1) (2 ^ (st.1 + 1)) ≤ 0 then 2 * st.2 + 1 else 2 * st.2)
      E encIntBin :=
    (ComputableInPolyTime.ite' hcond hmid
      (ComputableInPolyTime.intBin_sub' hmid (ComputableInPolyTime.const (1 : ℤ)))).of_enc_eq
      fun st => congrArg encIntBin (by
        by_cases h : coreScaledCubic (2 * st.2 + 1) (2 ^ (st.1 + 1)) ≤ 0 <;> simp [h])
  exact (ht1.prod hnext).of_enc_eq fun st => congrArg (encPair encUnary encIntBin) (by
    unfold coreBisectStep
    by_cases h : coreScaledCubic (2 * st.2 + 1) (2 ^ (st.1 + 1)) ≤ 0 <;> simp [h])

private lemma coreBisectionIndex_natAbs_le (i : ℕ) : (coreBisectionIndex i).natAbs ≤ 5 * 2 ^ i := by
  have hbr := coreBisectionIndex_bracket i
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ i := by positivity
  have hlo : (-5 : ℝ) * (2 : ℝ) ^ i ≤ (coreBisectionIndex i : ℝ) := by
    have := (le_div_iff₀ hpow_pos).mp hbr.1; linarith
  have hhi : (coreBisectionIndex i : ℝ) ≤ 0 := by
    have h1 : (coreBisectionIndex i : ℝ) / (2 : ℝ) ^ i ≤ -4 := hbr.2.1.trans (hbr.2.2.1.trans hbr.2.2.2)
    have := (div_le_iff₀ hpow_pos).mp h1; linarith
  have hR : ((coreBisectionIndex i).natAbs : ℝ) ≤ (5 * 2 ^ i : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat, ← Int.cast_natCast,
      Int.natCast_natAbs, Int.cast_abs]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  exact_mod_cast hR

theorem coreBisectionIndex_polytime :
    ComputableInPolyTime coreBisectionIndex encUnary encIntBin := by
  have hiter : ComputableInPolyTime (fun p : ℕ => coreBisectStep^[p] (0, -5))
      encUnary (encPair encUnary encIntBin) := by
    refine ComputableInPolyTime.iterate
      (ComputableInPolyTime.id' (encIn := encUnary))
      (ComputableInPolyTime.const (0, (-5 : ℤ)))
      coreBisectStep_polytime
      (bound := fun p => 3 * p + 20)
      (by
        refine PolyBounded.of_forall_le 20 1 fun p => ?_
        simp only [encUnary_apply, List.length_replicate, pow_one]; omega)
      ?_
    intro p i hi
    rw [coreBisectStep_iterate i, length_encPair, encUnary_apply, List.length_replicate, length_encIntBin]
    have habs := coreBisectionIndex_natAbs_le i
    have hsize : (coreBisectionIndex i).natAbs.size ≤ i + 3 :=
      Nat.size_le.mpr (habs.trans_lt (by rw [pow_add]; norm_num; have := Nat.two_pow_pos i; omega))
    dsimp only
    omega
  exact ((ComputableInPolyTime.snd encUnary encIntBin).comp hiter).of_enc_eq fun p =>
    congrArg encIntBin (by rw [Function.comp_apply, coreBisectStep_iterate])

theorem coreGroundDyadic_polytime :
    ComputableInPolyTime coreGroundDyadic encUnary encRat :=
  ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_intCast.comp coreBisectionIndex_polytime)
    (ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const (2 : ℚ))
      (ComputableInPolyTime.id' (encIn := encUnary)))

/-! ## Section 3: `responseProjectedCalibrationApprox` and `responseRationalCoreBasis` -/

/-- Integer-scaled core filter matrix: `512 * 2^bits • responseRationalCoreFilter (coreGroundDyadic bits)`. -/
private def coreFilterIntMat (bits : ℕ) : Matrix (Fin 8) (Fin 8) GaussianInt :=
  let d : ℤ := (2 : ℤ) ^ bits
  let e : ℤ := coreBisectionIndex bits
  ((512 * d + e : ℤ) : GaussianInt) • (1 : Matrix (Fin 8) (Fin 8) GaussianInt) -
    (d : GaussianInt) • responseCoreMatrixNum

private lemma coreFilterIntMat_exact (bits : ℕ) :
    (coreFilterIntMat bits).map (gaussianRatScale (1 / (512 * (2 : ℚ) ^ bits)) ∘ gaussianIntRat) =
      responseRationalCoreFilter (coreGroundDyadic bits) := by
  ext i j : 1
  simp only [coreFilterIntMat, responseRationalCoreFilter, coreGroundDyadic, Matrix.map_apply,
    Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Function.comp_apply, smul_eq_mul]
  have hd : ((2 : ℚ) ^ bits) ≠ 0 := by positivity
  have h1re : (((2 : ℤ) ^ bits : ℤ) : GaussianInt).re = (2 : ℤ) ^ bits := rfl
  have h1im : (((2 : ℤ) ^ bits : ℤ) : GaussianInt).im = 0 := rfl
  have h2re : (((512 * (2 : ℤ) ^ bits + coreBisectionIndex bits : ℤ) : GaussianInt)).re =
      512 * (2 : ℤ) ^ bits + coreBisectionIndex bits := rfl
  have h2im : (((512 * (2 : ℤ) ^ bits + coreBisectionIndex bits : ℤ) : GaussianInt)).im = 0 := rfl
  have hq1re : (1 : GaussianRat).re = 1 := rfl
  have hq1im : (1 : GaussianRat).im = 0 := rfl
  by_cases hij : i = j
  · subst hij
    ext <;> simp only [↓reduceIte, mul_one, gaussianRatScale, gaussianIntRat,
      QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      hq1re, hq1im, gi_sub_re, gi_sub_im, gi_mul_re, gi_mul_im, h1re, h1im, h2re, h2im] <;>
      push_cast <;> field_simp [hd] <;> ring
  · ext <;> simp only [hij, ↓reduceIte, mul_zero, zero_sub, gaussianRatScale, gaussianIntRat,
      QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      hq1re, hq1im, gi_neg_re, gi_neg_im, gi_mul_re, gi_mul_im, h1re, h1im] <;>
      push_cast <;> field_simp [hd] <;> ring

private def intMatMul88_82 (M : Matrix (Fin 8) (Fin 8) GaussianInt)
    (X : Matrix (Fin 8) (Fin 2) GaussianInt) : Matrix (Fin 8) (Fin 2) GaussianInt :=
  M * X

private lemma intMatMul88_82_iterate (bits k : ℕ) :
    ((intMatMul88_82 (coreFilterIntMat bits))^[k] responseCalibrationBasisNum).map
      (gaussianRatScale (1 / ((512 * (2 : ℚ) ^ bits) ^ k * (2 : ℚ) ^ 256)) ∘ gaussianIntRat) =
    responseProjectedCalibrationDyadic bits k := by
  rw [responseProjectedCalibrationDyadic, eagerMatrixPowerAction_exact, eagerFiniteMatrix_eq]
  induction k with
  | zero =>
    simp [responseRationalSeed, Function.iterate_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    conv_rhs => rw [pow_succ', Matrix.mul_assoc, ← ih, ← coreFilterIntMat_exact bits]
    ext i j : 1
    simp only [intMatMul88_82, Matrix.map_apply, Matrix.mul_apply, Function.comp_apply]
    have hmul : ∀ (r s : ℚ) (a b : GaussianInt),
        gaussianRatScale r (gaussianIntRat a) * gaussianRatScale s (gaussianIntRat b) =
        gaussianRatScale (r * s) (gaussianIntRat (a * b)) := fun r s a b => by
      ext <;> simp [gaussianRatScale, gaussianIntRat, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
        gi_mul_re, gi_mul_im] <;> ring
    have hsum : ∀ (r : ℚ) (f : Fin 8 → GaussianInt),
        (∑ l : Fin 8, gaussianRatScale r (gaussianIntRat (f l))) =
        gaussianRatScale r (gaussianIntRat (∑ l : Fin 8, f l)) := fun r f => by
      have hre : ∀ s : Finset (Fin 8), (∑ l ∈ s, f l).re = ∑ l ∈ s, (f l).re := by
        intro s; classical induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gi_add_re, ih]
      have him : ∀ s : Finset (Fin 8), (∑ l ∈ s, f l).im = ∑ l ∈ s, (f l).im := by
        intro s; classical induction s using Finset.induction_on with
        | empty => rfl
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gi_add_im, ih]
      ext
      · change (∑ l : Fin 8, r * ((f l).re : ℚ)) = r * (((∑ l : Fin 8, f l).re : ℤ) : ℚ)
        rw [hre, Int.cast_sum, Finset.mul_sum]
      · change (∑ l : Fin 8, r * ((f l).im : ℚ)) = r * (((∑ l : Fin 8, f l).im : ℤ) : ℚ)
        rw [him, Int.cast_sum, Finset.mul_sum]
    simp_rw [hmul]
    rw [hsum]
    congr 1
    rw [pow_succ']
    ring

private lemma gaussianInt_l1_mul_le (a b : GaussianInt) :
    (a * b).re.natAbs + (a * b).im.natAbs ≤ (a.re.natAbs + a.im.natAbs) * (b.re.natAbs + b.im.natAbs) := by
  have h1 : (a * b).re.natAbs ≤ a.re.natAbs * b.re.natAbs + a.im.natAbs * b.im.natAbs := by
    change (a.re * b.re + (-1) * a.im * b.im).natAbs ≤ _
    exact (Int.natAbs_add_le _ _).trans (by simp [Int.natAbs_mul])
  have h2 : (a * b).im.natAbs ≤ a.re.natAbs * b.im.natAbs + a.im.natAbs * b.re.natAbs := by
    change (a.re * b.im + a.im * b.re).natAbs ≤ _
    exact (Int.natAbs_add_le _ _).trans (by simp [Int.natAbs_mul])
  nlinarith

private lemma gaussianInt_l1_sum_le {ι : Type*} [Fintype ι] (f : ι → GaussianInt) :
    (∑ i, f i).re.natAbs + (∑ i, f i).im.natAbs ≤ ∑ i, ((f i).re.natAbs + (f i).im.natAbs) := by
  classical
  have hsum_re : ∀ s : Finset ι, (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re := by
    intro s; induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gi_add_re, ih]
  have hsum_im : ∀ s : Finset ι, (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im := by
    intro s; induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, gi_add_im, ih]
  have hre : (∑ i, f i).re.natAbs ≤ ∑ i, (f i).re.natAbs := by
    rw [hsum_re]
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  have him : (∑ i, f i).im.natAbs ≤ ∑ i, (f i).im.natAbs := by
    rw [hsum_im]
    induction (Finset.univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
  rw [Finset.sum_add_distrib]
  omega

private lemma coreFilterIntMat_entry_bound (bits : ℕ) (i j : Fin 8) :
    (coreFilterIntMat bits i j).re.natAbs + (coreFilterIntMat bits i j).im.natAbs ≤ 2 ^ (bits + 12) := by
  have hcore : (responseCoreMatrixNum i j).re.natAbs + (responseCoreMatrixNum i j).im.natAbs ≤ 32 := by
    revert i j; decide +kernel
  have habs_e := coreBisectionIndex_natAbs_le bits
  simp only [coreFilterIntMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have h1 : (((512 * (2 : ℤ) ^ bits + coreBisectionIndex bits : ℤ) : GaussianInt) *
      (if i = j then 1 else 0)).re.natAbs +
      (((512 * (2 : ℤ) ^ bits + coreBisectionIndex bits : ℤ) : GaussianInt) *
      (if i = j then 1 else 0)).im.natAbs ≤ 517 * 2 ^ bits := by
    by_cases hij : i = j
    · simp only [hij, ↓reduceIte, mul_one, gi_intCast_re, gi_intCast_im, Int.natAbs_zero, add_zero]
      have hadd := Int.natAbs_add_le (512 * (2 : ℤ) ^ bits) (coreBisectionIndex bits)
      have h512 : (512 * (2 : ℤ) ^ bits).natAbs = 512 * 2 ^ bits := by
        rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
      omega
    · simp [hij]
  have h2 : ((((2 : ℤ) ^ bits : ℤ) : GaussianInt) * responseCoreMatrixNum i j).re.natAbs +
      ((((2 : ℤ) ^ bits : ℤ) : GaussianInt) * responseCoreMatrixNum i j).im.natAbs ≤ 32 * 2 ^ bits := by
    have hmul := gaussianInt_l1_mul_le ((((2 : ℤ) ^ bits : ℤ) : GaussianInt)) (responseCoreMatrixNum i j)
    have h2b : ((((2 : ℤ) ^ bits : ℤ) : GaussianInt).re.natAbs +
        (((2 : ℤ) ^ bits : ℤ) : GaussianInt).im.natAbs) = 2 ^ bits := by
      rw [gi_intCast_re, gi_intCast_im, Int.natAbs_pow, Int.natAbs_zero, add_zero]; rfl
    rw [h2b] at hmul
    exact hmul.trans ((Nat.mul_le_mul_left _ hcore).trans_eq (by ring))
  refine (gi_l1_sub _ _).trans ?_
  have hpow : 2 ^ (bits + 12) = 4096 * 2 ^ bits := by rw [pow_add]; ring
  omega

private lemma calibrationSeed_bound (i : Fin 8) (j : Fin 2) :
    (responseCalibrationBasisNum i j).re.natAbs + (responseCalibrationBasisNum i j).im.natAbs ≤ 2 ^ 260 := by
  revert i j; decide +kernel

theorem responseProjectedCalibrationApprox_polytime :
    ComputableInPolyTime responseProjectedCalibrationApprox encUnary (encFinMat 8 2 encGaussianRat) := by
  -- Parameter: `coreFilterIntMat (p + 256 * (p + 1) + 2)`
  have hbits : ComputableInPolyTime (fun p : ℕ => p + 256 * (p + 1) + 2) encUnary encUnary := by fun_prop
  have hk : ComputableInPolyTime (fun p : ℕ => 256 * (p + 1)) encUnary encUnary := by fun_prop
  have hpar : ComputableInPolyTime (fun p : ℕ => coreFilterIntMat (p + 256 * (p + 1) + 2))
      encUnary (encFinMat 8 8 encGaussianInt) := by
    have hcf : ComputableInPolyTime coreFilterIntMat encUnary (encFinMat 8 8 encGaussianInt) := by
      apply encFinMat_of_polytime
      intro i j
      have hd : ComputableInPolyTime (fun b : ℕ => ((2 : ℤ) ^ b)) encUnary encIntBin :=
        (ComputableInPolyTime.intBin_natCast.comp
          (ComputableInPolyTime.binary_two_pow.comp (ComputableInPolyTime.id' (encIn := encUnary)))).of_enc_eq
          fun b => congrArg encIntBin (by push_cast; rfl)
      have he := coreBisectionIndex_polytime
      have hdiag : ComputableInPolyTime (fun b : ℕ =>
          (((512 * (2 : ℤ) ^ b + coreBisectionIndex b : ℤ) : GaussianInt) *
            ((1 : Matrix (Fin 8) (Fin 8) GaussianInt) i j))) encUnary encGaussianInt :=
        gaussianInt_mul'
          (gaussianInt_intCast_polytime.comp (ComputableInPolyTime.intBin_add'
            (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (512 : ℤ)) hd) he))
          (ComputableInPolyTime.const ((1 : Matrix (Fin 8) (Fin 8) GaussianInt) i j))
      have hoff : ComputableInPolyTime (fun b : ℕ =>
          ((((2 : ℤ) ^ b : ℤ) : GaussianInt) * responseCoreMatrixNum i j)) encUnary encGaussianInt :=
        gaussianInt_mul' (gaussianInt_intCast_polytime.comp hd)
          (ComputableInPolyTime.const (responseCoreMatrixNum i j))
      exact (gaussianInt_sub' hdiag hoff).of_enc_eq fun b => congrArg encGaussianInt (by
        simp [coreFilterIntMat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul])
    exact hcf.comp hbits
  have hstep : ComputableInPolyTime
      (fun q : Matrix (Fin 8) (Fin 8) GaussianInt × Matrix (Fin 8) (Fin 2) GaussianInt =>
        intMatMul88_82 q.1 q.2)
      (encPair (encFinMat 8 8 encGaussianInt) (encFinMat 8 2 encGaussianInt))
      (encFinMat 8 2 encGaussianInt) := by
    apply encFinMat_of_polytime
    intro i j
    unfold intMatMul88_82
    simp only [Matrix.mul_apply]
    refine finSum_gaussianInt_polytime fun l => gaussianInt_mul'
      ((encFinMat_apply_polytime encGaussianInt i l 0).comp (ComputableInPolyTime.fst _ _))
      ((encFinMat_apply_polytime encGaussianInt l j 0).comp (ComputableInPolyTime.snd _ _))
  have hiter : ComputableInPolyTime
      (fun p : ℕ => (intMatMul88_82 (coreFilterIntMat (p + 256 * (p + 1) + 2)))^[256 * (p + 1)]
        responseCalibrationBasisNum)
      encUnary (encFinMat 8 2 encGaussianInt) := by
    refine ComputableInPolyTime.iterateWith hpar hk
      (ComputableInPolyTime.const responseCalibrationBasisNum) hstep
      (bound := fun p => 256 * (256 * (p + 1) * (p + 256 * (p + 1) + 17) + 270) + 500)
      (by
        refine PolyBounded.of_forall_le 100000000 2 fun p => ?_
        simp only [encUnary_apply, List.length_replicate]
        nlinarith)
      ?_
    intro p t ht
    set bits := p + 256 * (p + 1) + 2
    have hbound_t : ∀ s : ℕ, ∀ i j,
        (((intMatMul88_82 (coreFilterIntMat bits))^[s] responseCalibrationBasisNum) i j).re.natAbs +
        (((intMatMul88_82 (coreFilterIntMat bits))^[s] responseCalibrationBasisNum) i j).im.natAbs ≤
        2 ^ (s * (bits + 15) + 260) := by
      intro s
      induction s with
      | zero => intro i j; simpa using calibrationSeed_bound i j
      | succ s ih =>
        intro i j
        rw [Function.iterate_succ_apply']
        simp only [intMatMul88_82, Matrix.mul_apply]
        refine (gaussianInt_l1_sum_le _).trans ?_
        have hterm (l : Fin 8) :
            ((coreFilterIntMat bits i l * ((intMatMul88_82 (coreFilterIntMat bits))^[s]
              responseCalibrationBasisNum) l j).re.natAbs +
             (coreFilterIntMat bits i l * ((intMatMul88_82 (coreFilterIntMat bits))^[s]
              responseCalibrationBasisNum) l j).im.natAbs) ≤
            2 ^ (bits + 12) * 2 ^ (s * (bits + 15) + 260) :=
          (gaussianInt_l1_mul_le _ _).trans (Nat.mul_le_mul (coreFilterIntMat_entry_bound bits i l) (ih l j))
        refine (Finset.sum_le_sum fun l _ => hterm l).trans ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact le_of_eq (by
          calc 8 * (2 ^ (bits + 12) * 2 ^ (s * (bits + 15) + 260))
              = 2 ^ 3 * 2 ^ (bits + 12) * 2 ^ (s * (bits + 15) + 260) := by ring
            _ = 2 ^ ((s + 1) * (bits + 15) + 260) := by
                rw [← pow_add, ← pow_add]; congr 1; ring)
    refine (length_encFinMat_le encGaussianInt _ (M := 3 * (t * (bits + 15) + 261) + 5) ?_).trans ?_
    · intro i j
      have h1 := hbound_t t i j
      have hre : (((intMatMul88_82 (coreFilterIntMat bits))^[t] responseCalibrationBasisNum) i j).re.natAbs.size ≤
          t * (bits + 15) + 261 :=
        Nat.size_le.mpr (by
          have hpos := Nat.two_pow_pos (t * (bits + 15) + 260)
          rw [pow_succ]; omega)
      have him : (((intMatMul88_82 (coreFilterIntMat bits))^[t] responseCalibrationBasisNum) i j).im.natAbs.size ≤
          t * (bits + 15) + 261 :=
        Nat.size_le.mpr (by
          have hpos := Nat.two_pow_pos (t * (bits + 15) + 260)
          rw [pow_succ]; omega)
      change (encPair encIntBin encIntBin (_, _)).length ≤ _
      rw [length_encPair, length_encIntBin, length_encIntBin]
      dsimp only
      omega
    · have hle : t * (bits + 15) ≤ 256 * (p + 1) * (p + 256 * (p + 1) + 17) :=
        Nat.mul_le_mul ht (by dsimp [bits]; omega)
      omega
  -- Scale by `1 / ((512 * 2^bits)^k * 2^256)`
  have hscale : ComputableInPolyTime
      (fun p : ℕ => (1 : ℚ) / ((512 * (2 : ℚ) ^ (p + 256 * (p + 1) + 2)) ^ (256 * (p + 1)) * (2 : ℚ) ^ 256))
      encUnary encRat := by
    have h2b := ComputableInPolyTime.rat_pow' (ComputableInPolyTime.const (2 : ℚ)) hbits
    have hbase := ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (512 : ℚ)) h2b
    have hpow := ComputableInPolyTime.rat_pow' hbase hk
    exact ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (1 : ℚ))
      (ComputableInPolyTime.rat_mul' hpow (ComputableInPolyTime.const ((2 : ℚ) ^ 256)))
  have hfinal : ComputableInPolyTime
      (fun p : ℕ => ((intMatMul88_82 (coreFilterIntMat (p + 256 * (p + 1) + 2)))^[256 * (p + 1)]
        responseCalibrationBasisNum).map
        (gaussianRatScale (1 / ((512 * (2 : ℚ) ^ (p + 256 * (p + 1) + 2)) ^ (256 * (p + 1)) * (2 : ℚ) ^ 256)) ∘
          gaussianIntRat))
      encUnary (encFinMat 8 2 encGaussianRat) := by
    apply encFinMat_of_polytime
    intro i j
    exact gaussianRatScale' hscale
      (gaussianIntRat_polytime.comp ((encFinMat_apply_polytime encGaussianInt i j 0).comp hiter))
  exact hfinal.of_enc_eq fun p => congrArg (encFinMat 8 2 encGaussianRat) (intMatMul88_82_iterate _ _).symm

/-! ### Newton iteration `eagerGramInverseSqrtNewton` for `2 × 2` `GaussianRat` matrices -/

private def gramNewtonStep (G Y : Matrix (Fin 2) (Fin 2) GaussianRat) : Matrix (Fin 2) (Fin 2) GaussianRat :=
  ((2 : GaussianRat)⁻¹) • (Y * ((3 : GaussianRat) • 1 - G * Y ^ 2))

private lemma gramNewtonStep_iterate (G : Matrix (Fin 2) (Fin 2) GaussianRat) (k : ℕ) :
    (gramNewtonStep G)^[k] 1 = eagerGramInverseSqrtNewton G k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [eagerGramInverseSqrtNewton, gramNewtonStep, eagerFiniteMatrix_eq]

private def grMaxLen (z : GaussianRat) : ℕ :=
  max (encRat z.re).length (encRat z.im).length

private lemma grMaxLen_add (a b : GaussianRat) :
    grMaxLen (a + b) ≤ 3 * (grMaxLen a + grMaxLen b) := by
  unfold grMaxLen
  have h1 := length_encRat_add_le a.re b.re
  have h2 := length_encRat_add_le a.im b.im
  simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]
  omega

private lemma grMaxLen_sub (a b : GaussianRat) :
    grMaxLen (a - b) ≤ 3 * (grMaxLen a + grMaxLen b) := by
  unfold grMaxLen
  have h1 := length_encRat_sub_le a.re b.re
  have h2 := length_encRat_sub_le a.im b.im
  simp only [QuadraticAlgebra.re_sub, QuadraticAlgebra.im_sub]
  omega

private lemma grMaxLen_mul (a b : GaussianRat) :
    grMaxLen (a * b) ≤ 6 * (grMaxLen a + grMaxLen b) := by
  unfold grMaxLen
  have hre : (a * b).re = a.re * b.re - a.im * b.im := by
    simp [QuadraticAlgebra.re_mul]; ring
  have him : (a * b).im = a.re * b.im + a.im * b.re := by
    simp [QuadraticAlgebra.im_mul]
  have h1 : (encRat (a.re * b.re - a.im * b.im)).length ≤
      6 * (max (encRat a.re).length (encRat a.im).length + max (encRat b.re).length (encRat b.im).length) := by
    have := length_encRat_sub_le (a.re * b.re) (a.im * b.im)
    have := length_encRat_mul_le a.re b.re
    have := length_encRat_mul_le a.im b.im
    omega
  have h2 : (encRat (a.re * b.im + a.im * b.re)).length ≤
      6 * (max (encRat a.re).length (encRat a.im).length + max (encRat b.re).length (encRat b.im).length) := by
    have := length_encRat_add_le (a.re * b.im) (a.im * b.re)
    have := length_encRat_mul_le a.re b.im
    have := length_encRat_mul_le a.im b.re
    omega
  rw [hre, him]
  exact max_le h1 h2

private def mat2MaxLen (A : Matrix (Fin 2) (Fin 2) GaussianRat) : ℕ :=
  max (max (grMaxLen (A 0 0)) (grMaxLen (A 0 1)))
      (max (grMaxLen (A 1 0)) (grMaxLen (A 1 1)))

private lemma grMaxLen_le_mat2MaxLen (A : Matrix (Fin 2) (Fin 2) GaussianRat) (i j : Fin 2) :
    grMaxLen (A i j) ≤ mat2MaxLen A := by
  unfold mat2MaxLen
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> omega

private lemma mat2MaxLen_mul (A B : Matrix (Fin 2) (Fin 2) GaussianRat) :
    mat2MaxLen (A * B) ≤ 36 * (mat2MaxLen A + mat2MaxLen B) := by
  have h (i j : Fin 2) : grMaxLen ((A * B) i j) ≤ 36 * (mat2MaxLen A + mat2MaxLen B) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    have h0 := grMaxLen_mul (A i 0) (B 0 j)
    have h1 := grMaxLen_mul (A i 1) (B 1 j)
    have ha0 := grMaxLen_le_mat2MaxLen A i 0
    have ha1 := grMaxLen_le_mat2MaxLen A i 1
    have hb0 := grMaxLen_le_mat2MaxLen B 0 j
    have hb1 := grMaxLen_le_mat2MaxLen B 1 j
    have hsum := grMaxLen_add (A i 0 * B 0 j) (A i 1 * B 1 j)
    omega
  unfold mat2MaxLen
  exact max_le (max_le (h 0 0) (h 0 1)) (max_le (h 1 0) (h 1 1))

private lemma gramNewtonStep_len (G Y : Matrix (Fin 2) (Fin 2) GaussianRat) :
    mat2MaxLen (gramNewtonStep G Y) ≤ 2 ^ 22 * (mat2MaxLen Y + mat2MaxLen G + 1) := by
  have hY2 : mat2MaxLen (Y ^ 2) ≤ 72 * mat2MaxLen Y := by
    rw [pow_two]; have := mat2MaxLen_mul Y Y; omega
  have hGY2 : mat2MaxLen (G * Y ^ 2) ≤ 36 * (mat2MaxLen G + 72 * mat2MaxLen Y) := by
    have := mat2MaxLen_mul G (Y ^ 2); omega
  let M3 : Matrix (Fin 2) (Fin 2) GaussianRat := (3 : GaussianRat) • (1 : Matrix (Fin 2) (Fin 2) GaussianRat)
  have h3I : mat2MaxLen M3 ≤ 10 := by
    have h3 : grMaxLen (3 : GaussianRat) ≤ 10 := by
      unfold grMaxLen; rw [length_encRat, length_encRat]; decide
    have h0 : grMaxLen (0 : GaussianRat) ≤ 10 := by
      unfold grMaxLen; rw [length_encRat, length_encRat]; decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    unfold mat2MaxLen M3
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, ↓reduceIte, h01, h10, mul_one, mul_zero]
    exact max_le (max_le h3 h0) (max_le h0 h3)
  have hdiff : mat2MaxLen (M3 - G * Y ^ 2) ≤
      3 * (10 + 36 * (mat2MaxLen G + 72 * mat2MaxLen Y)) := by
    have h (i j : Fin 2) : grMaxLen ((M3 - G * Y ^ 2) i j) ≤
        3 * (10 + 36 * (mat2MaxLen G + 72 * mat2MaxLen Y)) := by
      simp only [Matrix.sub_apply]
      have h1 := grMaxLen_sub (M3 i j) ((G * Y ^ 2) i j)
      have h2 := grMaxLen_le_mat2MaxLen M3 i j
      have h3 := grMaxLen_le_mat2MaxLen (G * Y ^ 2) i j
      omega
    unfold mat2MaxLen
    exact max_le (max_le (h 0 0) (h 0 1)) (max_le (h 1 0) (h 1 1))
  have hprod : mat2MaxLen (Y * (M3 - G * Y ^ 2)) ≤
      36 * (mat2MaxLen Y + 3 * (10 + 36 * (mat2MaxLen G + 72 * mat2MaxLen Y))) := by
    have := mat2MaxLen_mul Y (M3 - G * Y ^ 2); omega
  have hhalf : grMaxLen ((2 : GaussianRat)⁻¹) ≤ 10 := by
    have heq : ((2 : GaussianRat)⁻¹) = ⟨(2 : ℚ)⁻¹, 0⟩ := by
      apply inv_eq_of_mul_eq_one_right
      ext <;> simp
    rw [heq]; unfold grMaxLen
    have hnum : ((2 : ℚ)⁻¹).num = 1 := by norm_num
    have hden : ((2 : ℚ)⁻¹).den = 2 := by norm_num
    have hre : (encRat ((2 : ℚ)⁻¹)).length ≤ 10 := by rw [length_encRat, hnum, hden]; decide
    have him : (encRat (0 : ℚ)).length ≤ 10 := by rw [length_encRat]; decide
    exact max_le hre him
  have hfin (i j : Fin 2) : grMaxLen (gramNewtonStep G Y i j) ≤
      2 ^ 22 * (mat2MaxLen Y + mat2MaxLen G + 1) := by
    change grMaxLen (((2 : GaussianRat)⁻¹) * (Y * (M3 - G * Y ^ 2)) i j) ≤ _
    have h1 := grMaxLen_mul ((2 : GaussianRat)⁻¹) ((Y * (M3 - G * Y ^ 2)) i j)
    have h2 := grMaxLen_le_mat2MaxLen (Y * (M3 - G * Y ^ 2)) i j
    omega
  unfold mat2MaxLen
  exact max_le (max_le (hfin 0 0) (hfin 0 1)) (max_le (hfin 1 0) (hfin 1 1))

private lemma mat2MaxLen_le_enc (A : Matrix (Fin 2) (Fin 2) GaussianRat) :
    mat2MaxLen A ≤ (encFinMat 2 2 encGaussianRat A).length := by
  have h (i j : Fin 2) : grMaxLen (A i j) ≤ (encFinMat 2 2 encGaussianRat A).length := by
    have hrow : (encFinFun 2 encGaussianRat (A i)).length ≤ (encFinMat 2 2 encGaussianRat A).length := by
      have h1 := sum_length_le_length_encList (encFinFun 2 encGaussianRat) (List.ofFn A)
      have hmem : A i ∈ List.ofFn A := List.mem_ofFn.mpr ⟨i, rfl⟩
      have hle : (encFinFun 2 encGaussianRat (A i)).length ≤
          ((List.ofFn A).map fun r => (encFinFun 2 encGaussianRat r).length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hmem)
      exact hle.trans h1
    have hentry : (encGaussianRat (A i j)).length ≤ (encFinFun 2 encGaussianRat (A i)).length := by
      have h1 := sum_length_le_length_encList encGaussianRat (List.ofFn (A i))
      have hmem : A i j ∈ List.ofFn (A i) := List.mem_ofFn.mpr ⟨j, rfl⟩
      have hle : (encGaussianRat (A i j)).length ≤
          ((List.ofFn (A i)).map fun z => (encGaussianRat z).length).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hmem)
      exact hle.trans h1
    have hre : (encRat (A i j).re).length ≤ (encGaussianRat (A i j)).length :=
      length_le_encPair_left encRat encRat ((A i j).re, (A i j).im)
    have him : (encRat (A i j).im).length ≤ (encGaussianRat (A i j)).length :=
      length_le_encPair_right encRat encRat ((A i j).re, (A i j).im)
    unfold grMaxLen
    omega
  unfold mat2MaxLen
  have := h 0 0; have := h 0 1; have := h 1 0; have := h 1 1; omega

theorem responseRationalCoreBasis_polytime :
    ComputableInPolyTime responseRationalCoreBasis encUnary (encFinMat 8 2 encGaussianRat) := by
  have hk : ComputableInPolyTime (fun p : ℕ => (p + 4).log2 + 1) encUnary encUnary := by
    have hlog := nat_log2_binary_to_unary.comp
      (ComputableInPolyTime.unary_to_binary.comp (by fun_prop : ComputableInPolyTime (fun p : ℕ => p + 4) encUnary encUnary))
    fun_prop
  have hV : ComputableInPolyTime
      (fun p : ℕ => responseProjectedCalibrationApprox (p + 4 * ((p + 4).log2 + 1) + 10))
      encUnary (encFinMat 8 2 encGaussianRat) :=
    responseProjectedCalibrationApprox_polytime.comp (by fun_prop)
  have hG : ComputableInPolyTime
      (fun p : ℕ =>
        let V := responseProjectedCalibrationApprox (p + 4 * ((p + 4).log2 + 1) + 10)
        Vᴴ * V)
      encUnary (encFinMat 2 2 encGaussianRat) := by
    apply encFinMat_of_polytime
    intro i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine finSum_gaussianRat_polytime fun l => gaussianRat_mul'
      (gaussianRat_star_polytime.comp ((encFinMat_apply_polytime encGaussianRat l i 0).comp hV))
      ((encFinMat_apply_polytime encGaussianRat l j 0).comp hV)
  have hstep : ComputableInPolyTime
      (fun q : Matrix (Fin 2) (Fin 2) GaussianRat × Matrix (Fin 2) (Fin 2) GaussianRat =>
        gramNewtonStep q.1 q.2)
      (encPair (encFinMat 2 2 encGaussianRat) (encFinMat 2 2 encGaussianRat))
      (encFinMat 2 2 encGaussianRat) := by
    let E := encPair (encFinMat 2 2 encGaussianRat) (encFinMat 2 2 encGaussianRat)
    have h1 := ComputableInPolyTime.fst (encFinMat 2 2 encGaussianRat) (encFinMat 2 2 encGaussianRat)
    have h2 := ComputableInPolyTime.snd (encFinMat 2 2 encGaussianRat) (encFinMat 2 2 encGaussianRat)
    have hmul (A B : Matrix (Fin 2) (Fin 2) GaussianRat × Matrix (Fin 2) (Fin 2) GaussianRat →
        Matrix (Fin 2) (Fin 2) GaussianRat)
        (hA : ComputableInPolyTime A E (encFinMat 2 2 encGaussianRat))
        (hB : ComputableInPolyTime B E (encFinMat 2 2 encGaussianRat)) :
        ComputableInPolyTime (fun q => A q * B q) E (encFinMat 2 2 encGaussianRat) := by
      apply encFinMat_of_polytime; intro i j
      simp only [Matrix.mul_apply]
      exact finSum_gaussianRat_polytime fun l => gaussianRat_mul'
        ((encFinMat_apply_polytime encGaussianRat i l 0).comp hA)
        ((encFinMat_apply_polytime encGaussianRat l j 0).comp hB)
    have hY2 := hmul _ _ h2 h2
    have hGY2 := hmul _ _ h1 hY2
    have hdiff : ComputableInPolyTime (fun q : Matrix (Fin 2) (Fin 2) GaussianRat × Matrix (Fin 2) (Fin 2) GaussianRat =>
        (3 : GaussianRat) • (1 : Matrix (Fin 2) (Fin 2) GaussianRat) - q.1 * q.2 ^ 2)
        E (encFinMat 2 2 encGaussianRat) := by
      apply encFinMat_of_polytime; intro i j
      exact (gaussianRat_sub'
        (ComputableInPolyTime.const (((3 : GaussianRat) • (1 : Matrix (Fin 2) (Fin 2) GaussianRat)) i j))
        ((encFinMat_apply_polytime encGaussianRat i j 0).comp hGY2)).of_enc_eq fun q =>
          congrArg encGaussianRat (by simp [pow_two])
    have hprod := hmul _ _ h2 hdiff
    apply encFinMat_of_polytime; intro i j
    exact gaussianRat_mul' (ComputableInPolyTime.const ((2 : GaussianRat)⁻¹))
      ((encFinMat_apply_polytime encGaussianRat i j 0).comp hprod)
  obtain ⟨cG, dG, hG_poly⟩ := hG.polyBounded_length.exists_le
  have hnewton : ComputableInPolyTime
      (fun p : ℕ =>
        let V := responseProjectedCalibrationApprox (p + 4 * ((p + 4).log2 + 1) + 10)
        (gramNewtonStep (Vᴴ * V))^[(p + 4).log2 + 1] 1)
      encUnary (encFinMat 2 2 encGaussianRat) := by
    refine ComputableInPolyTime.iterateWith hG hk (ComputableInPolyTime.const 1) hstep
      (bound := fun p => 100 * (2 ^ 23 * (p + 4) ^ 23 * (cG * (p + 1) ^ dG + 20)) + 100)
      (by
        refine PolyBounded.of_forall_le (100 * 2 ^ 23 * (cG + 20) * 4 ^ 23 + 1000) (23 + dG) fun p => ?_
        simp only [encUnary_apply, List.length_replicate]
        have h4 : p + 4 ≤ 4 * (p + 1) := by omega
        have h4p : (p + 4) ^ 23 ≤ 4 ^ 23 * (p + 1) ^ 23 := by
          rw [← mul_pow]; exact Nat.pow_le_pow_left h4 23
        have h1p : 1 ≤ (p + 1) ^ dG := one_le_pow₀ (by omega)
        have h2p : 1 ≤ (p + 1) ^ 23 := one_le_pow₀ (by omega)
        have hcg : cG * (p + 1) ^ dG + 20 ≤ (cG + 20) * (p + 1) ^ dG := by nlinarith
        have hmul : (p + 4) ^ 23 * (cG * (p + 1) ^ dG + 20) ≤
            (4 ^ 23 * (p + 1) ^ 23) * ((cG + 20) * (p + 1) ^ dG) := Nat.mul_le_mul h4p hcg
        have hpow : (p + 1) ^ (23 + dG) = (p + 1) ^ 23 * (p + 1) ^ dG := pow_add _ _ _
        have hprod1 : 1 ≤ (p + 1) ^ (23 + dG) := by rw [hpow]; exact Nat.mul_pos h2p h1p
        calc 100 * (2 ^ 23 * (p + 4) ^ 23 * (cG * (p + 1) ^ dG + 20)) + 100
            = 100 * 2 ^ 23 * ((p + 4) ^ 23 * (cG * (p + 1) ^ dG + 20)) + 100 := by ring
          _ ≤ 100 * 2 ^ 23 * ((4 ^ 23 * (p + 1) ^ 23) * ((cG + 20) * (p + 1) ^ dG)) + 100 :=
              Nat.add_le_add_right (Nat.mul_le_mul_left _ hmul) _
          _ = 100 * 2 ^ 23 * (cG + 20) * 4 ^ 23 * (p + 1) ^ (23 + dG) + 100 := by rw [hpow]; ring
          _ ≤ (100 * 2 ^ 23 * (cG + 20) * 4 ^ 23 + 1000) * (p + 1) ^ (23 + dG) := by nlinarith)
      ?_
    intro p i hi
    set G := (responseProjectedCalibrationApprox (p + 4 * ((p + 4).log2 + 1) + 10))ᴴ *
      responseProjectedCalibrationApprox (p + 4 * ((p + 4).log2 + 1) + 10)
    have hG_len : mat2MaxLen G ≤ cG * (p + 1) ^ dG := by
      have h1 := mat2MaxLen_le_enc G
      have h2 := hG_poly p
      simpa only [encUnary_apply, List.length_replicate] using h1.trans h2
    have h1_len : mat2MaxLen (1 : Matrix (Fin 2) (Fin 2) GaussianRat) ≤ 10 := by
      have ha : grMaxLen (1 : GaussianRat) ≤ 10 := by
        unfold grMaxLen; rw [length_encRat, length_encRat]; decide
      have hb : grMaxLen (0 : GaussianRat) ≤ 10 := by
        unfold grMaxLen; rw [length_encRat, length_encRat]; decide
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      unfold mat2MaxLen
      simp only [Matrix.one_apply, ↓reduceIte, h01, h10]
      exact max_le (max_le ha hb) (max_le hb ha)
    have hrec : ∀ s : ℕ, mat2MaxLen ((gramNewtonStep G)^[s] 1) ≤ (2 ^ 23) ^ s * (mat2MaxLen G + 11) := by
      intro s
      induction s with
      | zero => simp; omega
      | succ s ih =>
        rw [Function.iterate_succ_apply']
        have hst := gramNewtonStep_len G ((gramNewtonStep G)^[s] 1)
        have hge : 1 ≤ (2 ^ 23) ^ s := one_le_pow₀ (by decide)
        have hsum : mat2MaxLen ((gramNewtonStep G)^[s] 1) + mat2MaxLen G + 1 ≤
            2 * ((2 ^ 23) ^ s * (mat2MaxLen G + 11)) := by nlinarith
        calc mat2MaxLen (gramNewtonStep G ((gramNewtonStep G)^[s] 1))
            ≤ 2 ^ 22 * (mat2MaxLen ((gramNewtonStep G)^[s] 1) + mat2MaxLen G + 1) := hst
          _ ≤ 2 ^ 22 * (2 * ((2 ^ 23) ^ s * (mat2MaxLen G + 11))) := Nat.mul_le_mul_left _ hsum
          _ = (2 ^ 23) ^ (s + 1) * (mat2MaxLen G + 11) := by rw [pow_succ']; ring
    have h2i : (2 ^ 23) ^ i ≤ 2 ^ 23 * (p + 4) ^ 23 := by
      have h2_le : 2 ^ i ≤ 2 * (p + 4) := by
        calc 2 ^ i ≤ 2 ^ ((p + 4).log2 + 1) := Nat.pow_le_pow_right (by decide) hi
          _ = 2 * 2 ^ (p + 4).log2 := by rw [pow_succ']
          _ ≤ 2 * (p + 4) := Nat.mul_le_mul_left 2 (Nat.log2_self_le (by omega))
      calc (2 ^ 23) ^ i = (2 ^ i) ^ 23 := by rw [← pow_mul, mul_comm, pow_mul]
        _ ≤ (2 * (p + 4)) ^ 23 := Nat.pow_le_pow_left h2_le 23
        _ = 2 ^ 23 * (p + 4) ^ 23 := by rw [mul_pow]
    have hM : mat2MaxLen ((gramNewtonStep G)^[i] 1) ≤ 2 ^ 23 * (p + 4) ^ 23 * (cG * (p + 1) ^ dG + 20) :=
      (hrec i).trans (Nat.mul_le_mul h2i (by omega))
    refine (length_encFinMat_le encGaussianRat _ (M := 3 * mat2MaxLen ((gramNewtonStep G)^[i] 1) + 1) ?_).trans ?_
    · intro r c
      have := grMaxLen_le_mat2MaxLen ((gramNewtonStep G)^[i] 1) r c
      change (encPair encRat encRat (_, _)).length ≤ _
      rw [length_encPair]; dsimp only; unfold grMaxLen at this; omega
    · linarith
  have hprod : ComputableInPolyTime
      (fun p : ℕ =>
        let V := responseProjectedCalibrationApprox (p + 4 * ((p + 4).log2 + 1) + 10)
        V * (gramNewtonStep (Vᴴ * V))^[(p + 4).log2 + 1] 1)
      encUnary (encFinMat 8 2 encGaussianRat) := by
    apply encFinMat_of_polytime; intro i j
    simp only [Matrix.mul_apply]
    exact finSum_gaussianRat_polytime fun l => gaussianRat_mul'
      ((encFinMat_apply_polytime encGaussianRat i l 0).comp hV)
      ((encFinMat_apply_polytime encGaussianRat l j 0).comp hnewton)
  exact hprod.of_enc_eq fun p => congrArg (encFinMat 8 2 encGaussianRat) (by
    unfold responseRationalCoreBasis
    simp only [eagerFiniteMatrix_eq, gramNewtonStep_iterate])

/-! ## Section 4: `responseSparseRationalGram responseInverseScale` -/

/-- Flatten a `65472 × 24` matrix of `GaussianInt`s as a list of 65472 rows of 24 entries. -/
private abbrev SparseTable := List (List GaussianInt)

private def sparseRows : ℕ := 65472
private lemma sparseRows_eq : sparseRows = 65472 := rfl
attribute [irreducible] sparseRows

private abbrev encSparseTable : SparseTable ↪ List Bool :=
  encList (encList encGaussianInt)

private def matToSparseTable (X : Matrix (Fin 65472) (Fin 24) GaussianInt) : SparseTable :=
  (List.range sparseRows).map fun i =>
    (List.range 24).map fun j =>
      if hi : i < 65472 then if hj : j < 24 then X ⟨i, hi⟩ ⟨j, hj⟩ else 0 else 0

private def sparseTableGet (T : SparseTable) (i j : ℕ) : GaussianInt :=
  (T.getD i []).getD j 0

private lemma sparseTableGet_matToSparseTable (X : Matrix (Fin 65472) (Fin 24) GaussianInt)
    (i : Fin 65472) (j : Fin 24) :
    sparseTableGet (matToSparseTable X) i.val j.val = X i j := by
  have h1 : (matToSparseTable X).getD i.val [] =
      (List.range 24).map fun k =>
        if hi : i.val < 65472 then if hj : k < 24 then X ⟨i.val, hi⟩ ⟨k, hj⟩ else 0 else 0 := by
    unfold matToSparseTable
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range, sparseRows_eq]; exact i.isLt),
      List.getElem_map, List.getElem_range]
  unfold sparseTableGet
  rw [h1, List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact j.isLt),
    List.getElem_map, List.getElem_range]
  simp only [i.isLt, j.isLt, ↓reduceDIte, Fin.eta]

private lemma list_map_range_congr {α : Type*} (N : ℕ) (f g : ℕ → α) (h : ∀ i < N, f i = g i) :
    (List.range N).map f = (List.range N).map g :=
  List.map_congr_left fun i hi => h i (List.mem_range.mp hi)

private lemma list_foldl_congr {α β : Type*} (l : List β) (f g : α → β → α) (init : α)
    (h : ∀ acc x, f acc x = g acc x) :
    l.foldl f init = l.foldl g init := by
  induction l generalizing init with
  | nil => rfl
  | cons x l ih => simp only [List.foldl_cons, h]; exact ih _

private lemma list_sum_map_eq_finset {α : Type*} [DecidableEq α] (l : List α) (hl : l.Nodup)
    (f : α → GaussianInt) : (l.map f).sum = ∑ x ∈ l.toFinset, f x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simpa using hl.1), ih hl.2]

private lemma list_sum_map_finRange {n : ℕ} (f : Fin n → GaussianInt) :
    ((List.finRange n).map f).sum = ∑ i : Fin n, f i := by
  rw [list_sum_map_eq_finset _ (List.nodup_finRange n)]
  congr 1; ext i; simp

private lemma matToSparseTable_zero :
    matToSparseTable 0 = List.replicate sparseRows (List.replicate 24 (0 : GaussianInt)) := by
  unfold matToSparseTable
  refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_replicate]) ?_
  intro i hi _
  rw [List.length_map, List.length_range, sparseRows_eq] at hi
  rw [List.getElem_map, List.getElem_range, List.getElem_replicate]
  refine List.ext_getElem (by rw [List.length_map, List.length_range, List.length_replicate]) ?_
  intro j hj _
  rw [List.length_map, List.length_range] at hj
  rw [List.getElem_map, List.getElem_range, List.getElem_replicate]
  simp only [hi, hj, ↓reduceDIte, Matrix.zero_apply]

private def fullRowNat (i : ℕ) : ℕ :=
  i / 8184 * 8192 + (i / 8 % 1023 + 1) * 8 + i % 8

private def reducedRowNat (z : ℕ) : Option ℕ :=
  if z / 8 % 1024 = 0 then none
  else some ((z / 8192 * 1023 + z / 8 % 1024 - 1) * 8 + z % 8)

private def rowBitNat (z q : ℕ) : ℕ :=
  (z / 2 ^ (15 - q)) % 2

private def replaceBitNat (z q t : ℕ) : ℕ :=
  let w := 2 ^ (15 - q)
  let old := (z / w) % 2
  (z - old * w + t * w) % 65536

private lemma rowBitNat_exact (z : Fin 65536) (q : Fin 16) :
    rowBitNat z.val q.val = ((responseSpinNumbering 16).symm z q).val := by
  have hbig := responseSpinNumbering_big_endian ((responseSpinNumbering 16).symm z)
  rw [Equiv.apply_symm_apply] at hbig
  -- By uniqueness of base-2 representation for `z < 2^16`:
  -- Use `Nat.testBit` / direct evaluation via `finFunctionFinEquiv`
  have h1 : ∀ (v : SpinConfig 2 16),
      ((responseSpinNumbering 16 v).val / 2 ^ (15 - q.val)) % 2 = (v q).val := by
    intro v
    have hsum : (responseSpinNumbering 16 v).val = ∑ k : Fin 16, (v k).val * 2 ^ (15 - k.val) :=
      responseSpinNumbering_big_endian v
    rw [hsum]
    have hsplit : (∑ k : Fin 16, (v k).val * 2 ^ (15 - k.val)) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin 16 => k.val < q.val), (v k).val * 2 ^ (15 - k.val)) +
        (v q).val * 2 ^ (15 - q.val) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin 16 => q.val < k.val), (v k).val * 2 ^ (15 - k.val)) := by
      have hpart : (Finset.univ : Finset (Fin 16)) =
          Finset.univ.filter (fun k : Fin 16 => k.val < q.val) ∪
          ({q} ∪ Finset.univ.filter (fun k : Fin 16 => q.val < k.val)) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_singleton,
          true_and, true_iff]; omega
      conv_lhs => rw [hpart]
      rw [Finset.sum_union, Finset.sum_union, Finset.sum_singleton]
      · ring
      · rw [Finset.disjoint_singleton_left]; simp
      · rw [Finset.disjoint_left]; intro k hk; simp only [Finset.mem_filter, Finset.mem_union,
          Finset.mem_singleton] at hk ⊢; omega
    have hlow : (∑ k ∈ Finset.univ.filter (fun k : Fin 16 => q.val < k.val), (v k).val * 2 ^ (15 - k.val)) <
        2 ^ (15 - q.val) := by
      have hle : ∀ s : Finset (Fin 16), (∀ k ∈ s, q.val < k.val) →
          (∑ k ∈ s, (v k).val * 2 ^ (15 - k.val)) ≤ ∑ k ∈ s, 2 ^ (15 - k.val) := fun s _ =>
        Finset.sum_le_sum fun k _ => by
          have hk : (v k).val ≤ 1 := by omega
          simpa using Nat.mul_le_mul_right (2 ^ (15 - k.val)) hk
      have hgeom : ∀ r : Fin 16, (∑ k ∈ Finset.univ.filter (fun k : Fin 16 => r.val < k.val), 2 ^ (15 - k.val)) <
          2 ^ (15 - r.val) := by
        decide
      exact (hle _ fun k hk => (Finset.mem_filter.mp hk).2).trans_lt (hgeom q)
    have hhi_dvd : 2 ^ (15 - q.val + 1) ∣
        ∑ k ∈ Finset.univ.filter (fun k : Fin 16 => k.val < q.val), (v k).val * 2 ^ (15 - k.val) := by
      refine Finset.dvd_sum fun k hk => dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 ?_) _
      have := (Finset.mem_filter.mp hk).2; omega
    obtain ⟨m, hm⟩ := hhi_dvd
    rw [hsplit, hm, pow_succ]
    have hpos : 0 < 2 ^ (15 - q.val) := by positivity
    have hdiv : (2 ^ (15 - q.val) * 2 * m + (v q).val * 2 ^ (15 - q.val) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin 16 => q.val < k.val), (v k).val * 2 ^ (15 - k.val)) /
        2 ^ (15 - q.val) = 2 * m + (v q).val := by
      rw [show 2 ^ (15 - q.val) * 2 * m + (v q).val * 2 ^ (15 - q.val) =
          2 ^ (15 - q.val) * (2 * m + (v q).val) by ring]
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt hlow, add_zero]
    rw [hdiv, Nat.mul_add_mod, Nat.mod_eq_of_lt (v q).isLt]
  have := h1 ((responseSpinNumbering 16).symm z)
  rwa [Equiv.apply_symm_apply] at this

private lemma replaceBitNat_exact (z : Fin 65536) (q : Fin 16) (t : Fin 2) :
    replaceBitNat z.val q.val t.val = (responseReplaceBit z q t).val := by
  unfold replaceBitNat responseReplaceBit
  have h1 := rowBitNat_exact z q
  unfold rowBitNat at h1
  dsimp only
  rw [← h1]
  rfl

private lemma fullRowNat_exact (i : Fin 65472) :
    fullRowNat i.val = (responseCertificateFullRow i).val := rfl

private lemma reducedRowNat_exact (z : Fin 65536) :
    reducedRowNat z.val = (responseCertificateReducedRow z).map Fin.val := by
  unfold reducedRowNat responseCertificateReducedRow
  split_ifs <;> rfl

/-- Single-entry evaluation of `responseFastStencilMultiply` on a `SparseTable`. -/
private def sparseStencilEntry (T : SparseTable) (i j : ℕ) : GaussianInt :=
  (∑ b : Fin 15, ∑ t0 : Fin 2, ∑ t1 : Fin 2,
    let z := fullRowNat i
    let q0 : Fin 16 := bondLeft b
    let q1 : Fin 16 := bondRight b
    let r0 : Fin 2 := ⟨rowBitNat z q0.val, Nat.mod_lt _ (by decide)⟩
    let r1 : Fin 2 := ⟨rowBitNat z q1.val, Nat.mod_lt _ (by decide)⟩
    let c := responseCertificateBondPair b (r0, r1) (t0, t1)
    if c = 0 then (0 : GaussianInt)
    else
      let z' := replaceBitNat (replaceBitNat z q0.val t0.val) q1.val t1.val
      match reducedRowNat z' with
      | none => 0
      | some k => c * sparseTableGet T k j) +
  (∑ q : Fin 16, ∑ t : Fin 2,
    let z := fullRowNat i
    let rq : Fin 2 := ⟨rowBitNat z q.val, Nat.mod_lt _ (by decide)⟩
    let c := responseCertificateField q rq t
    if c = 0 then (0 : GaussianInt)
    else
      let z' := replaceBitNat z q.val t.val
      match reducedRowNat z' with
      | none => 0
      | some k => c * sparseTableGet T k j)

private lemma sparseStencilEntry_exact (X : Matrix (Fin 65472) (Fin 24) GaussianInt)
    (i : Fin 65472) (j : Fin 24) :
    sparseStencilEntry (matToSparseTable X) i.val j.val = responseFastStencilMultiply X i j := by
  rw [responseFastStencilMultiply_eq, responseStencilMultiply_eq]
  dsimp only [sparseStencilEntry, responseStencilMultiply]
  congr 1
  · -- bond sum
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun t0 _ => ?_
    refine Finset.sum_congr rfl fun t1 _ => ?_
    have hr0 : (⟨rowBitNat (fullRowNat i.val) (bondLeft (n := 16) b).val, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
        responseRowBits i (bondLeft (n := 16) b) := by
      apply Fin.ext; dsimp only; rw [fullRowNat_exact, rowBitNat_exact]; rfl
    have hr1 : (⟨rowBitNat (fullRowNat i.val) (bondRight (n := 16) b).val, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
        responseRowBits i (bondRight (n := 16) b) := by
      apply Fin.ext; dsimp only; rw [fullRowNat_exact, rowBitNat_exact]; rfl
    rw [hr0, hr1]
    have hz1 : replaceBitNat (fullRowNat i.val) (bondLeft (n := 16) b).val t0.val =
        (responseReplaceBit (n := 16) (responseCertificateFullRow i) (bondLeft (n := 16) b) t0).val := by
      rw [fullRowNat_exact]; exact replaceBitNat_exact _ _ _
    have hz2 : replaceBitNat (replaceBitNat (fullRowNat i.val) (bondLeft (n := 16) b).val t0.val)
        (bondRight (n := 16) b).val t1.val =
        (responseReplaceBit (n := 16) (responseReplaceBit (n := 16) (responseCertificateFullRow i)
          (bondLeft (n := 16) b) t0) (bondRight (n := 16) b) t1).val := by
      rw [hz1]; exact replaceBitNat_exact _ _ _
    rw [hz2, reducedRowNat_exact]
    have hnb : responseBondNeighbor i b (t0, t1) =
        responseCertificateReducedRow
          (responseReplaceBit (n := 16) (responseReplaceBit (n := 16) (responseCertificateFullRow i)
            (bondLeft (n := 16) b) t0) (bondRight (n := 16) b) t1) := by
      simp only [responseReplaceBit_correct, Equiv.symm_apply_apply]; rfl
    rw [hnb]
    dsimp only [responseNeighborValue]
    by_cases hc : responseCertificateBondPair b (responseRowBits i (bondLeft (n := 16) b), responseRowBits i (bondRight (n := 16) b)) (t0, t1) = 0
    · rw [ite_eq_left hc, hc, zero_mul]
    · rw [ite_eq_right hc]
      cases hred : responseCertificateReducedRow _ with
      | none => simp
      | some k => simp [sparseTableGet_matToSparseTable]
  · -- field sum
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Finset.sum_congr rfl fun t _ => ?_
    have hrq : (⟨rowBitNat (fullRowNat i.val) q.val, Nat.mod_lt _ (by decide)⟩ : Fin 2) =
        responseRowBits i q := by
      apply Fin.ext; dsimp only; rw [fullRowNat_exact, rowBitNat_exact]; rfl
    rw [hrq]
    have hz1 : replaceBitNat (fullRowNat i.val) q.val t.val =
        (responseReplaceBit (n := 16) (responseCertificateFullRow i) q t).val := by
      rw [fullRowNat_exact]; exact replaceBitNat_exact _ _ _
    rw [hz1, reducedRowNat_exact]
    have hnb : responseFieldNeighbor i q t =
        responseCertificateReducedRow (responseReplaceBit (n := 16) (responseCertificateFullRow i) q t) := by
      rw [responseReplaceBit_correct]; rfl
    rw [hnb]
    dsimp only [responseNeighborValue]
    by_cases hc : responseCertificateField q (responseRowBits i q) t = 0
    · rw [ite_eq_left hc, hc, zero_mul]
    · rw [ite_eq_right hc]
      cases hred : responseCertificateReducedRow _ with
      | none => simp
      | some k => simp [sparseTableGet_matToSparseTable]

private lemma sparseStencilEntry_polytime :
    ComputableInPolyTime (fun p : SparseTable × ℕ × ℕ => sparseStencilEntry p.1 p.2.1 p.2.2)
      (encPair encSparseTable (encPair encUnary encUnary)) encGaussianInt := by
  let E := encPair encSparseTable (encPair encUnary encUnary)
  have hT : ComputableInPolyTime (fun p : SparseTable × ℕ × ℕ => p.1) E encSparseTable :=
    ComputableInPolyTime.fst _ _
  have hi : ComputableInPolyTime (fun p : SparseTable × ℕ × ℕ => p.2.1) E encUnary :=
    (ComputableInPolyTime.snd _ _).fst'
  have hj : ComputableInPolyTime (fun p : SparseTable × ℕ × ℕ => p.2.2) E encUnary :=
    (ComputableInPolyTime.snd _ _).snd'
  have hfull : ComputableInPolyTime (fun p : SparseTable × ℕ × ℕ => fullRowNat p.2.1) E encUnary := by
    unfold fullRowNat
    have h1 := (ComputableInPolyTime.unary_div_const 8184).comp hi
    have h2 := ComputableInPolyTime.unary_mod'
      ((ComputableInPolyTime.unary_div_const 8).comp hi) (ComputableInPolyTime.const 1023)
    have h3 := ComputableInPolyTime.unary_mod' hi (ComputableInPolyTime.const 8)
    fun_prop
  have hget {γ : Type} {encG : γ ↪ List Bool} {t : γ → SparseTable} {r c : γ → ℕ}
      (ht : ComputableInPolyTime t encG encSparseTable)
      (hr : ComputableInPolyTime r encG encUnary)
      (hc : ComputableInPolyTime c encG encUnary) :
      ComputableInPolyTime (fun x => sparseTableGet (t x) (r x) (c x)) encG encGaussianInt :=
    ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput ht hr []) hc 0
  have hredNone {γ : Type} {encG : γ ↪ List Bool} {z : γ → ℕ}
      (hz : ComputableInPolyTime z encG encUnary) :
      ComputableInPolyTime (fun x => decide (z x / 8 % 1024 = 0)) encG encBool :=
    ComputableInPolyTime.decide_eq'
      (ComputableInPolyTime.unary_mod'
        ((ComputableInPolyTime.unary_div_const 8).comp hz) (ComputableInPolyTime.const 1024))
      (ComputableInPolyTime.const 0)
  have hredVal {γ : Type} {encG : γ ↪ List Bool} {z : γ → ℕ}
      (hz : ComputableInPolyTime z encG encUnary) :
      ComputableInPolyTime
        (fun x => (z x / 8192 * 1023 + z x / 8 % 1024 - 1) * 8 + z x % 8) encG encUnary := by
    have h1 := (ComputableInPolyTime.unary_div_const 8192).comp hz
    have h2 := ComputableInPolyTime.unary_mod'
      ((ComputableInPolyTime.unary_div_const 8).comp hz) (ComputableInPolyTime.const 1024)
    have h3 := ComputableInPolyTime.unary_mod' hz (ComputableInPolyTime.const 8)
    fun_prop
  -- For fixed `b, t0, t1` (60 constant cases) and `q, t` (32 constant cases), compute each term and sum!
  have hbit (q : Fin 16) :
      ComputableInPolyTime (fun p : SparseTable × ℕ × ℕ =>
        (⟨rowBitNat (fullRowNat p.2.1) q.val, Nat.mod_lt _ (by decide)⟩ : Fin 2)) E (encFinite (Fin 2)) := by
    have hnat : ComputableInPolyTime (fun p : SparseTable × ℕ × ℕ => rowBitNat (fullRowNat p.2.1) q.val)
        E encUnary := by
      unfold rowBitNat
      have h1 := (ComputableInPolyTime.unary_div_const (2 ^ (15 - q.val))).comp hfull
      exact ComputableInPolyTime.unary_mod' h1 (ComputableInPolyTime.const 2)
    have hbool : ComputableInPolyTime
        (fun p : SparseTable × ℕ × ℕ => decide (rowBitNat (fullRowNat p.2.1) q.val = 1)) E encBool :=
      ComputableInPolyTime.decide_eq' hnat (ComputableInPolyTime.const 1)
    exact ((ComputableInPolyTime.of_finite (encIn := encBool) (encOut := encFinite (Fin 2))
      (fun b => if b then (1 : Fin 2) else 0)).comp hbool).of_enc_eq fun p => congrArg (encFinite (Fin 2)) (by
        have hlt : rowBitNat (fullRowNat p.2.1) q.val < 2 := Nat.mod_lt _ (by decide)
        have h01 : rowBitNat (fullRowNat p.2.1) q.val = 0 ∨ rowBitNat (fullRowNat p.2.1) q.val = 1 := by omega
        rcases h01 with h | h <;> simp [h])
  have hrep {z : SparseTable × ℕ × ℕ → ℕ} (hz : ComputableInPolyTime z E encUnary)
      (q : Fin 16) (t : Fin 2) :
      ComputableInPolyTime (fun p => replaceBitNat (z p) q.val t.val) E encUnary := by
    unfold replaceBitNat
    have h1 := ComputableInPolyTime.unary_mod'
      ((ComputableInPolyTime.unary_div_const (2 ^ (15 - q.val))).comp hz) (ComputableInPolyTime.const 2)
    have h2 : ComputableInPolyTime (fun p => z p - z p / 2 ^ (15 - q.val) % 2 * 2 ^ (15 - q.val) +
        t.val * 2 ^ (15 - q.val)) E encUnary := by fun_prop
    exact ComputableInPolyTime.unary_mod' h2 (ComputableInPolyTime.const 65536)
  have hbond (b : Fin 15) (t0 t1 : Fin 2) :
      ComputableInPolyTime (fun p : SparseTable × ℕ × ℕ =>
        let z := fullRowNat p.2.1
        let q0 : Fin 16 := bondLeft b
        let q1 : Fin 16 := bondRight b
        let r0 : Fin 2 := ⟨rowBitNat z q0.val, Nat.mod_lt _ (by decide)⟩
        let r1 : Fin 2 := ⟨rowBitNat z q1.val, Nat.mod_lt _ (by decide)⟩
        let c := responseCertificateBondPair b (r0, r1) (t0, t1)
        if c = 0 then (0 : GaussianInt)
        else
          let z' := replaceBitNat (replaceBitNat z q0.val t0.val) q1.val t1.val
          match reducedRowNat z' with
          | none => 0
          | some k => c * sparseTableGet p.1 k p.2.2) E encGaussianInt := by
    have hc : ComputableInPolyTime (fun p : SparseTable × ℕ × ℕ =>
        responseCertificateBondPair b
          (⟨rowBitNat (fullRowNat p.2.1) (bondLeft (n := 16) b).val, Nat.mod_lt _ (by decide)⟩,
           ⟨rowBitNat (fullRowNat p.2.1) (bondRight (n := 16) b).val, Nat.mod_lt _ (by decide)⟩) (t0, t1))
        E encGaussianInt := by
      refine ((ComputableInPolyTime.of_finite (encIn := encPair (encFinite (Fin 2)) (encFinite (Fin 2)))
        (encOut := encGaussianInt) (fun r => responseCertificateBondPair b r (t0, t1))).comp
        ((hbit (bondLeft (n := 16) b)).prod (hbit (bondRight (n := 16) b)))).of_enc_eq fun _ =>
          congrArg encGaussianInt rfl
    have hz' := hrep (hrep hfull (bondLeft (n := 16) b) t0) (bondRight (n := 16) b) t1
    have hnone := hredNone hz'
    have hval := hredVal hz'
    have hprod := gaussianInt_mul' hc (hget hT hval hj)
    have hite := ComputableInPolyTime.ite' hnone (ComputableInPolyTime.const (0 : GaussianInt)) hprod
    refine hite.of_enc_eq fun p => congrArg encGaussianInt ?_
    dsimp only
    unfold reducedRowNat
    split_ifs <;> simp_all
  have hfield (q : Fin 16) (t : Fin 2) :
      ComputableInPolyTime (fun p : SparseTable × ℕ × ℕ =>
        let z := fullRowNat p.2.1
        let rq : Fin 2 := ⟨rowBitNat z q.val, Nat.mod_lt _ (by decide)⟩
        let c := responseCertificateField q rq t
        if c = 0 then (0 : GaussianInt)
        else
          let z' := replaceBitNat z q.val t.val
          match reducedRowNat z' with
          | none => 0
          | some k => c * sparseTableGet p.1 k p.2.2) E encGaussianInt := by
    have hc : ComputableInPolyTime (fun p : SparseTable × ℕ × ℕ =>
        responseCertificateField q
          ⟨rowBitNat (fullRowNat p.2.1) q.val, Nat.mod_lt _ (by decide)⟩ t) E encGaussianInt := by
      refine ((ComputableInPolyTime.of_finite (encIn := encFinite (Fin 2)) (encOut := encGaussianInt)
        (fun r => responseCertificateField q r t)).comp (hbit q)).of_enc_eq fun _ => congrArg encGaussianInt rfl
    have hz' := hrep hfull q t
    have hnone := hredNone hz'
    have hval := hredVal hz'
    have hprod := gaussianInt_mul' hc (hget hT hval hj)
    have hite := ComputableInPolyTime.ite' hnone (ComputableInPolyTime.const (0 : GaussianInt)) hprod
    refine hite.of_enc_eq fun p => congrArg encGaussianInt ?_
    dsimp only
    unfold reducedRowNat
    split_ifs <;> simp_all
  have hsumB : ComputableInPolyTime (fun p : SparseTable × ℕ × ℕ =>
      ∑ b : Fin 15, ∑ t0 : Fin 2, ∑ t1 : Fin 2,
        let z := fullRowNat p.2.1
        let q0 : Fin 16 := bondLeft b
        let q1 : Fin 16 := bondRight b
        let r0 : Fin 2 := ⟨rowBitNat z q0.val, Nat.mod_lt _ (by decide)⟩
        let r1 : Fin 2 := ⟨rowBitNat z q1.val, Nat.mod_lt _ (by decide)⟩
        let c := responseCertificateBondPair b (r0, r1) (t0, t1)
        if c = 0 then (0 : GaussianInt)
        else
          let z' := replaceBitNat (replaceBitNat z q0.val t0.val) q1.val t1.val
          match reducedRowNat z' with
          | none => 0
          | some k => c * sparseTableGet p.1 k p.2.2) E encGaussianInt :=
    finSum_gaussianInt_polytime fun b => finSum_gaussianInt_polytime fun t0 =>
      finSum_gaussianInt_polytime fun t1 => hbond b t0 t1
  have hsumF : ComputableInPolyTime (fun p : SparseTable × ℕ × ℕ =>
      ∑ q : Fin 16, ∑ t : Fin 2,
        let z := fullRowNat p.2.1
        let rq : Fin 2 := ⟨rowBitNat z q.val, Nat.mod_lt _ (by decide)⟩
        let c := responseCertificateField q rq t
        if c = 0 then (0 : GaussianInt)
        else
          let z' := replaceBitNat z q.val t.val
          match reducedRowNat z' with
          | none => 0
          | some k => c * sparseTableGet p.1 k p.2.2) E encGaussianInt :=
    finSum_gaussianInt_polytime fun q => finSum_gaussianInt_polytime fun t => hfield q t
  exact (gaussianInt_add' hsumB hsumF).of_enc_eq fun _ => congrArg encGaussianInt rfl

private def sparseNeumannStep (par : (ℤ × ℤ × ℕ) × SparseTable) (st : SparseTable × ℕ) :
    SparseTable × ℕ :=
  let a := par.1.1
  let d := par.1.2.1
  let bd := par.1.2.2
  let B := par.2
  let S := st.1
  let D := st.2
  let S' := (List.range sparseRows).map fun i =>
    (List.range 24).map fun j =>
      (D : GaussianInt) * sparseTableGet B i j +
        ((a : GaussianInt) * sparseTableGet S i j -
          (d : GaussianInt) * sparseStencilEntry S i j)
  (S', bd * D)

private lemma sparseNeumannStep_iterate (bits : ℕ) (B : Matrix (Fin 65472) (Fin 24) GaussianInt) (k : ℕ) :
    let d : ℤ := (2 : ℤ) ^ bits
    let a : ℤ := (128 : ℤ) * d - (15 * d - 2 * coreBisectionIndex bits)
    (sparseNeumannStep ((a, d, 128 * 2 ^ bits), matToSparseTable B))^[k]
      (matToSparseTable 0, 1) =
    let R := responseSparseNeumannAction bits 128 B k
    (matToSparseTable R.1, R.2) := by
  intro d a
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [sparseNeumannStep, responseSparseNeumannAction, responseSparseNeumannStep,
      eagerFiniteMatrix_eq]
    refine Prod.ext ?_ rfl
    change (List.range sparseRows).map _ = (List.range sparseRows).map _
    refine list_map_range_congr sparseRows _ _ fun i hi' => ?_
    rw [sparseRows_eq] at hi'
    refine list_map_range_congr 24 _ _ fun j hj' => ?_
    simp only [hi', hj', ↓reduceDIte]
    rw [sparseTableGet_matToSparseTable B ⟨i, hi'⟩ ⟨j, hj'⟩,
      sparseTableGet_matToSparseTable _ ⟨i, hi'⟩ ⟨j, hj'⟩,
      sparseStencilEntry_exact _ ⟨i, hi'⟩ ⟨j, hj'⟩]
    simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, a, d]

private lemma responseCertificateBondPair_l1_le (b : Fin 15) (r t : Fin 2 × Fin 2) :
    (responseCertificateBondPair b r t).re.natAbs + (responseCertificateBondPair b r t).im.natAbs ≤ 2 := by
  revert b r t; decide +kernel

private lemma responseCertificateField_l1_le (q : Fin 16) (r t : Fin 2) :
    (responseCertificateField q r t).re.natAbs + (responseCertificateField q r t).im.natAbs ≤ 2 := by
  revert q r t; decide +kernel

private lemma fastStencil_l1_bound (X : Matrix (Fin 65472) (Fin 24) GaussianInt) {M : ℕ}
    (hM : ∀ i j, (X i j).re.natAbs + (X i j).im.natAbs ≤ M) (i : Fin 65472) (j : Fin 24) :
    (responseFastStencilMultiply X i j).re.natAbs + (responseFastStencilMultiply X i j).im.natAbs ≤
      200 * M := by
  rw [responseFastStencilMultiply_eq, responseStencilMultiply_eq]
  have hw {c : GaussianInt} (hc : c.re.natAbs + c.im.natAbs ≤ 2) (col : Option (Fin 65472)) :
      (c * responseNeighborValue (fun k => X k j) col).re.natAbs +
      (c * responseNeighborValue (fun k => X k j) col).im.natAbs ≤ 2 * M := by
    unfold responseNeighborValue
    cases col with
    | none => simp
    | some k => exact (gaussianInt_l1_mul_le c (X k j)).trans (Nat.mul_le_mul hc (hM k j))
  dsimp only [responseStencilMultiply]
  refine (gi_l1_add _ _).trans ?_
  have hB : (∑ b : Fin 15, ∑ t : Fin 2 × Fin 2,
        responseCertificateBondPair b (responseRowBits i (bondLeft b), responseRowBits i (bondRight b)) t *
          responseNeighborValue (fun k => X k j) (responseBondNeighbor i b t)).re.natAbs +
      (∑ b : Fin 15, ∑ t : Fin 2 × Fin 2,
        responseCertificateBondPair b (responseRowBits i (bondLeft b), responseRowBits i (bondRight b)) t *
          responseNeighborValue (fun k => X k j) (responseBondNeighbor i b t)).im.natAbs ≤ 120 * M := by
    refine (gaussianInt_l1_sum_le _).trans ?_
    calc ∑ b : Fin 15, ((∑ t : Fin 2 × Fin 2,
            responseCertificateBondPair b (responseRowBits i (bondLeft b), responseRowBits i (bondRight b)) t *
              responseNeighborValue (fun k => X k j) (responseBondNeighbor i b t)).re.natAbs +
          (∑ t : Fin 2 × Fin 2,
            responseCertificateBondPair b (responseRowBits i (bondLeft b), responseRowBits i (bondRight b)) t *
              responseNeighborValue (fun k => X k j) (responseBondNeighbor i b t)).im.natAbs)
        ≤ ∑ _b : Fin 15, (4 * (2 * M)) := Finset.sum_le_sum fun b _ =>
          (gaussianInt_l1_sum_le _).trans ((Finset.sum_le_sum fun t _ =>
            hw (responseCertificateBondPair_l1_le b _ t) _).trans (by simp))
      _ = 120 * M := by simp; ring
  have hF : (∑ q : Fin 16, ∑ t : Fin 2,
        responseCertificateField q (responseRowBits i q) t *
          responseNeighborValue (fun k => X k j) (responseFieldNeighbor i q t)).re.natAbs +
      (∑ q : Fin 16, ∑ t : Fin 2,
        responseCertificateField q (responseRowBits i q) t *
          responseNeighborValue (fun k => X k j) (responseFieldNeighbor i q t)).im.natAbs ≤ 64 * M := by
    refine (gaussianInt_l1_sum_le _).trans ?_
    calc ∑ q : Fin 16, ((∑ t : Fin 2,
            responseCertificateField q (responseRowBits i q) t *
              responseNeighborValue (fun k => X k j) (responseFieldNeighbor i q t)).re.natAbs +
          (∑ t : Fin 2,
            responseCertificateField q (responseRowBits i q) t *
              responseNeighborValue (fun k => X k j) (responseFieldNeighbor i q t)).im.natAbs)
        ≤ ∑ _q : Fin 16, (2 * (2 * M)) := Finset.sum_le_sum fun q _ =>
          (gaussianInt_l1_sum_le _).trans ((Finset.sum_le_sum fun t _ =>
            hw (responseCertificateField_l1_le q _ t) _).trans (by simp))
      _ = 64 * M := by simp; ring
  omega

private lemma length_encSparseTable_matToSparseTable_le
    (X : Matrix (Fin 65472) (Fin 24) GaussianInt) {K : ℕ}
    (hK : ∀ i j, (X i j).re.natAbs + (X i j).im.natAbs ≤ 2 ^ K) :
    (encSparseTable (matToSparseTable X)).length ≤
      65472 * (2 * (24 * (2 * (4 * (K + 1) + 5) + 1)) + 1) := by
  refine (length_encList_le_of_forall (encList encGaussianInt) (matToSparseTable X)
    (M := 24 * (2 * (4 * (K + 1) + 5) + 1)) ?_).trans ?_
  · intro row hrow
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hrow
    have hi' : i < 65472 := by rw [← sparseRows_eq]; exact List.mem_range.mp hi
    refine (length_encList_le_of_forall encGaussianInt _ (M := 4 * (K + 1) + 5) ?_).trans ?_
    · intro z hz
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hz
      have hj' : j < 24 := List.mem_range.mp hj
      simp only [hi', hj', ↓reduceDIte]
      have h1 := hK ⟨i, hi'⟩ ⟨j, hj'⟩
      have hpos := Nat.two_pow_pos K
      have hre : (X ⟨i, hi'⟩ ⟨j, hj'⟩).re.natAbs.size ≤ K + 1 :=
        Nat.size_le.mpr (by rw [pow_succ]; omega)
      have him : (X ⟨i, hi'⟩ ⟨j, hj'⟩).im.natAbs.size ≤ K + 1 :=
        Nat.size_le.mpr (by rw [pow_succ]; omega)
      change (encPair encIntBin encIntBin ((X ⟨i, hi'⟩ ⟨j, hj'⟩).re, (X ⟨i, hi'⟩ ⟨j, hj'⟩).im)).length ≤ _
      rw [length_encPair, length_encIntBin, length_encIntBin]
      dsimp only; omega
    · rw [List.length_map, List.length_range]
  · unfold matToSparseTable; rw [List.length_map, List.length_range, sparseRows_eq]

private lemma sparseBtable_polytime :
    ComputableInPolyTime
      (fun p : ℕ => matToSparseTable (responseIntegerSourceFromBasis
        (responseSourceBasisNumerator (responseRationalCoreBasis (p + 13)))))
      encUnary encSparseTable := by
  have hbits : ComputableInPolyTime (fun p : ℕ => p + 13) encUnary encUnary := by fun_prop
  have hW : ComputableInPolyTime (fun p : ℕ => responseRationalCoreBasis (p + 13))
      encUnary (encFinMat 8 2 encGaussianRat) := responseRationalCoreBasis_polytime.comp hbits
  have hD : ComputableInPolyTime
      (fun p : ℕ => responseSourceBasisDenominator (responseRationalCoreBasis (p + 13)))
      encUnary encNat := by
    have hden (i : Fin 8) (j : Fin 2) :
        ComputableInPolyTime
          (fun W : Matrix (Fin 8) (Fin 2) GaussianRat => (W i j).re.den * (W i j).im.den)
          (encFinMat 8 2 encGaussianRat) encNat :=
      ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.rat_den.comp (gaussianRat_re_polytime.comp (encFinMat_apply_polytime encGaussianRat i j 0)))
        (ComputableInPolyTime.rat_den.comp (gaussianRat_im_polytime.comp (encFinMat_apply_polytime encGaussianRat i j 0)))
    have hprod : ComputableInPolyTime responseSourceBasisDenominator (encFinMat 8 2 encGaussianRat) encNat := by
      unfold responseSourceBasisDenominator
      have hrow (i : Fin 8) : ComputableInPolyTime
          (fun W : Matrix (Fin 8) (Fin 2) GaussianRat => ∏ j : Fin 2, (W i j).re.den * (W i j).im.den)
          (encFinMat 8 2 encGaussianRat) encNat := by
        simp only [Fin.prod_univ_two]
        exact ComputableInPolyTime.binary_mul' (hden i 0) (hden i 1)
      have hfin : ∀ s : Finset (Fin 8), ComputableInPolyTime
          (fun W : Matrix (Fin 8) (Fin 2) GaussianRat => ∏ i ∈ s, ∏ j : Fin 2, (W i j).re.den * (W i j).im.den)
          (encFinMat 8 2 encGaussianRat) encNat := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simpa using ComputableInPolyTime.const (1 : ℕ)
        | insert i s hi ih =>
          simpa only [Finset.prod_insert hi] using ComputableInPolyTime.binary_mul' (hrow i) ih
      exact hfin Finset.univ
    exact hprod.comp hW
  have hWnum : ComputableInPolyTime
      (fun p : ℕ => responseSourceBasisNumerator (responseRationalCoreBasis (p + 13)))
      encUnary (encFinMat 8 2 encGaussianInt) := by
    apply encFinMat_of_polytime; intro i j
    have hclear (getQ : Matrix (Fin 8) (Fin 2) GaussianRat → ℚ)
        (hgetQ : ComputableInPolyTime getQ (encFinMat 8 2 encGaussianRat) encRat) :
        ComputableInPolyTime
          (fun p : ℕ => responseClearRatDenominator
            (responseSourceBasisDenominator (responseRationalCoreBasis (p + 13)))
            (getQ (responseRationalCoreBasis (p + 13)))) encUnary encIntBin :=
      ComputableInPolyTime.intBin_mul'
        (ComputableInPolyTime.rat_num.comp (hgetQ.comp hW))
        (ComputableInPolyTime.intBin_natCast.comp
          (ComputableInPolyTime.binary_div' hD (ComputableInPolyTime.rat_den.comp (hgetQ.comp hW))))
    exact (gaussianInt_mk_polytime
      (hclear (fun W => (W i j).re) (gaussianRat_re_polytime.comp (encFinMat_apply_polytime encGaussianRat i j 0)))
      (hclear (fun W => (W i j).im) (gaussianRat_im_polytime.comp (encFinMat_apply_polytime encGaussianRat i j 0)))).of_enc_eq
      fun p => congrArg encGaussianInt (by simp [responseSourceBasisNumerator])
  let buildEntry (W : Matrix (Fin 8) (Fin 2) GaussianInt) (i j : ℕ) : GaussianInt :=
    let l : Fin 8 := ⟨(i / 8184) % 8, Nat.mod_lt _ (by decide)⟩
    let m : ℕ := (i / 8) % 1023
    let r : Fin 8 := ⟨i % 8, Nat.mod_lt _ (by decide)⟩
    let jF : Fin 24 := ⟨j % 24, Nat.mod_lt _ (by decide)⟩
    let c := responseSourceColumnEquiv jF
    if m = (responseMediatorNumbering (responseSingleFlip c.2.1)).val then
      W l c.1 * W r c.2.2
    else 0
  have hbuild_eq : ∀ (W : Matrix (Fin 8) (Fin 2) GaussianInt) (i : Fin 65472) (j : Fin 24),
      buildEntry W i.val j.val = responseIntegerSourceFromBasis W i j := by
    intro W i j
    have htri := responseCertificateRowEquiv_value (responseCertificateRowEquiv.symm i)
    rw [Equiv.apply_symm_apply] at htri
    set v := responseExcitedTripletEquiv (responseCertificateRowEquiv.symm i)
    have hl_lt := (responseSpinNumbering 3 v.1).isLt
    have hm_lt := (responseMediatorNumbering v.2.1).isLt
    have hr_lt := (responseSpinNumbering 3 v.2.2).isLt
    have hl_eq : (⟨(i.val / 8184) % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = responseSpinNumbering 3 v.1 := by
      ext; change (i.val / 8184) % 8 = _; omega
    have hm_eq : (i.val / 8) % 1023 = (responseMediatorNumbering v.2.1).val := by omega
    have hr_eq : (⟨i.val % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = responseSpinNumbering 3 v.2.2 := by
      ext; change i.val % 8 = _; omega
    have hj_eq : (⟨j.val % 24, Nat.mod_lt _ (by decide)⟩ : Fin 24) = j := by
      ext; exact Nat.mod_eq_of_lt j.isLt
    have hcond : (responseMediatorNumbering v.2.1).val =
        (responseMediatorNumbering (responseSingleFlip (responseSourceColumnEquiv j).2.1)).val ↔
        v.2.1 = responseSingleFlip (responseSourceColumnEquiv j).2.1 := by
      constructor
      · intro h; exact responseMediatorNumbering.injective (Fin.ext h)
      · intro h; rw [h]
    simp only [buildEntry, responseIntegerSourceFromBasis, eagerFiniteMatrix_apply, Matrix.of_apply,
      hl_eq, hm_eq, hr_eq, hj_eq, hcond]
    rfl
  have hbuild_poly : ComputableInPolyTime
      (fun q : (Matrix (Fin 8) (Fin 2) GaussianInt × ℕ) × ℕ => buildEntry q.1.1 q.1.2 q.2)
      (encPair (encPair (encFinMat 8 2 encGaussianInt) encUnary) encUnary) encGaussianInt := by
    let E := encPair (encPair (encFinMat 8 2 encGaussianInt) encUnary) encUnary
    have hWm := (ComputableInPolyTime.fst (encPair (encFinMat 8 2 encGaussianInt) encUnary) encUnary).fst'
    have hi := (ComputableInPolyTime.fst (encPair (encFinMat 8 2 encGaussianInt) encUnary) encUnary).snd'
    have hj := ComputableInPolyTime.snd (encPair (encFinMat 8 2 encGaussianInt) encUnary) encUnary
    have hl : ComputableInPolyTime (fun q : (Matrix (Fin 8) (Fin 2) GaussianInt × ℕ) × ℕ =>
        q.1.2 / 8184 % 8) E encUnary :=
      ComputableInPolyTime.unary_mod'
        ((ComputableInPolyTime.unary_div_const 8184).comp hi) (ComputableInPolyTime.const 8)
    have hm : ComputableInPolyTime (fun q : (Matrix (Fin 8) (Fin 2) GaussianInt × ℕ) × ℕ =>
        q.1.2 / 8 % 1023) E encUnary :=
      ComputableInPolyTime.unary_mod'
        ((ComputableInPolyTime.unary_div_const 8).comp hi) (ComputableInPolyTime.const 1023)
    have hr : ComputableInPolyTime (fun q : (Matrix (Fin 8) (Fin 2) GaussianInt × ℕ) × ℕ =>
        q.1.2 % 8) E encUnary :=
      ComputableInPolyTime.unary_mod' hi (ComputableInPolyTime.const 8)
    have hj24 : ComputableInPolyTime (fun q : (Matrix (Fin 8) (Fin 2) GaussianInt × ℕ) × ℕ =>
        q.2 % 24) E encUnary :=
      ComputableInPolyTime.unary_mod' hj (ComputableInPolyTime.const 24)
    have hWget (row col : (Matrix (Fin 8) (Fin 2) GaussianInt × ℕ) × ℕ → ℕ)
        (hrow : ComputableInPolyTime row E encUnary) (hcol : ComputableInPolyTime col E encUnary) :
        ComputableInPolyTime (fun q =>
          (List.ofFn ((List.ofFn (fun a : Fin 8 => q.1.1 a)).getD (row q) (fun _ => 0))).getD (col q) 0)
          E encGaussianInt := by
      have hWm' : ComputableInPolyTime (fun q => List.ofFn (fun a : Fin 8 => q.1.1 a))
          E (encList (encFinFun 2 encGaussianInt)) := hWm.of_enc_eq fun _ => rfl
      have h1 : ComputableInPolyTime
          (fun q => List.ofFn ((List.ofFn (fun a : Fin 8 => q.1.1 a)).getD (row q) (fun _ => 0)))
          E (encList encGaussianInt) :=
        (ComputableInPolyTime.listGetDWithInput hWm' hrow (fun _ => 0)).of_enc_eq fun _ => rfl
      exact ComputableInPolyTime.listGetDWithInput h1 hcol 0
    let colTable : List (ℕ × ℕ × ℕ) := (List.finRange 24).map fun jF =>
      let c := responseSourceColumnEquiv jF
      (c.1.val, (responseMediatorNumbering (responseSingleFlip c.2.1)).val, c.2.2.val)
    have hcolInfo : ComputableInPolyTime (fun q => colTable.getD (q.2 % 24) (0, 0, 0))
        E (encPair encUnary (encPair encUnary encUnary)) :=
      ComputableInPolyTime.listGetDWithInput (ComputableInPolyTime.const colTable) hj24 (0, 0, 0)
    have hc1 := hcolInfo.fst'
    have htm := hcolInfo.snd'.fst'
    have hc2 := hcolInfo.snd'.snd'
    have hcond := ComputableInPolyTime.decide_eq' hm htm
    have hprod := gaussianInt_mul' (hWget _ _ hl hc1) (hWget _ _ hr hc2)
    refine (ComputableInPolyTime.ite' hcond hprod (ComputableInPolyTime.const (0 : GaussianInt))).of_enc_eq
      fun q => congrArg encGaussianInt ?_
    have hjlt : q.2 % 24 < 24 := Nat.mod_lt _ (by decide)
    have hcl : colTable.getD (q.2 % 24) (0, 0, 0) =
        let c := responseSourceColumnEquiv ⟨q.2 % 24, hjlt⟩
        (c.1.val, (responseMediatorNumbering (responseSingleFlip c.2.1)).val, c.2.2.val) := by
      simp [colTable, List.getD_eq_getElem?_getD, hjlt]
    have hll : q.1.2 / 8184 % 8 < 8 := Nat.mod_lt _ (by decide)
    have hrl : q.1.2 % 8 < 8 := Nat.mod_lt _ (by decide)
    rw [hcl]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hll, hrl, ↓reduceDIte,
      Option.getD_some, Fin.is_lt]
    simp only [buildEntry, decide_eq_true_eq, Fin.eta]
  have hrow : ComputableInPolyTime
      (fun q : Matrix (Fin 8) (Fin 2) GaussianInt × ℕ => (List.range 24).map (buildEntry q.1 q.2))
      (encPair (encFinMat 8 2 encGaussianInt) encUnary) (encList encGaussianInt) :=
    ComputableInPolyTime.mapWith hbuild_poly
      (ComputableInPolyTime.id' (encIn := encPair (encFinMat 8 2 encGaussianInt) encUnary))
      (ComputableInPolyTime.const (List.range 24))
  have hmat : ComputableInPolyTime
      (fun W : Matrix (Fin 8) (Fin 2) GaussianInt =>
        (List.range sparseRows).map fun i => (List.range 24).map (buildEntry W i))
      (encFinMat 8 2 encGaussianInt) encSparseTable :=
    (ComputableInPolyTime.mapWith hrow
      (ComputableInPolyTime.id' (encIn := encFinMat 8 2 encGaussianInt))
      (ComputableInPolyTime.range.comp (ComputableInPolyTime.const sparseRows))).of_enc_eq
      fun _ => congrArg encSparseTable (list_map_range_congr sparseRows _ _ fun _ _ => rfl)
  refine (hmat.comp hWnum).of_enc_eq fun p => congrArg encSparseTable ?_
  unfold matToSparseTable
  refine list_map_range_congr sparseRows _ _ fun i hi' => ?_
  rw [sparseRows_eq] at hi'
  refine list_map_range_congr 24 _ _ fun j hj' => ?_
  simp only [hi', hj', ↓reduceDIte]
  exact (hbuild_eq _ ⟨i, hi'⟩ ⟨j, hj'⟩).symm

private lemma sparseNeumannStep_polytime :
    ComputableInPolyTime
      (fun q : ((ℤ × ℤ × ℕ) × SparseTable) × (SparseTable × ℕ) => sparseNeumannStep q.1 q.2)
      (encPair (encPair (encPair encIntBin (encPair encIntBin encNat)) encSparseTable)
        (encPair encSparseTable encNat))
      (encPair encSparseTable encNat) := by
  let E0 := encPair (encPair (encPair encIntBin (encPair encIntBin encNat)) encSparseTable)
    (encPair encSparseTable encNat)
  let EPar := encPair (encPair encIntBin (encPair encIntBin encNat)) encSparseTable
  let ESt := encPair encSparseTable encNat
  have hPar := ComputableInPolyTime.fst EPar ESt
  have hSt := ComputableInPolyTime.snd EPar ESt
  have hD_next : ComputableInPolyTime
      (fun q : ((ℤ × ℤ × ℕ) × SparseTable) × (SparseTable × ℕ) => q.1.1.2.2 * q.2.2) E0 encNat :=
    ComputableInPolyTime.binary_mul' (hPar.fst'.snd'.snd') (hSt.snd')
  have hentry : ComputableInPolyTime
      (fun q : (((ℤ × ℤ × ℕ) × SparseTable) × (SparseTable × ℕ) × ℕ) × ℕ =>
        let par := q.1.1
        let st := q.1.2.1
        let i := q.1.2.2
        let j := q.2
        (st.2 : GaussianInt) * sparseTableGet par.2 i j +
          ((par.1.1 : GaussianInt) * sparseTableGet st.1 i j -
            (par.1.2.1 : GaussianInt) * sparseStencilEntry st.1 i j))
      (encPair (encPair EPar (encPair ESt encUnary)) encUnary)
      encGaussianInt := by
    have hP := (ComputableInPolyTime.fst (encPair EPar (encPair ESt encUnary)) encUnary).fst'
    have hS := (ComputableInPolyTime.fst (encPair EPar (encPair ESt encUnary)) encUnary).snd'.fst'
    have hi := (ComputableInPolyTime.fst (encPair EPar (encPair ESt encUnary)) encUnary).snd'.snd'
    have hj := ComputableInPolyTime.snd (encPair EPar (encPair ESt encUnary)) encUnary
    have hD_g := gaussianInt_natCast_polytime.comp hS.snd'
    have ha_g := gaussianInt_intCast_polytime.comp hP.fst'.fst'
    have hd_g := gaussianInt_intCast_polytime.comp hP.fst'.snd'.fst'
    have hBij := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput hP.snd' hi []) hj 0
    have hSij := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput hS.fst' hi []) hj 0
    have hStij := sparseStencilEntry_polytime.comp (hS.fst'.prod (hi.prod hj))
    exact (gaussianInt_add' (gaussianInt_mul' hD_g hBij)
      (gaussianInt_sub' (gaussianInt_mul' ha_g hSij) (gaussianInt_mul' hd_g hStij))).of_enc_eq
      fun _ => congrArg encGaussianInt rfl
  have hrow := ComputableInPolyTime.mapWith hentry
    (ComputableInPolyTime.id' (encIn := encPair EPar (encPair ESt encUnary)))
    (ComputableInPolyTime.const (List.range 24))
  have hpar_row : ComputableInPolyTime
      (fun q : (((ℤ × ℤ × ℕ) × SparseTable) × (SparseTable × ℕ)) × ℕ =>
        (List.range 24).map fun j =>
          (q.1.2.2 : GaussianInt) * sparseTableGet q.1.1.2 q.2 j +
            ((q.1.1.1.1 : GaussianInt) * sparseTableGet q.1.2.1 q.2 j -
              (q.1.1.1.2.1 : GaussianInt) * sparseStencilEntry q.1.2.1 q.2 j))
      (encPair E0 encUnary) (encList encGaussianInt) := by
    refine (hrow.comp (((ComputableInPolyTime.fst E0 encUnary).fst').prod
      (((ComputableInPolyTime.fst E0 encUnary).snd').prod
        (ComputableInPolyTime.snd E0 encUnary)))).of_enc_eq
      fun _ => congrArg (encList encGaussianInt) rfl
  have hS_next := ComputableInPolyTime.mapWith hpar_row
    (ComputableInPolyTime.id' (encIn := E0))
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.const sparseRows))
  exact (hS_next.prod hD_next).of_enc_eq fun _ =>
    congrArg (encPair encSparseTable encNat)
      (Prod.ext (list_map_range_congr sparseRows _ _ fun _ _ => rfl) rfl)

private def sparseParFun (p : ℕ) : (ℤ × ℤ × ℕ) × SparseTable :=
  let bits := p + 13
  let d : ℤ := (2 : ℤ) ^ bits
  let a : ℤ := (128 : ℤ) * d - (15 * d - 2 * coreBisectionIndex bits)
  ((a, d, 128 * 2 ^ bits), matToSparseTable (responseIntegerSourceFromBasis
    (responseSourceBasisNumerator (responseRationalCoreBasis bits))))

private lemma sparseParFun_polytime :
    ComputableInPolyTime sparseParFun encUnary
      (encPair (encPair encIntBin (encPair encIntBin encNat)) encSparseTable) := by
  have hbits : ComputableInPolyTime (fun p : ℕ => p + 13) encUnary encUnary := by fun_prop
  have hdN : ComputableInPolyTime (fun p : ℕ => 2 ^ (p + 13)) encUnary encNat :=
    ComputableInPolyTime.binary_two_pow.comp hbits
  have hd : ComputableInPolyTime (fun p : ℕ => ((2 : ℤ) ^ (p + 13))) encUnary encIntBin :=
    (ComputableInPolyTime.intBin_natCast.comp hdN).of_enc_eq fun p =>
      congrArg encIntBin (by push_cast; rfl)
  have ha : ComputableInPolyTime
      (fun p : ℕ => (128 : ℤ) * (2 : ℤ) ^ (p + 13) - (15 * (2 : ℤ) ^ (p + 13) - 2 * coreBisectionIndex (p + 13)))
      encUnary encIntBin :=
    ComputableInPolyTime.intBin_sub'
      (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (128 : ℤ)) hd)
      (ComputableInPolyTime.intBin_sub'
        (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (15 : ℤ)) hd)
        (ComputableInPolyTime.intBin_mul' (ComputableInPolyTime.const (2 : ℤ))
          (coreBisectionIndex_polytime.comp hbits)))
  have hbd : ComputableInPolyTime (fun p : ℕ => 128 * 2 ^ (p + 13)) encUnary encNat :=
    ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const (128 : ℕ)) hdN
  exact (ha.prod (hd.prod hbd)).prod sparseBtable_polytime

private lemma sparseTableGet_l1_le_of_length (T : SparseTable) {M : ℕ}
    (hT : (encSparseTable T).length ≤ M) (i j : ℕ) :
    (sparseTableGet T i j).re.natAbs + (sparseTableGet T i j).im.natAbs ≤ 2 ^ (M + 1) := by
  by_cases hi : i < T.length
  · have hrow_mem : T[i] ∈ T := List.getElem_mem hi
    have hrow_le : (encList encGaussianInt T[i]).length ≤ (encSparseTable T).length :=
      (List.le_sum_of_mem (List.mem_map_of_mem hrow_mem)).trans
        (sum_length_le_length_encList (encList encGaussianInt) T)
    by_cases hj : j < T[i].length
    · have hentry_mem : T[i][j] ∈ T[i] := List.getElem_mem hj
      have hentry_le : (encPair encIntBin encIntBin (T[i][j].re, T[i][j].im)).length ≤
          (encSparseTable T).length :=
        ((List.le_sum_of_mem (List.mem_map_of_mem hentry_mem)).trans
          (sum_length_le_length_encList encGaussianInt T[i])).trans hrow_le
      have hget_eq : sparseTableGet T i j = T[i][j] := by
        unfold sparseTableGet; rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
      rw [hget_eq]
      have hpair := @length_encPair _ _ encIntBin encIntBin (T[i][j].re, T[i][j].im)
      dsimp only at hpair
      have hre : (encIntBin T[i][j].re).length ≤ M := by omega
      have him : (encIntBin T[i][j].im).length ≤ M := by omega
      rw [length_encIntBin] at hre him
      have h1 : T[i][j].re.natAbs < 2 ^ M :=
        (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      have h2' : T[i][j].im.natAbs < 2 ^ M :=
        (Nat.lt_size_self _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      rw [pow_succ]; omega
    · have hget0 : sparseTableGet T i j = 0 := by
        unfold sparseTableGet; rw [List.getD_eq_getElem _ _ hi, List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
      rw [hget0]; simp
  · have hget0 : sparseTableGet T i j = 0 := by
      unfold sparseTableGet; rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hi)]; rfl
    rw [hget0]; simp

private lemma sparseNeumannIter_bound_poly (cB dB : ℕ) :
    PolyBounded
      (fun p => (encUnary p).length)
      (fun p =>
        3 * (65472 * (2 * (24 * (2 * (4 * (responseInverseSteps responseInverseScale (p + 13) * (p + 30) +
          cB * (p + 1) ^ dB + 10) + 10) + 1)) + 1)) +
        responseInverseSteps responseInverseScale (p + 13) * (p + 30) + 100) := by
  unfold responseInverseSteps responseInverseScale
  refine PolyBounded.of_forall_le (10000000000000 * (cB + 100)) (2 + dB) fun p => ?_
  simp only [encUnary_apply, List.length_replicate]
  have h1p : 1 ≤ (p + 1) ^ dB := one_le_pow₀ (by omega)
  have h2p : 1 ≤ (p + 1) ^ 2 := one_le_pow₀ (by omega)
  have hlin : (p + 13 + 30) * (p + 30) ≤ 2000 * (p + 1) ^ 2 := by nlinarith
  have hlin2 : (2 * (p + 13) + 11) * (p + 30) ≤ 2000 * (p + 1) ^ 2 := by nlinarith
  have hpow : (p + 1) ^ (2 + dB) = (p + 1) ^ 2 * (p + 1) ^ dB := pow_add _ _ _
  have hcb : cB * (p + 1) ^ dB ≤ cB * (p + 1) ^ (2 + dB) := by
    rw [hpow]
    exact Nat.mul_le_mul_left cB (by simpa using Nat.mul_le_mul_right ((p + 1) ^ dB) h2p)
  have hprod1 : (p + 1) ^ 2 ≤ (p + 1) ^ (2 + dB) := by rw [hpow]; nlinarith
  have hprod0 : 1 ≤ (p + 1) ^ (2 + dB) := by rw [hpow]; exact Nat.mul_pos h2p h1p
  have hmain : (32 * (2 * (p + 13) + 11) * (p + 30)) ≤ 64000 * (p + 1) ^ (2 + dB) := by nlinarith
  nlinarith

private lemma sparseNeumannIter_step_bound (cB dB : ℕ)
    (hB_poly : ∀ a : ℕ,
      (encSparseTable (matToSparseTable (responseIntegerSourceFromBasis
        (responseSourceBasisNumerator (responseRationalCoreBasis (a + 13)))))).length ≤
        cB * ((encUnary a).length + 1) ^ dB)
    (p t : ℕ) (ht : t ≤ responseInverseSteps responseInverseScale (p + 13)) :
    (encPair encSparseTable encNat
      ((sparseNeumannStep (sparseParFun p))^[t] (matToSparseTable 0, 1))).length ≤
    3 * (65472 * (2 * (24 * (2 * (4 * (responseInverseSteps responseInverseScale (p + 13) * (p + 30) +
      cB * (p + 1) ^ dB + 10) + 10) + 1)) + 1)) +
    responseInverseSteps responseInverseScale (p + 13) * (p + 30) + 100 := by
  let bits := p + 13
  let B := responseIntegerSourceFromBasis (responseSourceBasisNumerator (responseRationalCoreBasis bits))
  have hEq := sparseNeumannStep_iterate bits B t
  dsimp only [sparseParFun, bits, B] at hEq ⊢
  rw [hEq]
  set R := responseSparseNeumannAction bits 128 B t
  have hB_entry : ∀ i j, (B i j).re.natAbs + (B i j).im.natAbs ≤ 2 ^ (cB * (p + 1) ^ dB + 1) := by
    intro i j
    rw [← sparseTableGet_matToSparseTable B i j]
    exact sparseTableGet_l1_le_of_length (matToSparseTable B)
      (by simpa only [encUnary_apply, List.length_replicate] using hB_poly p) i.val j.val
  have ha_abs : ((128 : ℤ) * (2 : ℤ) ^ bits - (15 * (2 : ℤ) ^ bits - 2 * coreBisectionIndex bits)).natAbs ≤
      200 * 2 ^ bits := by
    have habs_e := coreBisectionIndex_natAbs_le bits
    have h1 : (128 * (2 : ℤ) ^ bits - (15 * (2 : ℤ) ^ bits - 2 * coreBisectionIndex bits)) =
        113 * (2 : ℤ) ^ bits + 2 * coreBisectionIndex bits := by ring
    rw [h1]
    have h2 := Int.natAbs_add_le (113 * (2 : ℤ) ^ bits) (2 * coreBisectionIndex bits)
    have h113 : (113 * (2 : ℤ) ^ bits).natAbs = 113 * 2 ^ bits := by
      rw [Int.natAbs_mul, Int.natAbs_pow]; rfl
    have h2e : (2 * coreBisectionIndex bits).natAbs = 2 * (coreBisectionIndex bits).natAbs := by
      rw [Int.natAbs_mul]; rfl
    omega
  have hrec : ∀ s : ℕ,
      (responseSparseNeumannAction bits 128 B s).2 ≤ 2 ^ (s * (bits + 7)) ∧
      ∀ i j, ((responseSparseNeumannAction bits 128 B s).1 i j).re.natAbs +
        ((responseSparseNeumannAction bits 128 B s).1 i j).im.natAbs ≤
        2 ^ (s * (bits + 10) + cB * (p + 1) ^ dB + 1) := by
    intro s
    induction s with
    | zero => simp [responseSparseNeumannAction]
    | succ s ih =>
      obtain ⟨ihD, ihS⟩ := ih
      simp only [responseSparseNeumannAction, eagerFiniteMatrix_eq, responseSparseNeumannStep]
      refine ⟨?_, ?_⟩
      · calc 128 * 2 ^ bits * (responseSparseNeumannAction bits 128 B s).2
            ≤ 2 ^ (bits + 7) * 2 ^ (s * (bits + 7)) := by
              rw [show 128 * 2 ^ bits = 2 ^ (bits + 7) by rw [pow_add]; ring]
              exact Nat.mul_le_mul_left _ ihD
          _ = 2 ^ ((s + 1) * (bits + 7)) := by rw [← pow_add]; congr 1; ring
      · intro i j
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        have h1 : (((responseSparseNeumannAction bits 128 B s).2 : GaussianInt) * B i j).re.natAbs +
            (((responseSparseNeumannAction bits 128 B s).2 : GaussianInt) * B i j).im.natAbs ≤
            2 ^ (s * (bits + 7)) * 2 ^ (cB * (p + 1) ^ dB + 1) := by
          refine (gaussianInt_l1_mul_le _ _).trans ?_
          rw [gi_natCast_re, gi_natCast_im, Int.natAbs_natCast, Int.natAbs_zero, add_zero]
          exact Nat.mul_le_mul ihD (hB_entry i j)
        have h2 : ((((128 : ℤ) * (2 : ℤ) ^ bits - (15 * (2 : ℤ) ^ bits - 2 * coreBisectionIndex bits) : ℤ) : GaussianInt) *
            (responseSparseNeumannAction bits 128 B s).1 i j).re.natAbs +
            ((((128 : ℤ) * (2 : ℤ) ^ bits - (15 * (2 : ℤ) ^ bits - 2 * coreBisectionIndex bits) : ℤ) : GaussianInt) *
            (responseSparseNeumannAction bits 128 B s).1 i j).im.natAbs ≤
            200 * 2 ^ bits * 2 ^ (s * (bits + 10) + cB * (p + 1) ^ dB + 1) := by
          refine (gaussianInt_l1_mul_le _ _).trans ?_
          rw [gi_intCast_re, gi_intCast_im, Int.natAbs_zero, add_zero]
          exact Nat.mul_le_mul ha_abs (ihS i j)
        have h3 : ((((2 : ℤ) ^ bits : ℤ) : GaussianInt) *
            responseFastStencilMultiply (responseSparseNeumannAction bits 128 B s).1 i j).re.natAbs +
            ((((2 : ℤ) ^ bits : ℤ) : GaussianInt) *
            responseFastStencilMultiply (responseSparseNeumannAction bits 128 B s).1 i j).im.natAbs ≤
            200 * 2 ^ bits * 2 ^ (s * (bits + 10) + cB * (p + 1) ^ dB + 1) := by
          refine (gaussianInt_l1_mul_le _ _).trans ?_
          rw [gi_intCast_re, gi_intCast_im, Int.natAbs_pow, Int.natAbs_zero, add_zero]
          have h2b : ((2 : ℤ).natAbs) ^ bits = 2 ^ bits := rfl
          rw [h2b]
          have hst := fastStencil_l1_bound (responseSparseNeumannAction bits 128 B s).1 ihS i j
          exact (Nat.mul_le_mul_left _ hst).trans_eq (by ring)
        have h1' : 2 ^ (s * (bits + 7)) * 2 ^ (cB * (p + 1) ^ dB + 1) ≤
            2 ^ bits * 2 ^ (s * (bits + 10) + cB * (p + 1) ^ dB + 1) := by
          rw [← pow_add, ← pow_add]
          exact Nat.pow_le_pow_right (by decide) (by nlinarith)
        refine (gi_l1_add _ _).trans ((Nat.add_le_add h1 ((gi_l1_sub _ _).trans (Nat.add_le_add h2 h3))).trans ?_)
        have hsum : 2 ^ bits * 2 ^ (s * (bits + 10) + cB * (p + 1) ^ dB + 1) +
            (200 * 2 ^ bits * 2 ^ (s * (bits + 10) + cB * (p + 1) ^ dB + 1) +
             200 * 2 ^ bits * 2 ^ (s * (bits + 10) + cB * (p + 1) ^ dB + 1)) ≤
            2 ^ ((s + 1) * (bits + 10) + cB * (p + 1) ^ dB + 1) := by
          have h1024 : 401 ≤ 2 ^ 10 := by decide
          calc _ = 401 * (2 ^ bits * 2 ^ (s * (bits + 10) + cB * (p + 1) ^ dB + 1)) := by ring
            _ ≤ 2 ^ 10 * (2 ^ bits * 2 ^ (s * (bits + 10) + cB * (p + 1) ^ dB + 1)) :=
                Nat.mul_le_mul_right _ h1024
            _ = 2 ^ ((s + 1) * (bits + 10) + cB * (p + 1) ^ dB + 1) := by
                rw [← pow_add, ← pow_add]; congr 1; ring
        omega
  obtain ⟨hD_b, hS_b⟩ := hrec t
  rw [length_encPair]
  have hD_len : (encNat R.2).length ≤ t * (bits + 7) + 1 := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (hD_b.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
  have hT_len := length_encSparseTable_matToSparseTable_le R.1 hS_b
  have hmul_le : t * (bits + 10) ≤ responseInverseSteps responseInverseScale (p + 13) * (p + 30) :=
    Nat.mul_le_mul ht (by dsimp [bits]; omega)
  have hmul_le2 : t * (bits + 7) ≤ responseInverseSteps responseInverseScale (p + 13) * (p + 30) :=
    Nat.mul_le_mul ht (by dsimp [bits]; omega)
  dsimp only
  omega

private lemma sparseNeumannIter_polytime :
    ComputableInPolyTime
      (fun p : ℕ =>
        (sparseNeumannStep (sparseParFun p))^[responseInverseSteps responseInverseScale (p + 13)]
          (matToSparseTable 0, 1))
      encUnary (encPair encSparseTable encNat) := by
  obtain ⟨cB, dB, hB_poly⟩ := sparseBtable_polytime.polyBounded_length.exists_le
  have hsteps : ComputableInPolyTime (fun p : ℕ => responseInverseSteps responseInverseScale (p + 13))
      encUnary encUnary := by
    unfold responseInverseSteps responseInverseScale; fun_prop
  have hinit : ComputableInPolyTime (fun _ : ℕ => (matToSparseTable 0, (1 : ℕ)))
      encUnary (encPair encSparseTable encNat) :=
    ComputableInPolyTime.const (matToSparseTable 0, (1 : ℕ))
  exact ComputableInPolyTime.iterateWith sparseParFun_polytime hsteps hinit sparseNeumannStep_polytime
    (sparseNeumannIter_bound_poly cB dB) (sparseNeumannIter_step_bound cB dB hB_poly)

private def sparseDotStep (ab : ℕ × ℕ) (par : SparseTable × SparseTable) (acc : GaussianInt) (i : ℕ) :
    GaussianInt :=
  let b := sparseTableGet par.1 i ab.1
  let s := sparseTableGet par.2 i ab.2
  acc + ⟨b.re, -b.im⟩ * s

private lemma sparseDot_polytime (a b : Fin 24) :
    ComputableInPolyTime
      (fun p : ℕ =>
        let B := matToSparseTable (responseIntegerSourceFromBasis
          (responseSourceBasisNumerator (responseRationalCoreBasis (p + 13))))
        let S := ((sparseNeumannStep (sparseParFun p))^[responseInverseSteps responseInverseScale (p + 13)]
          (matToSparseTable 0, 1)).1
        (List.range sparseRows).foldl (sparseDotStep (a.val, b.val) (B, S)) 0)
      encUnary encGaussianInt := by
  have hpar2 := sparseBtable_polytime.prod
    ((ComputableInPolyTime.fst encSparseTable encNat).comp sparseNeumannIter_polytime)
  have hstep2 : ComputableInPolyTime
      (fun q : ((SparseTable × SparseTable) × GaussianInt) × ℕ =>
        sparseDotStep (a.val, b.val) q.1.1 q.1.2 q.2)
      (encPair (encPair (encPair encSparseTable encSparseTable) encGaussianInt) encUnary)
      encGaussianInt := by
    have hB' := (ComputableInPolyTime.fst (encPair (encPair encSparseTable encSparseTable) encGaussianInt) encUnary).fst'.fst'
    have hS' := (ComputableInPolyTime.fst (encPair (encPair encSparseTable encSparseTable) encGaussianInt) encUnary).fst'.snd'
    have hacc := (ComputableInPolyTime.fst (encPair (encPair encSparseTable encSparseTable) encGaussianInt) encUnary).snd'
    have hi := ComputableInPolyTime.snd (encPair (encPair encSparseTable encSparseTable) encGaussianInt) encUnary
    have hbi := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput hB' hi []) (ComputableInPolyTime.const a.val) 0
    have hsi := ComputableInPolyTime.listGetDWithInput
      (ComputableInPolyTime.listGetDWithInput hS' hi []) (ComputableInPolyTime.const b.val) 0
    have hbstar := gaussianInt_mk_polytime (gaussianInt_re_polytime.comp hbi)
      (ComputableInPolyTime.intBin_neg.comp (gaussianInt_im_polytime.comp hbi))
    exact gaussianInt_add' hacc (gaussianInt_mul' hbstar hsi)
  obtain ⟨cI, dI, hI_poly⟩ := hpar2.polyBounded_length.exists_le
  have hB_fold : PolyBounded (fun p => (encUnary p).length) (fun p => 10 * (2 * cI * (p + 1) ^ dI + 30)) := by
    refine PolyBounded.of_forall_le (20 * cI + 300) dI fun p => ?_
    simp only [encUnary_apply, List.length_replicate]
    have h1p : 1 ≤ (p + 1) ^ dI := one_le_pow₀ (by omega)
    nlinarith
  have hfold := ComputableInPolyTime.foldlWith hpar2
    (ComputableInPolyTime.range.comp (ComputableInPolyTime.const sparseRows))
    (ComputableInPolyTime.const (0 : GaussianInt)) hstep2
    (B := fun p => 10 * (2 * cI * (p + 1) ^ dI + 30)) hB_fold (by
      intro p k hk
      set B0 := matToSparseTable (responseIntegerSourceFromBasis
        (responseSourceBasisNumerator (responseRationalCoreBasis (p + 13))))
      set S0 := ((sparseNeumannStep (sparseParFun p))^[responseInverseSteps responseInverseScale (p + 13)]
        (matToSparseTable 0, 1)).1
      have hpar_len : (encPair encSparseTable encSparseTable (B0, S0)).length ≤ cI * (p + 1) ^ dI := by
        simpa only [encUnary_apply, List.length_replicate, Function.comp_apply] using hI_poly p
      have hpair := @length_encPair _ _ encSparseTable encSparseTable (B0, S0)
      dsimp only at hpair
      have hB_len : (encSparseTable B0).length ≤ cI * (p + 1) ^ dI := by omega
      have hS_len : (encSparseTable S0).length ≤ cI * (p + 1) ^ dI := by omega
      have hacc_b : ∀ (B1 S1 : SparseTable),
          (∀ i j, (sparseTableGet B1 i j).re.natAbs + (sparseTableGet B1 i j).im.natAbs ≤ 2 ^ (cI * (p + 1) ^ dI + 1)) →
          (∀ i j, (sparseTableGet S1 i j).re.natAbs + (sparseTableGet S1 i j).im.natAbs ≤ 2 ^ (cI * (p + 1) ^ dI + 1)) →
          ∀ l : List ℕ,
            (l.foldl (sparseDotStep (a.val, b.val) (B1, S1)) 0).re.natAbs +
            (l.foldl (sparseDotStep (a.val, b.val) (B1, S1)) 0).im.natAbs ≤
            l.length * 2 ^ (2 * cI * (p + 1) ^ dI + 2) := by
        intro B1 S1 hB1 hS1 l
        induction l using List.reverseRecOn with
        | nil => simp
        | append_singleton l x ih =>
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton]
          dsimp only [sparseDotStep]
          refine (gi_l1_add _ _).trans ?_
          have hterm : (({ re := (sparseTableGet B1 x a.val).re, im := -(sparseTableGet B1 x a.val).im } : GaussianInt) *
              sparseTableGet S1 x b.val).re.natAbs +
              (({ re := (sparseTableGet B1 x a.val).re, im := -(sparseTableGet B1 x a.val).im } : GaussianInt) *
              sparseTableGet S1 x b.val).im.natAbs ≤ 2 ^ (2 * cI * (p + 1) ^ dI + 2) := by
            refine (gaussianInt_l1_mul_le _ _).trans ?_
            have h1 := hB1 x a.val
            have h2 := hS1 x b.val
            simp only [Int.natAbs_neg]
            calc _ ≤ 2 ^ (cI * (p + 1) ^ dI + 1) * 2 ^ (cI * (p + 1) ^ dI + 1) := Nat.mul_le_mul h1 h2
              _ = 2 ^ (2 * cI * (p + 1) ^ dI + 2) := by rw [← pow_add]; congr 1; ring
          have hmul_eq : (l.length + 1) * 2 ^ (2 * cI * (p + 1) ^ dI + 2) =
              l.length * 2 ^ (2 * cI * (p + 1) ^ dI + 2) + 2 ^ (2 * cI * (p + 1) ^ dI + 2) := by ring
          rw [hmul_eq]
          exact Nat.add_le_add ih hterm
      have hk_len : ((List.range sparseRows).take k).length ≤ 65472 := by
        rw [List.length_take, List.length_range, sparseRows_eq]; exact Nat.min_le_right _ _
      have hval := (hacc_b B0 S0 (sparseTableGet_l1_le_of_length B0 hB_len)
        (sparseTableGet_l1_le_of_length S0 hS_len) ((List.range sparseRows).take k)).trans
        (Nat.mul_le_mul_right _ hk_len)
      have hlt : 65472 * 2 ^ (2 * cI * (p + 1) ^ dI + 2) < 2 ^ (2 * cI * (p + 1) ^ dI + 18) := by
        rw [show 2 * cI * (p + 1) ^ dI + 18 = (2 * cI * (p + 1) ^ dI + 2) + 16 by omega]
        rw [pow_add 2 (2 * cI * (p + 1) ^ dI + 2) 16]
        exact (Nat.mul_lt_mul_of_pos_right (by decide : 65472 < 2 ^ 16)
          (Nat.two_pow_pos (2 * cI * (p + 1) ^ dI + 2))).trans_eq (by ring)
      have hre : (((List.range sparseRows).take k).foldl (sparseDotStep (a.val, b.val) (B0, S0)) 0).re.natAbs.size ≤
          2 * cI * (p + 1) ^ dI + 18 := Nat.size_le.mpr (by omega)
      have him : (((List.range sparseRows).take k).foldl (sparseDotStep (a.val, b.val) (B0, S0)) 0).im.natAbs.size ≤
          2 * cI * (p + 1) ^ dI + 18 := Nat.size_le.mpr (by omega)
      have hcongr_k : ((List.range sparseRows).take k).foldl
          (fun acc x => sparseDotStep (a.val, b.val) (B0, S0) acc x) 0 =
          ((List.range sparseRows).take k).foldl (sparseDotStep (a.val, b.val) (B0, S0)) 0 :=
        list_foldl_congr _ _ _ 0 fun _ _ => rfl
      change (encGaussianInt (((List.range sparseRows).take k).foldl
        (fun acc x => sparseDotStep (a.val, b.val) (B0, S0) acc x) 0)).length ≤ _
      rw [hcongr_k]
      change (encPair encIntBin encIntBin (_, _)).length ≤ _
      rw [length_encPair, length_encIntBin, length_encIntBin]
      dsimp only
      omega)
  exact hfold.of_enc_eq fun _ => congrArg encGaussianInt
    (list_foldl_congr (List.range sparseRows) _ _ 0 fun _ _ => rfl)

theorem responseSparseRationalGram_polytime :
    ComputableInPolyTime (fun p : ℕ => responseSparseRationalGram responseInverseScale p)
      encUnary (encFinMat 24 24 encGaussianRat) := by
  have hbits : ComputableInPolyTime (fun p : ℕ => p + 13) encUnary encUnary := by fun_prop
  have hW : ComputableInPolyTime (fun p : ℕ => responseRationalCoreBasis (p + 13))
      encUnary (encFinMat 8 2 encGaussianRat) := responseRationalCoreBasis_polytime.comp hbits
  have hD : ComputableInPolyTime
      (fun p : ℕ => responseSourceBasisDenominator (responseRationalCoreBasis (p + 13)))
      encUnary encNat := by
    have hden (i : Fin 8) (j : Fin 2) :
        ComputableInPolyTime
          (fun W : Matrix (Fin 8) (Fin 2) GaussianRat => (W i j).re.den * (W i j).im.den)
          (encFinMat 8 2 encGaussianRat) encNat :=
      ComputableInPolyTime.binary_mul'
        (ComputableInPolyTime.rat_den.comp (gaussianRat_re_polytime.comp (encFinMat_apply_polytime encGaussianRat i j 0)))
        (ComputableInPolyTime.rat_den.comp (gaussianRat_im_polytime.comp (encFinMat_apply_polytime encGaussianRat i j 0)))
    have hprod : ComputableInPolyTime responseSourceBasisDenominator (encFinMat 8 2 encGaussianRat) encNat := by
      unfold responseSourceBasisDenominator
      have hrow (i : Fin 8) : ComputableInPolyTime
          (fun W : Matrix (Fin 8) (Fin 2) GaussianRat => ∏ j : Fin 2, (W i j).re.den * (W i j).im.den)
          (encFinMat 8 2 encGaussianRat) encNat := by
        simp only [Fin.prod_univ_two]
        exact ComputableInPolyTime.binary_mul' (hden i 0) (hden i 1)
      have hfin : ∀ s : Finset (Fin 8), ComputableInPolyTime
          (fun W : Matrix (Fin 8) (Fin 2) GaussianRat => ∏ i ∈ s, ∏ j : Fin 2, (W i j).re.den * (W i j).im.den)
          (encFinMat 8 2 encGaussianRat) encNat := by
        intro s; classical
        induction s using Finset.induction_on with
        | empty => simpa using ComputableInPolyTime.const (1 : ℕ)
        | insert i s hi ih =>
          simpa only [Finset.prod_insert hi] using ComputableInPolyTime.binary_mul' (hrow i) ih
      exact hfin Finset.univ
    exact hprod.comp hW
  have hscale : ComputableInPolyTime
      (fun p : ℕ =>
        let bits := p + 13
        let D := responseSourceBasisDenominator (responseRationalCoreBasis bits)
        let Rden := ((sparseNeumannStep (sparseParFun p))^[responseInverseSteps responseInverseScale bits]
          (matToSparseTable 0, 1)).2
        (1 / ((responseInverseScale : ℚ) * (D : ℚ) ^ 2)) *
          ((responseInverseScale * 2 ^ bits : ℕ) : ℚ) / (Rden : ℚ) / (D : ℚ) ^ 2)
      encUnary encRat := by
    have hDQ := ComputableInPolyTime.rat_natCast.comp hD
    have hD2 := ComputableInPolyTime.rat_mul' hDQ hDQ
    have hRden := ComputableInPolyTime.rat_natCast.comp
      ((ComputableInPolyTime.snd encSparseTable encNat).comp sparseNeumannIter_polytime)
    have hbdQ := ComputableInPolyTime.rat_natCast.comp
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const responseInverseScale)
        (ComputableInPolyTime.binary_two_pow.comp hbits))
    have h1 := ComputableInPolyTime.rat_div' (ComputableInPolyTime.const (1 : ℚ))
      (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (responseInverseScale : ℚ)) hD2)
    have h2 := ComputableInPolyTime.rat_div' (ComputableInPolyTime.rat_mul' h1 hbdQ) hRden
    exact (ComputableInPolyTime.rat_div' h2 hD2).of_enc_eq fun p => congrArg encRat (by
      simp only [pow_two, Function.comp_apply])
  have hmat : ComputableInPolyTime
      (fun p : ℕ => Matrix.of fun a b : Fin 24 =>
        let bits := p + 13
        let D := responseSourceBasisDenominator (responseRationalCoreBasis bits)
        let R := (sparseNeumannStep (sparseParFun p))^[responseInverseSteps responseInverseScale bits]
          (matToSparseTable 0, 1)
        let sc := (1 / ((responseInverseScale : ℚ) * (D : ℚ) ^ 2)) *
          ((responseInverseScale * 2 ^ bits : ℕ) : ℚ) / (R.2 : ℚ) / (D : ℚ) ^ 2
        let B := matToSparseTable (responseIntegerSourceFromBasis
          (responseSourceBasisNumerator (responseRationalCoreBasis bits)))
        gaussianRatScale sc (gaussianIntRat ((List.range sparseRows).foldl (sparseDotStep (a.val, b.val) (B, R.1)) 0)))
      encUnary (encFinMat 24 24 encGaussianRat) := by
    apply encFinMat_of_polytime; intro a b
    exact (gaussianRatScale' hscale (gaussianIntRat_polytime.comp (sparseDot_polytime a b))).of_enc_eq
      fun _ => congrArg encGaussianRat
        (congrArg (gaussianRatScale _)
          (congrArg gaussianIntRat (list_foldl_congr (List.range sparseRows) _ _ 0 fun _ _ => rfl)))
  refine hmat.of_enc_eq fun p => congrArg (encFinMat 24 24 encGaussianRat) ?_
  ext a b : 1
  simp only [responseSparseRationalGram, responseSparseRationalInverseAction,
    eagerFiniteMatrix_eq, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, Function.comp_apply, responseInverseScale, sparseParFun]
  set bits := p + 13
  set W := responseRationalCoreBasis bits
  set D := responseSourceBasisDenominator W
  set B := responseIntegerSourceFromBasis (responseSourceBasisNumerator W)
  set steps := responseInverseSteps 128 bits
  have hiter_eq := sparseNeumannStep_iterate bits B steps
  dsimp only at hiter_eq
  rw [hiter_eq]
  dsimp only
  set R := responseSparseNeumannAction bits 128 B steps
  have hfold_eq : (List.range sparseRows).foldl (sparseDotStep (a.val, b.val) (matToSparseTable B, matToSparseTable R.1)) 0 =
      ∑ i : Fin 65472, (⟨(B i a).re, -(B i a).im⟩ : GaussianInt) * R.1 i b := by
    have h (l : List ℕ) (init : GaussianInt) :
        l.foldl (sparseDotStep (a.val, b.val) (matToSparseTable B, matToSparseTable R.1)) init =
        init + (l.map fun i =>
          (⟨(sparseTableGet (matToSparseTable B) i a.val).re,
            -(sparseTableGet (matToSparseTable B) i a.val).im⟩ : GaussianInt) *
          sparseTableGet (matToSparseTable R.1) i b.val).sum := by
      induction l generalizing init with
      | nil => simp
      | cons x l ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, sparseDotStep, add_assoc]
    rw [h, zero_add]
    have hrange : List.range sparseRows = (List.finRange 65472).map Fin.val := by
      apply List.ext_getElem (by rw [List.length_range, sparseRows_eq, List.length_map, List.length_finRange])
      intro i hi _
      rw [List.getElem_range, List.getElem_map, List.getElem_finRange]
      rfl
    rw [hrange, List.map_map, list_sum_map_finRange]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_apply, sparseTableGet_matToSparseTable]
  rw [hfold_eq]
  have hV_eq (i : Fin 65472) :
      responseRationalSourceFromBasis W i a = gaussianRatScale (1 / (D : ℚ) ^ 2) (gaussianIntRat (B i a)) := by
    apply gaussianRatComplex.injective
    have h1 := congrFun (congrFun (responseIntegerSourceFromBasis_exact W) i) a
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at h1
    have hDpos : (D : ℂ) ≠ 0 := by exact_mod_cast (responseSourceBasisDenominator_pos W).ne'
    rw [gaussianRatComplex_scale, gaussianRatComplex_of_gaussianInt, h1]
    push_cast; field_simp [hDpos]; rfl
  have hterm_gen : ∀ (s d : ℚ) (x y : GaussianInt),
      star (gaussianRatScale (1 / d ^ 2) (gaussianIntRat x)) *
        gaussianRatScale s (gaussianIntRat y) =
      gaussianRatScale (s / d ^ 2) (gaussianIntRat ((⟨x.re, -x.im⟩ : GaussianInt) * y)) := by
    intro s d x y
    ext <;> simp [gaussianRatScale, gaussianIntRat] <;> ring
  rw [Finset.sum_congr rfl fun i _ => by rw [hV_eq i, hterm_gen]]
  have hscale_sum : ∀ {n : ℕ} (r : ℚ) (f : Fin n → GaussianInt) (s : Finset (Fin n)),
      (∑ i ∈ s, gaussianRatScale r (gaussianIntRat (f i))) =
      gaussianRatScale r (gaussianIntRat (∑ i ∈ s, f i)) := by
    intro n r f s; classical
    induction s using Finset.induction_on with
    | empty => ext <;> simp [gaussianRatScale, gaussianIntRat]
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, ih]
      ext <;> simp [gaussianRatScale, gaussianIntRat] <;> ring
  rw [hscale_sum]

/-! ## Section 5: `responseRationalCalibration` -/

private lemma roundDyadicRat_clamped_length (p : ℕ) (q : ℚ) :
    (encRat (clampCoordinate (1 / 2 ^ 20) (roundDyadicRat (p + 3) q))).length ≤ 3 * (p + 25) + 10 := by
  let r : ℚ := 1 / 2 ^ 20
  let x := roundDyadicRat (p + 3) q
  let y := clampCoordinate r x
  have hy_abs : |y| ≤ r := by
    unfold y clampCoordinate
    have hr : 0 ≤ r := by dsimp [r]; positivity
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hden : y.den ≤ 2 ^ (max 20 (p + 3)) := by
    unfold y clampCoordinate
    by_cases h1 : x ≤ r
    · rw [min_eq_right h1]
      by_cases h2 : -r ≤ x
      · rw [max_eq_right h2]
        have hx : x = (⌊(2 : ℚ) ^ (p + 3) * q⌋ : ℚ) / 2 ^ (p + 3) := rfl
        have hdiv : x = Rat.divInt ⌊(2 : ℚ) ^ (p + 3) * q⌋ ((2 : ℕ) ^ (p + 3)) := by
          rw [hx, Rat.divInt_eq_div]; push_cast; rfl
        rw [hdiv]
        exact (Rat.den_divInt_le _ _ (by positivity)).trans
          (by simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (le_max_right 20 (p + 3)))
      · rw [max_eq_left (le_of_not_ge h2)]
        have hneg : (-r).den = 2 ^ 20 := by dsimp [r]; norm_num
        rw [hneg]; exact Nat.pow_le_pow_right (by decide) (le_max_left 20 (p + 3))
    · rw [min_eq_left (le_of_not_ge h1), max_eq_right (by dsimp [r]; norm_num)]
      have hpos : r.den = 2 ^ 20 := by dsimp [r]; norm_num
      rw [hpos]; exact Nat.pow_le_pow_right (by decide) (le_max_left 20 (p + 3))
  have hnum : y.num.natAbs ≤ 2 ^ (max 20 (p + 3)) := by
    have h1 : |y| ≤ 1 := hy_abs.trans (by dsimp [r]; norm_num)
    have h2 : (y.num.natAbs : ℚ) ≤ (y.den : ℚ) := by
      have h3 : |(y.num : ℚ)| / (y.den : ℚ) ≤ 1 := by
        rw [← abs_of_pos (Nat.cast_pos.mpr y.den_pos : (0 : ℚ) < y.den), ← abs_div, Rat.num_div_den]
        exact h1
      have h4 : |(y.num : ℚ)| ≤ (y.den : ℚ) :=
        (div_le_one (Nat.cast_pos.mpr y.den_pos : (0 : ℚ) < y.den)).mp h3
      rwa [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast] at h4
    exact (by exact_mod_cast h2 : y.num.natAbs ≤ y.den).trans hden
  have hmax : max 20 (p + 3) ≤ p + 23 := by omega
  have hsz : (2 ^ (max 20 (p + 3))).size ≤ p + 24 :=
    Nat.size_le.mpr (Nat.pow_lt_pow_right (by decide) (by omega))
  exact (length_encRat_le y hnum hden).trans (by omega)

theorem responseRationalCalibration_polytime :
    ComputableInPolyTime (fun p : ℕ × (Fin 9 → ℚ) => responseRationalCalibration p.1 p.2)
      (encPair encUnary (encFinFun 9 encRat)) (encFinFun 12 encRat) := by
  let E0 := encPair encUnary (encFinFun 9 encRat)
  have hp := ComputableInPolyTime.fst encUnary (encFinFun 9 encRat)
  have ht := ComputableInPolyTime.snd encUnary (encFinFun 9 encRat)
  have hG : ComputableInPolyTime
      (fun q : ℕ × (Fin 9 → ℚ) => responseSparseRationalGram responseInverseScale (q.1 + 64))
      E0 (encFinMat 24 24 encGaussianRat) :=
    responseSparseRationalGram_polytime.comp (by fun_prop)
  -- Precompute the `9 × 12 × 12` rational forms as a parameter? Even simpler: pass `(p, G, t)` as parameter!
  let calStep (par : (ℕ × Matrix (Fin 24) (Fin 24) GaussianRat) × (Fin 9 → ℚ)) (x : Fin 9 → ℚ) : Fin 9 → ℚ :=
    let p := par.1.1
    let G := par.1.2
    let t := par.2
    let z := responseRationalChartPoint x
    let d (a : Fin 9) : ℚ := t a - ∑ j : Fin 12, ∑ k : Fin 12, responseRationalForms G a j k * (z j * z k)
    let y (i : Fin 9) : ℚ := x i + ∑ a : Fin 9, responseRationalChartInverse i a * d a
    fun i => clampCoordinate (1 / 2 ^ 20) (roundDyadicRat (p + 3) (y i))
  have hcal_iter : ∀ p t k,
      (calStep ((p, responseSparseRationalGram responseInverseScale (p + 64)), t))^[k] 0 =
        responseRationalCalibrationIterate (responseRationalCalibrationMap (p + 64) t) (1 / 2 ^ 20) (p + 3) k := by
    intro p t k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      simp only [responseRationalCalibrationIterate, responseRationalCalibrationMap, calStep,
        eagerFiniteVector_eq]
  have hchartPt : ComputableInPolyTime responseRationalChartPoint
      (encFinFun 9 encRat) (encFinFun 12 encRat) := by
    apply encFinFun_ofFn_polytime; intro j
    unfold responseRationalChartPoint
    refine ComputableInPolyTime.rat_add' (ComputableInPolyTime.const _)
      (finSum_rat_polytime fun k => ?_)
    by_cases h : responseFree k = j
    · simpa only [h, ↓reduceIte] using encFinFun_apply_polytime encRat k 0
    · simpa only [h, ↓reduceIte] using ComputableInPolyTime.const (0 : ℚ)
  have hform (a : Fin 9) (j k : Fin 12) :
      ComputableInPolyTime (fun G : Matrix (Fin 24) (Fin 24) GaussianRat => responseRationalForms G a j k)
        (encFinMat 24 24 encGaussianRat) encRat := by
    unfold responseRationalForms responseRationalPauliForm
    have hz : ComputableInPolyTime
        (fun G : Matrix (Fin 24) (Fin 24) GaussianRat =>
          gaussianRatScale (1 / 4) (∑ u : Fin 4,
            gaussianIntRat (responsePauliTraceCoefficient a u) *
              G (responseGramIndex ⟨j.val % 6, Nat.mod_lt _ (by decide)⟩ (responsePauliTraceColumn a u))
                (responseGramIndex ⟨k.val % 6, Nat.mod_lt _ (by decide)⟩ u)))
        (encFinMat 24 24 encGaussianRat) encGaussianRat :=
      gaussianRatScale' (ComputableInPolyTime.const (1 / 4 : ℚ))
        (finSum_gaussianRat_polytime fun u => gaussianRat_mul'
          (ComputableInPolyTime.const (gaussianIntRat (responsePauliTraceCoefficient a u)))
          (encFinMat_apply_polytime encGaussianRat _ _ 0))
    dsimp only
    split_ifs
    · exact gaussianRat_re_polytime.comp hz
    · exact ComputableInPolyTime.rat_neg.comp (gaussianRat_im_polytime.comp hz)
    · exact gaussianRat_im_polytime.comp hz
    · exact gaussianRat_re_polytime.comp hz
  have hstep : ComputableInPolyTime
      (fun q : ((ℕ × Matrix (Fin 24) (Fin 24) GaussianRat) × (Fin 9 → ℚ)) × (Fin 9 → ℚ) =>
        calStep q.1 q.2)
      (encPair (encPair (encPair encUnary (encFinMat 24 24 encGaussianRat)) (encFinFun 9 encRat))
        (encFinFun 9 encRat))
      (encFinFun 9 encRat) := by
    let E := encPair (encPair (encPair encUnary (encFinMat 24 24 encGaussianRat)) (encFinFun 9 encRat))
      (encFinFun 9 encRat)
    have hP := (ComputableInPolyTime.fst
      (encPair (encPair encUnary (encFinMat 24 24 encGaussianRat)) (encFinFun 9 encRat))
      (encFinFun 9 encRat)).fst'.fst'
    have hGm := (ComputableInPolyTime.fst
      (encPair (encPair encUnary (encFinMat 24 24 encGaussianRat)) (encFinFun 9 encRat))
      (encFinFun 9 encRat)).fst'.snd'
    have hT := (ComputableInPolyTime.fst
      (encPair (encPair encUnary (encFinMat 24 24 encGaussianRat)) (encFinFun 9 encRat))
      (encFinFun 9 encRat)).snd'
    have hX := ComputableInPolyTime.snd
      (encPair (encPair encUnary (encFinMat 24 24 encGaussianRat)) (encFinFun 9 encRat))
      (encFinFun 9 encRat)
    have hZ := hchartPt.comp hX
    have hd (a : Fin 9) : ComputableInPolyTime
        (fun q : ((ℕ × Matrix (Fin 24) (Fin 24) GaussianRat) × (Fin 9 → ℚ)) × (Fin 9 → ℚ) =>
          q.1.2 a - ∑ j : Fin 12, ∑ k : Fin 12,
            responseRationalForms q.1.1.2 a j k * (responseRationalChartPoint q.2 j * responseRationalChartPoint q.2 k))
        E encRat :=
      (ComputableInPolyTime.rat_sub'
        ((encFinFun_apply_polytime encRat a 0).comp hT)
        (finSum_rat_polytime fun j => finSum_rat_polytime fun k =>
          ComputableInPolyTime.rat_mul'
            ((hform a j k).comp hGm)
            (ComputableInPolyTime.rat_mul'
              ((encFinFun_apply_polytime encRat j 0).comp hZ)
              ((encFinFun_apply_polytime encRat k 0).comp hZ)))).of_enc_eq fun _ => congrArg encRat rfl
    have hp3 : ComputableInPolyTime
        (fun q : ((ℕ × Matrix (Fin 24) (Fin 24) GaussianRat) × (Fin 9 → ℚ)) × (Fin 9 → ℚ) => q.1.1.1 + 3)
        E encUnary :=
      ComputableInPolyTime.unary_add' hP (ComputableInPolyTime.const 3)
    apply encFinFun_ofFn_polytime; intro i
    have hy := ComputableInPolyTime.rat_add'
      ((encFinFun_apply_polytime encRat i 0).comp hX)
      (finSum_rat_polytime fun a =>
        ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const (responseRationalChartInverse i a)) (hd a))
    exact (clampCoordinate_rat_polytime.comp
      ((ComputableInPolyTime.const ((1 : ℚ) / 2 ^ 20)).prod
        (roundDyadicRat_polytime'.comp (hp3.prod hy)))).of_enc_eq fun _ => congrArg encRat rfl
  have hiter : ComputableInPolyTime
      (fun q : ℕ × (Fin 9 → ℚ) =>
        (calStep ((q.1, responseSparseRationalGram responseInverseScale (q.1 + 64)), q.2))^[q.1 + 1] 0)
      E0 (encFinFun 9 encRat) := by
    refine ComputableInPolyTime.iterateWith ((hp.prod hG).prod ht) (by fun_prop : ComputableInPolyTime (fun q : ℕ × (Fin 9 → ℚ) => q.1 + 1) E0 encUnary)
      (ComputableInPolyTime.const (0 : Fin 9 → ℚ)) hstep
      (bound := fun q => 9 * (2 * (3 * (q.1 + 25) + 10) + 1))
      (by
        refine PolyBounded.of_forall_le 10000 1 fun q => ?_
        have hlen_p : q.1 ≤ (E0 q).length := by
          have := length_le_encPair_left encUnary (encFinFun 9 encRat) q
          simpa only [encUnary_apply, List.length_replicate] using this
        simp only [pow_one]; omega)
      ?_
    intro q i hi
    cases i with
    | zero =>
      refine (length_encFinFun_le encRat (0 : Fin 9 → ℚ) (M := 10) fun _ => by
        change (encRat 0).length ≤ 10; rw [length_encRat]; decide).trans (by omega)
    | succ i =>
      rw [Function.iterate_succ_apply']
      refine length_encFinFun_le encRat _ (M := 3 * (q.1 + 25) + 10) fun j => ?_
      exact roundDyadicRat_clamped_length q.1 _
  exact (hchartPt.comp hiter).of_enc_eq fun q => congrArg (encFinFun 12 encRat) (by
    unfold responseRationalCalibration; rw [Function.comp_apply, hcal_iter])

end QMA1D.Part2
