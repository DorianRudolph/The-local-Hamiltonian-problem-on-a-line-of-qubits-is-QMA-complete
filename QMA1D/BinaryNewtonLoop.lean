import QMA1D.BinaryGaussianMatrixEntries
import QMA1D.BinaryNeumannLoop
import QMA1D.GaussianNewtonBits

/-! A charged binary evaluation of the packed matrix Newton recurrence. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def binaryNewtonStep {n : ℕ} (C : Matrix (Fin n) (Fin n) BinaryGaussianInteger)
    (d : List Bool) (S : BinaryNeumannState n n) : BinaryNeumannState n n × ℕ :=
  let D2 := binaryMultiplyColumns S.den S.den
  let dD2 := binaryMultiplyColumns d D2.1
  let triple := binaryMultiplyColumns [true,true] dD2.1
  let dD3 := binaryMultiplyColumns dD2.1 S.den
  let H := binaryGaussianMatrixMultiply S.num S.num
  let J := binaryGaussianMatrixMultiply C H.1
  let K := binaryGaussianMatrixMultiply S.num J.1
  let Y := binaryGaussianMatrixScale triple.1 S.num
  let X := binaryGaussianMatrixSub Y.1 K.1
  (⟨X.1,binaryCanonicalWord (false::dD3.1)⟩,
    D2.2+dD2.2+triple.2+dD3.2+H.2+J.2+K.2+Y.2+X.2+dD3.1.length+8)

private theorem binaryNewtonStep_exact {n : ℕ} (C : Matrix (Fin n) (Fin n) BinaryGaussianInteger)
    (d : List Bool) (S : BinaryNeumannState n n) :
    let T := (binaryNewtonStep C d S).1
    (T.num.map BinaryGaussianInteger.value,binaryValueLE T.den)=
      gaussianNewtonStep (C.map BinaryGaussianInteger.value) (binaryValueLE d)
        (S.num.map BinaryGaussianInteger.value,binaryValueLE S.den) := by
  apply Prod.ext
  · simp only [binaryNewtonStep,binaryGaussianMatrixSub_exact,binaryGaussianMatrixScale_exact,
      binaryGaussianMatrixMultiply_exact,binaryMultiplyColumns_value,gaussianNewtonStep,eagerFiniteMatrix_eq,pow_two]
    rw [show binaryValueLE [true,true]=3 from rfl,← Nat.mul_assoc]
  · simp only [binaryNewtonStep,binaryCanonicalWord_value,binaryMultiplyColumns_value,gaussianNewtonStep,
      binaryValueLE,Bool.toNat_false,zero_add]
    ring

private theorem binaryMultiplyUniform_cost (xs ys : List Bool) (w : ℕ) (hx : xs.length≤w) (hy : ys.length≤w) :
    (binaryMultiplyColumns xs ys).1.length≤3*w ∧ (binaryMultiplyColumns xs ys).2≤2+w*(24*w+8) := by
  obtain ⟨hl,hc⟩ := binaryMultiplyColumns_size_cost xs ys
  have h := Nat.mul_le_mul hy (show 8*xs.length+16*ys.length+8≤24*w+8 by omega)
  exact ⟨hl.trans (by omega),hc.trans (by omega)⟩

def binaryNewtonStepBudget (n w : ℕ) : ℕ :=
  let b := 27*(w+n+2)
  let e := 3*b+1+n
  4*(2+b*(24*b+8)) + 3*n*n*(2+n*binaryGaussianDotWork b n) +
    n*n*(4*(2+b*(24*b+8))+144*b+21) + n*n*(50*e+25)+3*b+8

private theorem binaryNewtonStep_cost {n : ℕ} (C : Matrix (Fin n) (Fin n) BinaryGaussianInteger)
    (d : List Bool) (S : BinaryNeumannState n n) (w : ℕ) (hd : d.length≤w) (hD : S.den.length≤w)
    (hC : ∀ i j, (C i j).fits w) (hS : ∀ i j, (S.num i j).fits w) :
    (binaryNewtonStep C d S).2≤binaryNewtonStepBudget n w := by
  let b := 27*(w+n+2)
  let e := 3*b+1+n
  have hwb : w≤b := by unfold b; omega
  have hbe : b≤e := by unfold e; omega
  let D2 := binaryMultiplyColumns S.den S.den
  let dD2 := binaryMultiplyColumns d D2.1
  let dD3 := binaryMultiplyColumns dD2.1 S.den
  let triple := binaryMultiplyColumns [true,true] dD2.1
  have hD2 : D2.1.length≤3*w := (binaryMultiplyUniform_cost S.den S.den w hD hD).1
  have hD2c := (binaryMultiplyUniform_cost S.den S.den b (hD.trans hwb) (hD.trans hwb)).2
  have hD3 : dD2.1.length≤9*w := by
    have h := (binaryMultiplyUniform_cost d D2.1 (3*w) (hd.trans (by omega)) hD2).1
    change dD2.1.length≤3*(3*w) at h
    omega
  obtain ⟨_,hD3c⟩ := binaryMultiplyUniform_cost d D2.1 b (hd.trans hwb) (hD2.trans (by unfold b; omega))
  obtain ⟨hDc,hDc'⟩ := binaryMultiplyUniform_cost dD2.1 S.den b (hD3.trans (by unfold b; omega)) (hD.trans hwb)
  have hTri : triple.1.length≤b := by
    have h := (binaryMultiplyUniform_cost [true,true] dD2.1 (9*w+2) (by simp) (hD3.trans (Nat.le_add_right _ _))).1
    change triple.1.length≤3*(9*w+2) at h
    unfold b
    omega
  have hTc := (binaryMultiplyUniform_cost [true,true] dD2.1 b (by unfold b; simp; omega) (hD3.trans (by unfold b; omega))).2
  let H := binaryGaussianMatrixMultiply S.num S.num
  let J := binaryGaussianMatrixMultiply C H.1
  let K := binaryGaussianMatrixMultiply S.num J.1
  let Y := binaryGaussianMatrixScale triple.1 S.num
  let X := binaryGaussianMatrixSub Y.1 K.1
  have hS' i j : (S.num i j).fits b := ⟨(hS i j).1.trans hwb,(hS i j).2.trans hwb⟩
  have hC' i j : (C i j).fits b := ⟨(hC i j).1.trans hwb,(hC i j).2.trans hwb⟩
  obtain ⟨hH,_⟩ := binaryGaussianMatrixMultiply_size_cost S.num S.num w hS hS
  have hH' i j : (H.1 i j).fits b := by
    have h : 3*w+1+n≤b := by unfold b; omega
    exact ⟨(hH i j).1.trans h,(hH i j).2.trans h⟩
  have hHc := (binaryGaussianMatrixMultiply_size_cost S.num S.num b hS' hS').2
  have hC'' i j : (C i j).fits (3*w+1+n) := ⟨(hC i j).1.trans (by omega),(hC i j).2.trans (by omega)⟩
  obtain ⟨hJ,_⟩ := binaryGaussianMatrixMultiply_size_cost C H.1 (3*w+1+n) hC'' hH
  have hJ' i j : (J.1 i j).fits b := by
    have h : 3*(3*w+1+n)+1+n≤b := by unfold b; omega
    exact ⟨(hJ i j).1.trans h,(hJ i j).2.trans h⟩
  have hJc := (binaryGaussianMatrixMultiply_size_cost C H.1 b hC' hH').2
  obtain ⟨hK,hKc⟩ := binaryGaussianMatrixMultiply_size_cost S.num J.1 b hS' hJ'
  obtain ⟨hY,hYc⟩ := binaryGaussianMatrixScale_size_cost triple.1 S.num b hTri hS'
  have hY' i j : (Y.1 i j).fits e := ⟨(hY i j).1.trans (Nat.le_add_right _ _),(hY i j).2.trans (Nat.le_add_right _ _)⟩
  have hXc := (binaryGaussianMatrixSub_size_cost Y.1 K.1 e hY' hK).2
  change D2.2+dD2.2+triple.2+dD3.2+H.2+J.2+K.2+Y.2+X.2+dD3.1.length+8≤
    4*(2+b*(24*b+8))+3*n*n*(2+n*binaryGaussianDotWork b n)+
      n*n*(4*(2+b*(24*b+8))+144*b+21)+n*n*(50*e+25)+3*b+8
  rw [show 3*n*n*(2+n*binaryGaussianDotWork b n)=3*(n*n*(2+n*binaryGaussianDotWork b n)) by ring]
  change D2.2≤2+b*(24*b+8) at hD2c
  change dD2.2≤2+b*(24*b+8) at hD3c
  change triple.2≤2+b*(24*b+8) at hTc
  change dD3.2≤2+b*(24*b+8) at hDc'
  change dD3.1.length≤3*b at hDc
  change H.2≤n*n*(2+n*binaryGaussianDotWork b n) at hHc
  change J.2≤n*n*(2+n*binaryGaussianDotWork b n) at hJc
  change K.2≤n*n*(2+n*binaryGaussianDotWork b n) at hKc
  change Y.2≤n*n*(4*(2+b*(24*b+8))+144*b+21) at hYc
  change X.2≤n*n*(50*e+25) at hXc
  omega

def binaryNewtonLoop {n : ℕ} (C : Matrix (Fin n) (Fin n) BinaryGaussianInteger) (d : List Bool) :
    ℕ → BinaryNeumannState n n × ℕ
  | 0 => (⟨Matrix.of fun i j => BinaryGaussianInteger.fromWord (if i=j then [true] else []),[true]⟩,n*n+1)
  | k+1 =>
    let S := binaryNewtonLoop C d k
    let T := binaryNewtonStep C d S.1
    (T.1,S.2+T.2+1)

theorem binaryNewtonLoop_exact {n : ℕ} (C : Matrix (Fin n) (Fin n) BinaryGaussianInteger) (d : List Bool) (k : ℕ) :
    let S := (binaryNewtonLoop C d k).1
    (S.num.map BinaryGaussianInteger.value,binaryValueLE S.den)=
      gaussianNewtonPacked (C.map BinaryGaussianInteger.value) (binaryValueLE d) k := by
  induction k with
  | zero =>
    apply Prod.ext
    · ext i j : 1
      simp only [binaryNewtonLoop,gaussianNewtonPacked,Matrix.map_apply,Matrix.of_apply,Matrix.one_apply]
      split <;> rfl
    · rfl
  | succ k ih =>
    exact (binaryNewtonStep_exact C d (binaryNewtonLoop C d k).1).trans (congrArg (gaussianNewtonStep _ _) ih)

theorem binaryNewtonLoop_fits_of_magnitude {n : ℕ} (C : Matrix (Fin n) (Fin n) BinaryGaussianInteger)
    (d : List Bool) (p k : ℕ) (hd : binaryValueLE d≤2^p) (hn : n≤2^p)
    (hC : ∀ i j, gaussianIntegerMagnitude (C i j).value≤2^p) :
    let S := (binaryNewtonLoop C d k).1
    let w := (4*p+4)*4^k+1
    S.den.length≤w ∧ ∀ i j, (S.num i j).fits w := by
  let S := (binaryNewtonLoop C d k).1
  let w := (4*p+4)*4^k+1
  obtain ⟨hbD,hbNum⟩ := gaussianNewtonPacked_operand_bits (C.map BinaryGaussianInteger.value) (binaryValueLE d) p k hn hd hC
  have he := binaryNewtonLoop_exact C d k
  have hf := congrArg Prod.fst he
  have hd' := congrArg Prod.snd he
  have hStrict : (2 : ℕ)^((4*p+4)*4^k)<2^w := Nat.pow_lt_pow_right (by decide) (by unfold w; omega)
  have hDen : binaryValueLE S.den<2^w := by
    change binaryValueLE S.den=_ at hd'
    rw [hd']
    exact hbD.trans_lt hStrict
  have hVal (i j) : gaussianIntegerMagnitude (S.num i j).value<2^w := by
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) GaussianInt => A i j) hf
    change (S.num i j).value=_ at h
    rw [h]
    exact (hbNum i j).trans_lt hStrict
  cases k with
  | zero =>
    refine ⟨by change 1≤(4*p+4)*4^0+1; omega,fun i j => ?_⟩
    change (BinaryGaussianInteger.fromWord (if i=j then [true] else [])).fits _
    dsimp only [BinaryGaussianInteger.fits,BinaryGaussianInteger.fromWord]
    split <;> simp
  | succ k =>
    let T := (binaryNewtonLoop C d k).1
    let D2 := (binaryMultiplyColumns T.den T.den).1
    let D3 := (binaryMultiplyColumns (binaryMultiplyColumns d D2).1 T.den).1
    refine ⟨?_,fun i j => ?_⟩
    · change (binaryCanonicalWord (false::D3)).length≤w
      change binaryValueLE (binaryCanonicalWord (false::D3))<2^w at hDen
      exact binaryCanonicalWord_fits (by simpa only [binaryCanonicalWord_value] using hDen)
    · let W := (binaryGaussianMatrixMultiply C (binaryGaussianMatrixMultiply T.num T.num).1).1
      let K := (binaryGaussianMatrixMultiply T.num W).1
      let V := (binaryGaussianMatrixScale (binaryMultiplyColumns [true,true] (binaryMultiplyColumns d D2).1).1 T.num).1
      let y := ((V i j).add (K i j).negate).1
      have hy : S.num i j=y.canonical := by
        simp only [S,binaryNewtonLoop,binaryNewtonStep,binaryGaussianMatrixSub_entry]
        rfl
      have h := hVal i j
      rw [hy,BinaryGaussianInteger.canonical_value] at h
      rw [hy]
      have hn (a : BinaryInteger) : a.value.natAbs=binaryValueLE a.magnitude := by
        unfold BinaryInteger.value
        split <;> simp
      simp only [gaussianIntegerMagnitude,BinaryGaussianInteger.value,hn] at h
      have hR : binaryValueLE y.re.magnitude<2^w := by omega
      have hI : binaryValueLE y.im.magnitude<2^w := by omega
      exact ⟨binaryCanonicalWord_fits hR,binaryCanonicalWord_fits hI⟩

private theorem binaryNewtonBudget_mono (n : ℕ) {u v : ℕ} (h : u≤v) :
    binaryNewtonStepBudget n u≤binaryNewtonStepBudget n v := by
  unfold binaryNewtonStepBudget binaryGaussianDotWork
  dsimp only
  gcongr

theorem binaryNewtonLoop_cost {n : ℕ} (C : Matrix (Fin n) (Fin n) BinaryGaussianInteger) (d : List Bool)
    (p k : ℕ) (hD : d.length≤p) (hd : binaryValueLE d≤2^p) (hn : n≤2^p)
    (hC : ∀ i j, (C i j).fits p ∧ gaussianIntegerMagnitude (C i j).value≤2^p) :
    let w := (4*p+4)*4^k+1
    (binaryNewtonLoop C d k).2≤n*n+1+k*(binaryNewtonStepBudget n w+1) := by
  induction k with
  | zero => simp [binaryNewtonLoop]
  | succ k ih =>
    let w := (4*p+4)*4^k+1
    let W := (4*p+4)*4^(k+1)+1
    have hw : p≤w := by
      have h := Nat.le_mul_of_pos_right (4*p+4) (by positivity : 0<(4:ℕ)^k)
      unfold w
      omega
    have hW : w≤W := by
      unfold w W
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))) 1
    let S := (binaryNewtonLoop C d k).1
    obtain ⟨hDen,hS⟩ := binaryNewtonLoop_fits_of_magnitude C d p k hd hn (fun i j => (hC i j).2)
    have hStep := binaryNewtonStep_cost C d S w (hD.trans hw) hDen
      (fun i j => ⟨(hC i j).1.1.trans hw,(hC i j).1.2.trans hw⟩) hS
    have hBudget := binaryNewtonBudget_mono n hW
    have hOld := ih.trans (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.add_le_add_right hBudget 1)) (n*n+1))
    change (binaryNewtonLoop C d k).2+(binaryNewtonStep C d S).2+1≤n*n+1+(k+1)*(binaryNewtonStepBudget n W+1)
    rw [Nat.add_mul,one_mul]
    omega

theorem binaryNewtonLoop_polynomial_cost {n : ℕ} (C : Matrix (Fin n) (Fin n) BinaryGaussianInteger) (d : List Bool)
    (p h offset : ℕ) (hD : d.length≤p) (hd : binaryValueLE d≤2^p) (hn : n≤2^p)
    (hC : ∀ i j, (C i j).fits p ∧ gaussianIntegerMagnitude (C i j).value≤2^p) :
    let b := (4*p+4)*4^offset
    (binaryNewtonLoop C d (h.log2+offset)).2≤n*n+1+(h+offset)*(binaryNewtonStepBudget n (b*h^2+b+1)+1) := by
  intro b
  have hK : h.log2+offset≤h+offset := Nat.add_le_add_right (Nat.log2_le_self _) _
  have hW := gaussianNewtonPacked_polynomial_bits p h offset
  have hN := binaryNewtonBudget_mono n (Nat.add_le_add_right hW 1)
  exact (binaryNewtonLoop_cost C d p (h.log2+offset) hD hd hn hC).trans
    (Nat.add_le_add_left (Nat.mul_le_mul hK (Nat.add_le_add_right hN 1)) _)

end QMA1D
