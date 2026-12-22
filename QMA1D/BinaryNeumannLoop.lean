import QMA1D.BinaryGaussianMatrix
import QMA1D.BinaryCanonicalWord
import QMA1D.GaussianNeumannBits

/-! A charged binary evaluation of the packed affine recurrence. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private def BinaryGaussianInteger.trim (x : BinaryGaussianInteger) : BinaryGaussianInteger :=
  ⟨{x.re with magnitude := binaryCanonicalWord x.re.magnitude},
   {x.im with magnitude := binaryCanonicalWord x.im.magnitude}⟩

private theorem BinaryGaussianInteger.trim_exact (x : BinaryGaussianInteger) : x.trim.value=x.value := by
  apply Zsqrtd.ext <;> simp only [trim,value,BinaryInteger.value,binaryCanonicalWord_value]

private theorem BinaryGaussianInteger.trim_fits (x : BinaryGaussianInteger) {w : ℕ}
    (h : gaussianIntegerMagnitude x.value<2^w) : x.trim.fits w := by
  have hAbs (a : BinaryInteger) : a.value.natAbs=binaryValueLE a.magnitude := by
    unfold BinaryInteger.value
    split <;> simp
  simp only [gaussianIntegerMagnitude,value,hAbs] at h
  exact ⟨binaryCanonicalWord_fits (by omega),binaryCanonicalWord_fits (by omega)⟩

private def BinaryGaussianInteger.ofWord (d : List Bool) : BinaryGaussianInteger := ⟨⟨false,d⟩,⟨false,[]⟩⟩

private theorem BinaryGaussianInteger.ofWord_exact (d : List Bool) :
    (BinaryGaussianInteger.ofWord d).value=(binaryValueLE d : GaussianInt) := rfl

structure BinaryNeumannState (n m : ℕ) where
  num : Matrix (Fin n) (Fin m) BinaryGaussianInteger
  den : List Bool

private def binaryNeumannStep {n m : ℕ} (Q : Matrix (Fin n) (Fin n) BinaryGaussianInteger)
    (B : Matrix (Fin n) (Fin m) BinaryGaussianInteger) (d : List Bool) (S : BinaryNeumannState n m) :
    BinaryNeumannState n m × ℕ :=
  let M := binaryGaussianMatrixMultiply Q S.num
  let E := eagerFiniteMatrix (Matrix.of fun (i : Fin n) (j : Fin m) =>
    let p := (BinaryGaussianInteger.ofWord S.den).multiply (B i j)
    let z := p.1.add (M.1 i j)
    (z.1.trim,p.2+z.2+z.1.re.magnitude.length+z.1.im.magnitude.length+6))
  let D := binaryMultiplyColumns d S.den
  (⟨Matrix.of fun i j => (E i j).1,binaryCanonicalWord D.1⟩,
    M.2+(∑ i : Fin n, ∑ j : Fin m, (E i j).2)+D.2+D.1.length+4)

private theorem binaryNeumannStep_exact {n m : ℕ} (Q : Matrix (Fin n) (Fin n) BinaryGaussianInteger)
    (B : Matrix (Fin n) (Fin m) BinaryGaussianInteger) (d : List Bool) (S : BinaryNeumannState n m) :
    let T := (binaryNeumannStep Q B d S).1
    T.num.map BinaryGaussianInteger.value=(binaryValueLE S.den : GaussianInt) • B.map BinaryGaussianInteger.value+
      (Q.map BinaryGaussianInteger.value)*(S.num.map BinaryGaussianInteger.value) ∧
    binaryValueLE T.den=binaryValueLE d*binaryValueLE S.den := by
  constructor
  · ext i j : 1
    have h := congrArg (fun A : Matrix (Fin n) (Fin m) GaussianInt => A i j) (binaryGaussianMatrixMultiply_exact Q S.num)
    simp only [Matrix.map_apply] at h
    simp only [binaryNeumannStep,Matrix.map_apply,Matrix.of_apply,eagerFiniteMatrix_apply,BinaryGaussianInteger.trim_exact,
      BinaryGaussianInteger.add_exact,BinaryGaussianInteger.multiply_exact,BinaryGaussianInteger.ofWord_exact,
      Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,h]
  · simp only [binaryNeumannStep,binaryCanonicalWord_value,binaryMultiplyColumns_value]

def binaryNeumannStepBudget (n m w : ℕ) : ℕ :=
  let c := 3*w+1+n
  let a := 4*(2+w*(24*w+8))+144*w+20
  n*m*(2+n*binaryGaussianDotWork w n)+n*m*(a+48*c+18+2*(c+1)+6)+2+w*(24*w+8)+3*w+4

private theorem binaryNeumannStep_cost {n m : ℕ} (Q : Matrix (Fin n) (Fin n) BinaryGaussianInteger)
    (B : Matrix (Fin n) (Fin m) BinaryGaussianInteger) (d : List Bool) (S : BinaryNeumannState n m) (w : ℕ)
    (hQ : ∀ i j, (Q i j).fits w) (hB : ∀ i j, (B i j).fits w) (hd : d.length≤w)
    (hS : ∀ i j, (S.num i j).fits w) (hD : S.den.length≤w) :
    (binaryNeumannStep Q B d S).2≤binaryNeumannStepBudget n m w := by
  let c := 3*w+1+n
  let a := 4*(2+w*(24*w+8))+144*w+20
  obtain ⟨hM,hMC⟩ := binaryGaussianMatrixMultiply_size_cost Q S.num w hQ hS
  have hE (i j) :
      let p := (BinaryGaussianInteger.ofWord S.den).multiply (B i j)
      let z := p.1.add ((binaryGaussianMatrixMultiply Q S.num).1 i j)
      p.2+z.2+z.1.re.magnitude.length+z.1.im.magnitude.length+6≤a+48*c+18+2*(c+1)+6 := by
    intro p z
    have hWord : (BinaryGaussianInteger.ofWord S.den).fits w := ⟨hD,by change 0≤w; exact Nat.zero_le _⟩
    obtain ⟨hP,hPC⟩ := (BinaryGaussianInteger.ofWord S.den).multiply_size_cost (B i j) w hWord (hB i j)
    have hp : p.1.fits c := ⟨hP.1.trans (Nat.le_add_right _ _),hP.2.trans (Nat.le_add_right _ _)⟩
    obtain ⟨hZ,hZC⟩ := p.1.add_size_cost ((binaryGaussianMatrixMultiply Q S.num).1 i j) c hp (hM i j)
    obtain ⟨hR,hI⟩ := hZ
    change p.2≤a at hPC
    change z.2≤48*c+18 at hZC
    change z.1.re.magnitude.length≤c+1 at hR
    change z.1.im.magnitude.length≤c+1 at hI
    omega
  let D := binaryMultiplyColumns d S.den
  have hD₁ : D.1.length≤3*w := (binaryMultiplyColumns_size_cost d S.den).1.trans (by omega)
  have hD₂ : D.2≤2+w*(24*w+8) := by
    have h := (binaryMultiplyColumns_size_cost d S.den).2
    exact h.trans (by
      have hm := Nat.mul_le_mul hD (show 8*d.length+16*S.den.length+8≤24*w+8 by omega)
      omega)
  have hEC : (∑ i : Fin n, ∑ j : Fin m,
      let p := (BinaryGaussianInteger.ofWord S.den).multiply (B i j)
      let z := p.1.add ((binaryGaussianMatrixMultiply Q S.num).1 i j)
      p.2+z.2+z.1.re.magnitude.length+z.1.im.magnitude.length+6)≤n*m*(a+48*c+18+2*(c+1)+6) := by
    calc
      _ ≤ ∑ _ : Fin n, ∑ _ : Fin m, (a+48*c+18+2*(c+1)+6) := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => hE i j
      _ = _ := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin]
        change n*(m*(a+48*c+18+2*(c+1)+6))=n*m*(a+48*c+18+2*(c+1)+6)
        exact (Nat.mul_assoc ..).symm
  dsimp only at hEC
  simp only [binaryNeumannStep,eagerFiniteMatrix_apply,Matrix.of_apply]
  change (binaryGaussianMatrixMultiply Q S.num).2 + _ + D.2 + D.1.length + 4 ≤ _
  change _ ≤ n*m*(2+n*binaryGaussianDotWork w n)+n*m*(a+48*c+18+2*(c+1)+6)+2+w*(24*w+8)+3*w+4
  omega

def binaryNeumannLoop {n m : ℕ} (Q : Matrix (Fin n) (Fin n) BinaryGaussianInteger)
    (B : Matrix (Fin n) (Fin m) BinaryGaussianInteger) (d : List Bool) : ℕ → BinaryNeumannState n m × ℕ
  | 0 => (⟨Matrix.of fun _ _ => BinaryGaussianInteger.ofWord [],[true]⟩,n*m+1)
  | k+1 =>
    let S := binaryNeumannLoop Q B d k
    let T := binaryNeumannStep Q B d S.1
    (T.1,S.2+T.2+1)

theorem binaryNeumannLoop_exact {n m : ℕ} (Q : Matrix (Fin n) (Fin n) BinaryGaussianInteger)
    (B : Matrix (Fin n) (Fin m) BinaryGaussianInteger) (d : List Bool) (k : ℕ) :
    let S := (binaryNeumannLoop Q B d k).1
    (S.num.map BinaryGaussianInteger.value,binaryValueLE S.den)=
      gaussianNeumannAction (Q.map BinaryGaussianInteger.value) (B.map BinaryGaussianInteger.value) (binaryValueLE d) k := by
  induction k with
  | zero =>
    apply Prod.ext
    · ext i j : 1
      rfl
    · rfl
  | succ k ih =>
    let S := (binaryNeumannLoop Q B d k).1
    have h := binaryNeumannStep_exact Q B d S
    have he : ((binaryNeumannStep Q B d S).1.num.map BinaryGaussianInteger.value,
        binaryValueLE (binaryNeumannStep Q B d S).1.den) =
          ((binaryValueLE S.den : GaussianInt) • B.map BinaryGaussianInteger.value +
            Q.map BinaryGaussianInteger.value * S.num.map BinaryGaussianInteger.value,
            binaryValueLE d*binaryValueLE S.den) := Prod.ext h.1 h.2
    change ((binaryNeumannStep Q B d S).1.num.map BinaryGaussianInteger.value,
      binaryValueLE (binaryNeumannStep Q B d S).1.den)=_
    rw [he]
    unfold gaussianNeumannAction
    rw [← ih]

def binaryNeumannLoopWidth (p k : ℕ) : ℕ := p+(2*p+2)*k+1

theorem binaryNeumannLoop_canonical_width {n m : ℕ} (Q : Matrix (Fin n) (Fin n) BinaryGaussianInteger)
    (B : Matrix (Fin n) (Fin m) BinaryGaussianInteger) (d : List Bool) (p k : ℕ)
    (hd : binaryValueLE d≤2^p) (hn : n≤2^p)
    (hQ : ∀ i j, gaussianIntegerMagnitude (Q i j).value≤2^p)
    (hB : ∀ i j, gaussianIntegerMagnitude (B i j).value≤2^p) :
    let S := (binaryNeumannLoop Q B d k).1
    (∀ i j, (S.num i j).fits (binaryNeumannLoopWidth p k)) ∧ S.den.length≤binaryNeumannLoopWidth p k := by
  let w := binaryNeumannLoopWidth p k
  let S := (binaryNeumannLoop Q B d k).1
  have he := binaryNeumannLoop_exact Q B d k
  have hNum := congrArg Prod.fst he
  have hDen := congrArg Prod.snd he
  obtain ⟨hbD,hbN⟩ := gaussianNeumannAction_operand_bits (Q.map BinaryGaussianInteger.value)
    (B.map BinaryGaussianInteger.value) (binaryValueLE d) p k hd (by simpa only [Fintype.card_fin] using hn) hQ hB
  have hStrict : (2 : ℕ)^(p+(2*p+2)*k)<2^w := Nat.pow_lt_pow_right (by decide) (by unfold w binaryNeumannLoopWidth; omega)
  have hD₁ : binaryValueLE S.den<2^w := by
    change binaryValueLE S.den=_ at hDen
    rw [hDen]
    refine hbD.trans_lt ((Nat.pow_le_pow_right (by decide) ?_).trans_lt hStrict)
    have hb := Nat.mul_le_mul_right k (show p≤2*p+2 by omega)
    omega
  have hN₁ (i j) : gaussianIntegerMagnitude (S.num i j).value<2^w := by
    have h := congrArg (fun A : Matrix (Fin n) (Fin m) GaussianInt => A i j) hNum
    change (S.num i j).value=_ at h
    rw [h]
    exact (hbN i j).trans_lt hStrict
  cases k with
  | zero =>
    change (∀ i j, (BinaryGaussianInteger.ofWord []).fits (p+1)) ∧ 1≤p+1
    exact ⟨fun _ _ => ⟨Nat.zero_le _,Nat.zero_le _⟩,by omega⟩
  | succ k =>
    refine ⟨fun i j => ?_,?_⟩
    · let T := (binaryNeumannLoop Q B d k).1
      let M := (binaryGaussianMatrixMultiply Q T.num).1
      let z := (((BinaryGaussianInteger.ofWord T.den).multiply (B i j)).1.add (M i j)).1
      have he : S.num i j=z.trim := by
        simp only [S,binaryNeumannLoop,binaryNeumannStep,eagerFiniteMatrix_apply,Matrix.of_apply]
        rfl
      have hh := hN₁ i j
      rw [he] at hh ⊢
      exact z.trim_fits (by simpa only [BinaryGaussianInteger.trim_exact] using hh)
    · let T := (binaryNeumannLoop Q B d k).1
      let D := (binaryMultiplyColumns d T.den).1
      change S.den.length≤w
      change (binaryCanonicalWord D).length≤w
      change binaryValueLE (binaryCanonicalWord D)<2^w at hD₁
      exact binaryCanonicalWord_fits (by simpa only [binaryCanonicalWord_value] using hD₁)

private theorem binaryNeumannBudget_mono (n m : ℕ) {u v : ℕ} (h : u≤v) :
    binaryNeumannStepBudget n m u≤binaryNeumannStepBudget n m v := by
  unfold binaryNeumannStepBudget binaryGaussianDotWork
  dsimp only
  gcongr

theorem binaryNeumannLoop_cost {n m : ℕ} (Q : Matrix (Fin n) (Fin n) BinaryGaussianInteger)
    (B : Matrix (Fin n) (Fin m) BinaryGaussianInteger) (d : List Bool) (p k : ℕ)
    (hd : d.length≤p) (hD : binaryValueLE d≤2^p) (hn : n≤2^p)
    (hQ : ∀ i j, (Q i j).fits p ∧ gaussianIntegerMagnitude (Q i j).value≤2^p)
    (hB : ∀ i j, (B i j).fits p ∧ gaussianIntegerMagnitude (B i j).value≤2^p) :
    let w := binaryNeumannLoopWidth p k
    (binaryNeumannLoop Q B d k).2≤n*m+1+k*(binaryNeumannStepBudget n m w+1) := by
  induction k with
  | zero => simp [binaryNeumannLoop]
  | succ k ih =>
    let w := binaryNeumannLoopWidth p k
    let W := binaryNeumannLoopWidth p (k+1)
    let S := (binaryNeumannLoop Q B d k).1
    have hW : w≤W := by unfold w W binaryNeumannLoopWidth; rw [Nat.mul_add, Nat.mul_one]; omega
    have hw : p≤w := by unfold w binaryNeumannLoopWidth; omega
    obtain ⟨hS,hDen⟩ := binaryNeumannLoop_canonical_width Q B d p k hD hn (fun i j => (hQ i j).2) (fun i j => (hB i j).2)
    have hStep := binaryNeumannStep_cost Q B d S w
      (fun i j => ⟨(hQ i j).1.1.trans hw,(hQ i j).1.2.trans hw⟩)
      (fun i j => ⟨(hB i j).1.1.trans hw,(hB i j).1.2.trans hw⟩) (hd.trans hw) hS hDen
    have hBudget := binaryNeumannBudget_mono n m hW
    have hOld := ih.trans (Nat.add_le_add_left (Nat.mul_le_mul_left k (Nat.add_le_add_right hBudget 1)) (n*m+1))
    change (binaryNeumannLoop Q B d k).2+(binaryNeumannStep Q B d S).2+1≤n*m+1+(k+1)*(binaryNeumannStepBudget n m W+1)
    rw [Nat.add_mul,one_mul]
    omega

end QMA1D
