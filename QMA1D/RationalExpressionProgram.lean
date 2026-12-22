import QMA1D.BinaryExpressionHelpers
import QMA1D.RationalProgramBits
import QMA1D.BinaryDyadicRoundMachine

/-! Lower arithmetic expressions to register programs. Literal registers are
initialized from the leaves, and internal registers are filled by instructions. -/

namespace QMA1D

open BinaryRationalExpression Turing

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem expr_size_pos (E : BinaryRationalExpression) : 0 < E.size := by
  cases E <;> simp [size]

private def exprRegister {r : ℕ} (E : BinaryRationalExpression) (p : ℕ)
    (h : p+E.size ≤ r) : Fin r :=
  ⟨p,by have := expr_size_pos E; omega⟩

private def binaryInstruction {r : ℕ} (op : BinaryRationalFoldOp) (o a b : Fin r) : RationalInstruction r :=
  match op with
  | .sum => .add o a b
  | .product => .mul o a b

private def expressionCode {r : ℕ} :
    (E : BinaryRationalExpression) → (p : ℕ) → p+E.size ≤ r → List (RationalInstruction r)
  | .word _, _, _ => []
  | .combine op a b, p, h =>
    have h' : p+(a.size+b.size+1) ≤ r := h
    let ia := exprRegister a (p+1) (by omega)
    let ib := exprRegister b (p+1+a.size) (by omega)
    expressionCode a (p+1) (by omega)++expressionCode b (p+1+a.size) (by omega)++
      [binaryInstruction op (exprRegister (.combine op a b) p h) ia ib]
  | .negate a, p, h =>
    have h' : p+(a.size+1) ≤ r := h
    expressionCode a (p+1) (by omega)++
      [.neg (exprRegister (.negate a) p h) (exprRegister a (p+1) (by omega))]
  | .reciprocal a, p, h =>
    have h' : p+(a.size+1) ≤ r := h
    expressionCode a (p+1) (by omega)++
      [.inv (exprRegister (.reciprocal a) p h) (exprRegister a (p+1) (by omega))]
  | .floor a, p, h =>
    have h' : p+(a.size+1) ≤ r := h
    expressionCode a (p+1) (by omega)++
      [.floor (exprRegister (.floor a) p h) (exprRegister a (p+1) (by omega))]
  | .selectNegative t a b, p, h =>
    have h' : p+(t.size+a.size+b.size+1) ≤ r := h
    expressionCode t (p+1) (by omega)++
      expressionCode a (p+1+t.size) (by omega)++
      expressionCode b (p+1+t.size+a.size) (by omega)++
      [.selectNegative (exprRegister (.selectNegative t a b) p h)
        (exprRegister t (p+1) (by omega)) (exprRegister a (p+1+t.size) (by omega))
        (exprRegister b (p+1+t.size+a.size) (by omega))]

private theorem expressionCode_length_le {r : ℕ} (E : BinaryRationalExpression) (p : ℕ) (h : p+E.size ≤ r) :
    (expressionCode E p h).length ≤ E.size := by
  induction E generalizing p with
  | word x => simp [expressionCode,size]
  | combine op a b ia ib =>
    change p+(a.size+b.size+1) ≤ r at h
    have ha := ia (p+1) (by omega)
    have hb := ib (p+1+a.size) (by omega)
    simp only [expressionCode,size,List.length_append,List.length_singleton]
    omega
  | negate a ih | reciprocal a ih | floor a ih =>
    change p+(a.size+1) ≤ r at h
    have ha := ih (p+1) (by omega)
    simp only [expressionCode,size,List.length_append,List.length_singleton]
    omega
  | selectNegative t a b it ia ib =>
    change p+(t.size+a.size+b.size+1) ≤ r at h
    have ht := it (p+1) (by omega)
    have ha := ia (p+1+t.size) (by omega)
    have hb := ib (p+1+t.size+a.size) (by omega)
    simp only [expressionCode,size,List.length_append,List.length_singleton]
    omega

private def expressionLiteralInputs {r : ℕ} (s : Fin r → BinaryRational) :
    (E : BinaryRationalExpression) → (p : ℕ) → p+E.size ≤ r → Prop
  | .word x, p, h => s (exprRegister (.word x) p h)=x
  | .combine _ a b, p, h =>
    have h' : p+(a.size+b.size+1) ≤ r := h
    expressionLiteralInputs s a (p+1) (by omega) ∧
      expressionLiteralInputs s b (p+1+a.size) (by omega)
  | .negate a, p, h | .reciprocal a, p, h | .floor a, p, h =>
    have h' : p+(a.size+1) ≤ r := h
    expressionLiteralInputs s a (p+1) (by omega)
  | .selectNegative t a b, p, h =>
    have h' : p+(t.size+a.size+b.size+1) ≤ r := h
    expressionLiteralInputs s t (p+1) (by omega) ∧
      expressionLiteralInputs s a (p+1+t.size) (by omega) ∧
      expressionLiteralInputs s b (p+1+t.size+a.size) (by omega)

private theorem literalInputs_congr {r : ℕ} (E : BinaryRationalExpression) (p : ℕ)
    (h : p+E.size ≤ r) (s z : Fin r → BinaryRational)
    (hs : ∀ i : Fin r, p ≤ i.val → i.val < p+E.size → s i=z i) :
    expressionLiteralInputs s E p h ↔ expressionLiteralInputs z E p h := by
  induction E generalizing p with
  | word x =>
    change s (exprRegister (.word x) p h)=x ↔ z (exprRegister (.word x) p h)=x
    rw [hs _ le_rfl (Nat.lt_succ_self _)]
  | combine op a b ia ib =>
    change p+(a.size+b.size+1) ≤ r at h
    have H (i : Fin r) (hi : p+1 ≤ i.val) (hl : i.val < p+1+a.size+b.size) : s i=z i :=
      hs i (by omega) (by change i.val < p+(a.size+b.size+1); omega)
    simp only [expressionLiteralInputs]
    rw [ia (p+1) (by omega) (fun i hi hl => H i hi (by omega)),
        ib (p+1+a.size) (by omega) (fun i hi hl => H i (by omega) (by omega))]
  | negate a ih | reciprocal a ih | floor a ih =>
    change p+(a.size+1) ≤ r at h
    simp only [expressionLiteralInputs]
    exact ih (p+1) (by omega) (fun i hi hl => hs i (by omega) (by change i.val < p+(a.size+1); omega))
  | selectNegative t a b it ia ib =>
    change p+(t.size+a.size+b.size+1) ≤ r at h
    have H (i : Fin r) (hi : p+1 ≤ i.val) (hl : i.val < p+1+t.size+a.size+b.size) : s i=z i :=
      hs i (by omega) (by change i.val < p+(t.size+a.size+b.size+1); omega)
    simp only [expressionLiteralInputs]
    rw [it (p+1) (by omega) (fun i hi hl => H i hi (by omega)),
        ia (p+1+t.size) (by omega) (fun i hi hl => H i (by omega) (by omega)),
        ib (p+1+t.size+a.size) (by omega) (fun i hi hl => H i (by omega) (by omega))]

private def mountExpression {r : ℕ} :
    (E : BinaryRationalExpression) → (p : ℕ) → p+E.size ≤ r →
      (Fin r → BinaryRational) → Fin r → BinaryRational
  | .word x, p, h, s => Function.update s (exprRegister (.word x) p h) x
  | .combine _ a b, p, h, s =>
    have h' : p+(a.size+b.size+1) ≤ r := h
    mountExpression b (p+1+a.size) (by omega) (mountExpression a (p+1) (by omega) s)
  | .negate a, p, h, s | .reciprocal a, p, h, s | .floor a, p, h, s =>
    have h' : p+(a.size+1) ≤ r := h
    mountExpression a (p+1) (by omega) s
  | .selectNegative t a b, p, h, s =>
    have h' : p+(t.size+a.size+b.size+1) ≤ r := h
    mountExpression b (p+1+t.size+a.size) (by omega)
      (mountExpression a (p+1+t.size) (by omega) (mountExpression t (p+1) (by omega) s))

private theorem mountExpression_spec {r w : ℕ} (E : BinaryRationalExpression) (p : ℕ)
    (h : p+E.size ≤ r) (s : Fin r → BinaryRational)
    (hE : E.literalsBounded w) (hs : ∀ i, (s i).Canonical ∧ RatFitsBits w (s i).value) :
    let z := mountExpression E p h s
    expressionLiteralInputs z E p h ∧
      (∀ i : Fin r, i.val < p ∨ p+E.size ≤ i.val → z i=s i) ∧
      (∀ i, (z i).Canonical ∧ RatFitsBits w (z i).value) := by
  induction E generalizing p s with
  | word x =>
    simp only [mountExpression,expressionLiteralInputs,Function.update_self]
    refine ⟨True.intro,?_,?_⟩
    · intro i hi
      apply Function.update_of_ne
      intro he
      have hv := congrArg Fin.val he
      change i.val=p at hv
      simp only [size] at hi
      omega
    · intro i
      by_cases he : i=exprRegister (.word x) p h
      · rw [he,Function.update_self]
        exact hE
      · rw [Function.update_of_ne he]
        exact hs _
  | combine op a b ia ib =>
    change p+(a.size+b.size+1) ≤ r at h
    let x := mountExpression a (p+1) (by omega) s
    let z := mountExpression b (p+1+a.size) (by omega) x
    obtain ⟨ha,hxa,hfx⟩ := ia (p+1) (by omega) s hE.1 hs
    obtain ⟨hb,hzb,hfz⟩ := ib (p+1+a.size) (by omega) x hE.2 hfx
    refine ⟨⟨?_,hb⟩,?_,hfz⟩
    · exact (literalInputs_congr a (p+1) (by omega) z x (fun i _ hi => hzb i (Or.inl (by omega)))).mpr ha
    · intro i hi
      change z i=s i
      simp only [size] at hi
      exact (hzb i (by omega)).trans (hxa i (by omega))
  | negate a ih | reciprocal a ih | floor a ih =>
    change p+(a.size+1) ≤ r at h
    obtain ⟨ha,hxa,hfx⟩ := ih (p+1) (by omega) s hE hs
    refine ⟨ha,fun i hi => hxa i ?_,hfx⟩
    simp only [size] at hi
    omega
  | selectNegative t a b it ia ib =>
    change p+(t.size+a.size+b.size+1) ≤ r at h
    let x := mountExpression t (p+1) (by omega) s
    let y := mountExpression a (p+1+t.size) (by omega) x
    let z := mountExpression b (p+1+t.size+a.size) (by omega) y
    obtain ⟨ht,hxt,hfx⟩ := it (p+1) (by omega) s hE.1 hs
    obtain ⟨ha,hya,hfy⟩ := ia (p+1+t.size) (by omega) x hE.2.1 hfx
    obtain ⟨hb,hzb,hfz⟩ := ib (p+1+t.size+a.size) (by omega) y hE.2.2 hfy
    refine ⟨⟨?_,?_,hb⟩,?_,hfz⟩
    · exact (literalInputs_congr t (p+1) (by omega) z x (fun i _ hi =>
        (hzb i (Or.inl (by omega))).trans (hya i (Or.inl (by omega))))).mpr ht
    · exact (literalInputs_congr a (p+1+t.size) (by omega) z y (fun i _ hi =>
        hzb i (Or.inl (by omega)))).mpr ha
    · intro i hi
      change z i=s i
      simp only [size] at hi
      exact (hzb i (by omega)).trans ((hya i (by omega)).trans (hxt i (by omega)))

private def runCode {r : ℕ} (L : List (RationalInstruction r)) (s : Fin r → BinaryRational) :
    Fin r → BinaryRational := L.foldl (fun st i => (i.runBinary st).1) s

private theorem runCode_eq {r : ℕ} (L : List (RationalInstruction r)) (s : Fin r → BinaryRational) :
    runCode L s=(rationalProgramRunBinary L s).1 := by
  have aux (c : ℕ) :
      runCode L s=(L.foldl (fun st i => ((i.runBinary st.1).1,st.2+(i.runBinary st.1).2)) (s,c)).1 := by
    induction L generalizing s c with
    | nil => rfl
    | cons i L ih => exact ih _ _
  exact aux 0

private theorem codeFits_append {r W : ℕ} (A B : List (RationalInstruction r)) (s : Fin r → BinaryRational)
    (hA : RationalRegisters.fitsThrough W A s)
    (hB : RationalRegisters.fitsThrough W B (runCode A s)) :
    RationalRegisters.fitsThrough W (A++B) s := by
  induction A generalizing s with
  | nil => exact hB
  | cons i A ih => exact ⟨hA.1,ih _ hA.2 hB⟩

private abbrev RationalStateBound {r : ℕ} (W : ℕ) (s : Fin r → BinaryRational) :=
  ∀ i, (s i).Canonical ∧ RatFitsBits W (s i).value

private theorem rationalState_fits {r W : ℕ} {s : Fin r → BinaryRational} (h : RationalStateBound W s) :
    RationalRegisters.fits W s :=
  fun i => BinaryRational.fits_of_canonical (h i).1 (h i).2

private theorem expressionFinish {r w W : ℕ} (E : BinaryRationalExpression) (p : ℕ) (hp : p+E.size ≤ r)
    (L : List (RationalInstruction r)) (I : RationalInstruction r) (s : Fin r → BinaryRational)
    (hE : E.literalsBounded w) (hW : E.size*(w+1) ≤ W)
    (hFrame : ∀ i : Fin r, i.val < p ∨ p+E.size ≤ i.val → runCode L s i=s i)
    (hL : RationalRegisters.fitsThrough W L s) (hS : RationalStateBound W (runCode L s))
    (hI : (I.runBinary (runCode L s)).1=Function.update (runCode L s) (exprRegister E p hp) E.run.1) :
    let z := runCode (L++[I]) s
    z (exprRegister E p hp)=E.run.1 ∧
      (∀ i : Fin r, i.val < p ∨ p+E.size ≤ i.val → z i=s i) ∧
      RationalStateBound W z ∧ RationalRegisters.fitsThrough W (L++[I]) s := by
  have hz : runCode (L++[I]) s=Function.update (runCode L s) (exprRegister E p hp) E.run.1 := by
    simpa only [runCode,List.foldl_append,List.foldl_cons,List.foldl_nil] using hI
  have hc := E.run_exact w hE
  have hw : RatFitsBits W E.run.1.value := hc.2.symm ▸ ratFitsBits_mono hW (E.value_bits w hE)
  have hNew : RationalStateBound W (runCode (L++[I]) s) := by
    rw [hz]
    intro i
    by_cases he : i=exprRegister E p hp
    · rw [he,Function.update_self]
      exact ⟨hc.1,hw⟩
    · rw [Function.update_of_ne he]
      exact hS _
  refine ⟨by rw [hz,Function.update_self],?_,hNew,codeFits_append L [_] s hL ?_⟩
  · intro i hi
    have hn : i≠exprRegister E p hp := by
      intro he
      rw [he] at hi
      have ht := expr_size_pos E
      change p < p ∨ p+E.size ≤ p at hi
      omega
    rw [hz,Function.update_of_ne hn]
    exact hFrame _ hi
  · refine ⟨rationalState_fits hS,?_⟩
    have hf := rationalState_fits hNew
    simpa only [RationalRegisters.fitsThrough,runCode,List.foldl_append,List.foldl_cons,List.foldl_nil] using hf

private theorem expressionCode_spec {r w W : ℕ} (E : BinaryRationalExpression) (p : ℕ) (hp : p+E.size ≤ r)
    (s : Fin r → BinaryRational) (hL : E.literalsBounded w) (hW : E.size*(w+1) ≤ W)
    (hs : RationalStateBound W s) (hInput : expressionLiteralInputs s E p hp) :
    let L := expressionCode E p hp
    let z := runCode L s
    z (exprRegister E p hp)=E.run.1 ∧
      (∀ i : Fin r, i.val < p ∨ p+E.size ≤ i.val → z i=s i) ∧
      RationalStateBound W z ∧ RationalRegisters.fitsThrough W L s := by
  induction E generalizing p s with
  | word x => exact ⟨hInput,fun _ _ => rfl,hs,rationalState_fits hs⟩
  | combine op a b ia ib =>
    change p+(a.size+b.size+1) ≤ r at hp
    simp only [size,Nat.add_mul,one_mul] at hW
    simp only [expressionLiteralInputs] at hInput
    let La := expressionCode a (p+1) (by omega : p+1+a.size ≤ r)
    let Lb := expressionCode b (p+1+a.size) (by omega : p+1+a.size+b.size ≤ r)
    let x := runCode La s
    let y := runCode Lb x
    obtain ⟨ha,hxa,hfx,hFa⟩ := ia (p+1) (by omega) s hL.1 (by omega) hs hInput.1
    have hIn : expressionLiteralInputs x b (p+1+a.size) (by omega) :=
      (literalInputs_congr b (p+1+a.size) (by omega) x s
        (fun i hi _ => hxa i (Or.inr hi))).mpr hInput.2
    obtain ⟨hb,hyb,hfy,hFb⟩ := ib (p+1+a.size) (by omega) x hL.2 (by omega) hfx hIn
    have hA := (hyb (exprRegister a (p+1) (by omega)) (Or.inl (by
      change p+1 < p+1+a.size
      have := expr_size_pos a
      omega))).trans ha
    have hBoth : runCode (La++Lb) s=y := List.foldl_append
    apply expressionFinish (.combine op a b) p hp (La++Lb) _ s hL (by simp only [size,Nat.add_mul,one_mul]; omega)
    · intro i hi
      simp only [size] at hi
      rw [hBoth]
      exact (hyb i (by omega)).trans (hxa i (by omega))
    · exact codeFits_append La Lb s hFa hFb
    · rw [hBoth]
      exact hfy
    · rw [hBoth]
      change y (exprRegister a (p+1) (by omega))=a.run.1 at hA
      change y (exprRegister b (p+1+a.size) (by omega))=b.run.1 at hb
      cases op <;> simp only [binaryInstruction,RationalInstruction.runBinary,run,BinaryRationalFoldOp.applyBinary,hA,hb]
  | negate a ih =>
    change p+(a.size+1) ≤ r at hp
    have hA : a.size*(w+1) ≤ W := by simp only [size,Nat.add_mul,one_mul] at hW; omega
    obtain ⟨ha,hxa,hfx,hFa⟩ := ih (p+1) (by omega) s hL hA hs hInput
    apply expressionFinish (.negate a) p hp _ _ s hL hW
    · intro i hi
      simp only [size] at hi
      exact hxa _ (by omega)
    · exact hFa
    · exact hfx
    · simp only [RationalInstruction.runBinary,ha,run]
  | reciprocal a ih =>
    change p+(a.size+1) ≤ r at hp
    have hA : a.size*(w+1) ≤ W := by simp only [size,Nat.add_mul,one_mul] at hW; omega
    obtain ⟨ha,hxa,hfx,hFa⟩ := ih (p+1) (by omega) s hL hA hs hInput
    apply expressionFinish (.reciprocal a) p hp _ _ s hL hW
    · intro i hi
      simp only [size] at hi
      exact hxa _ (by omega)
    · exact hFa
    · exact hfx
    · simp only [RationalInstruction.runBinary,ha,run]
  | floor a ih =>
    change p+(a.size+1) ≤ r at hp
    have hA : a.size*(w+1) ≤ W := by simp only [size,Nat.add_mul,one_mul] at hW; omega
    obtain ⟨ha,hxa,hfx,hFa⟩ := ih (p+1) (by omega) s hL hA hs hInput
    apply expressionFinish (.floor a) p hp _ _ s hL hW
    · intro i hi
      simp only [size] at hi
      exact hxa _ (by omega)
    · exact hFa
    · exact hfx
    · simp only [RationalInstruction.runBinary,ha,run]
  | selectNegative t a b it ia ib =>
    change p+(t.size+a.size+b.size+1) ≤ r at hp
    simp only [size,Nat.add_mul,one_mul] at hW
    simp only [expressionLiteralInputs] at hInput
    let Lt := expressionCode t (p+1) (by omega : p+1+t.size ≤ r)
    let La := expressionCode a (p+1+t.size) (by omega : p+1+t.size+a.size ≤ r)
    let Lb := expressionCode b (p+1+t.size+a.size) (by omega : p+1+t.size+a.size+b.size ≤ r)
    let x := runCode Lt s
    let y := runCode La x
    let z := runCode Lb y
    obtain ⟨ht,hxt,hfx,hFt⟩ := it (p+1) (by omega) s hL.1 (by omega) hs hInput.1
    have hInA : expressionLiteralInputs x a (p+1+t.size) (by omega) :=
      (literalInputs_congr a (p+1+t.size) (by omega) x s
        (fun i hi _ => hxt i (Or.inr hi))).mpr hInput.2.1
    obtain ⟨ha,hya,hfy,hFa⟩ := ia (p+1+t.size) (by omega) x hL.2.1 (by omega) hfx hInA
    have hInB : expressionLiteralInputs y b (p+1+t.size+a.size) (by omega) :=
      (literalInputs_congr b (p+1+t.size+a.size) (by omega) y s
        (fun i hi _ => (hya i (Or.inr hi)).trans (hxt i (Or.inr (by omega))))).mpr hInput.2.2
    obtain ⟨hb,hzb,hfz,hFb⟩ := ib (p+1+t.size+a.size) (by omega) y hL.2.2 (by omega) hfy hInB
    let iT := exprRegister t (p+1) (by omega : p+1+t.size ≤ r)
    let iA := exprRegister a (p+1+t.size) (by omega : p+1+t.size+a.size ≤ r)
    have hT : z iT=t.run.1 := (hzb iT (Or.inl (by change p+1 < p+1+t.size+a.size; have := expr_size_pos t; omega))).trans
      ((hya iT (Or.inl (by change p+1 < p+1+t.size; have := expr_size_pos t; omega))).trans ht)
    have hA : z iA=a.run.1 := (hzb iA (Or.inl (by change p+1+t.size < p+1+t.size+a.size; have := expr_size_pos a; omega))).trans ha
    have hTwo : runCode (Lt++La) s=y := List.foldl_append
    have hAll : runCode ((Lt++La)++Lb) s=z := by
      change List.foldl _ _ _=_
      rw [List.foldl_append]
      exact congrArg (runCode Lb) hTwo
    apply expressionFinish (.selectNegative t a b) p hp ((Lt++La)++Lb) _ s hL
      (by simp only [size,Nat.add_mul,one_mul]; omega)
    · intro i hi
      simp only [size] at hi
      rw [hAll]
      exact (hzb i (by omega)).trans ((hya i (by omega)).trans (hxt i (by omega)))
    · apply codeFits_append (Lt++La) Lb s (codeFits_append Lt La s hFt hFa)
      rw [hTwo]
      exact hFb
    · rw [hAll]
      exact hfz
    · rw [hAll]
      let iO := exprRegister (.selectNegative t a b) p hp
      let iB := exprRegister b (p+1+t.size+a.size) (by omega : p+1+t.size+a.size+b.size≤r)
      change z iB=b.run.1 at hb
      change Function.update z iO (if (z iT).isNegative then z iA else z iB)=
        Function.update z iO (BinaryRationalExpression.selectNegative t a b).run.1
      rw [hT,hA,hb]
      by_cases hN : t.run.1.isNegative=true
      · simp only [run,ite_eq_left hN]
      · simp only [run,ite_eq_right hN]

/-- A rational expression with the literal width and register count sufficient
for its evaluation. -/
structure RationalExpressionTapeInput (r : ℕ) where
  expression : BinaryRationalExpression
  literalWidth : ℕ
  literalsFit : expression.literalsBounded literalWidth
  sizeFits : expression.size ≤ r+1

private def initialExpressionState {r : ℕ} (p : RationalExpressionTapeInput r) : Fin (r+1) → BinaryRational :=
  mountExpression p.expression 0 (by simpa only [zero_add] using p.sizeFits)
    (fun _ => BinaryRationalFoldOp.sum.baseBinary)

private theorem initialExpressionState_spec {r : ℕ} (p : RationalExpressionTapeInput r) :
    expressionLiteralInputs (initialExpressionState p) p.expression 0
      (by simpa only [zero_add] using p.sizeFits) ∧
      RationalStateBound (p.expression.size*(p.literalWidth+1)) (initialExpressionState p) := by
  let W := p.expression.size*(p.literalWidth+1)
  have hs : 1 ≤ p.expression.size := expr_size_pos p.expression
  have hw : p.literalWidth+1 ≤ W := Nat.le_mul_of_pos_left _ hs
  have hL : p.expression.literalsBounded W := literalsBounded_mono p.literalsFit (by omega)
  obtain ⟨hc,he,hB⟩ := BinaryRationalFoldOp.sum.baseBinary_spec
  have hZ : BinaryRationalFoldOp.sum.baseBinary.Canonical ∧ RatFitsBits W BinaryRationalFoldOp.sum.baseBinary.value :=
    ⟨hc,he.symm ▸ ratFitsBits_mono (by omega) hB⟩
  obtain ⟨hi,_,hz⟩ := mountExpression_spec p.expression 0
    (by simpa only [zero_add] using p.sizeFits)
    (fun _ => BinaryRationalFoldOp.sum.baseBinary) hL (fun _ => hZ)
  exact ⟨hi,hz⟩

def expressionProgramState {r : ℕ} (p : RationalExpressionTapeInput r) : RationalProgramState r where
  instructions := expressionCode p.expression 0 (by simpa only [zero_add] using p.sizeFits)
  registers := initialExpressionState p
  width := p.expression.size*(p.literalWidth+1)
  positive := fun i => ((initialExpressionState_spec p).2 i).1.2.2.1
  fits := (expressionCode_spec p.expression 0 (by simpa only [zero_add] using p.sizeFits)
    _ p.literalsFit le_rfl (initialExpressionState_spec p).2 (initialExpressionState_spec p).1).2.2.2

theorem expressionProgramState_exact {r : ℕ} (p : RationalExpressionTapeInput r) :
    let s := expressionProgramState p
    (rationalProgramRunBinary s.instructions s.registers).1 0=p.expression.run.1 := by
  have h := (expressionCode_spec p.expression 0 (by simpa only [zero_add] using p.sizeFits)
    _ p.literalsFit le_rfl (initialExpressionState_spec p).2 (initialExpressionState_spec p).1).1
  rw [runCode_eq] at h
  exact h

def rationalExpressionProgramEncoding {r : ℕ} (p : RationalExpressionTapeInput r) :
    List (Option RationalProgramLetter) :=
  rationalProgramInput (expressionProgramState p)

theorem rationalExpressionProgramEncoding_length_le {r : ℕ} (p : RationalExpressionTapeInput r) :
    let W := p.expression.size*(p.literalWidth+1)
    (rationalExpressionProgramEncoding p).length ≤ p.expression.size*(4*r+3)+W+(r+1)*(2*W+2)+2 := by
  intro W
  let s := expressionProgramState p
  have h := rationalProgramInput_length_le s
  have hi : s.instructions.length ≤ p.expression.size :=
    expressionCode_length_le p.expression 0 (by simpa only [zero_add] using p.sizeFits)
  have he : s.width=W := rfl
  change (rationalProgramInput s).length ≤ _
  rw [he] at h
  exact h.trans (by have := Nat.mul_le_mul_right (4*r+3) hi; omega)

/-- Execute the lowered expression and read its root register. -/
noncomputable def rationalExpressionProgram_polytime (r : ℕ) :
    TM2ComputableInPolyTime (rationalExpressionProgramEncoding (r := r)) binaryRationalWord
      (fun p => p.expression.run.1) := by
  let G := machineComposition_polytime (rationalProgramRunBinary_polytime r)
    (rationalRegisterZero_polytime r) (some none)
  refine {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=?_}
  intro p
  have h := G.outputsFun (expressionProgramState p)
  have he := expressionProgramState_exact p
  dsimp only [Function.comp_def] at h
  rw [he] at h
  exact h

noncomputable def rationalExpressionProgramBatch_polytime (r : ℕ) :
    TM2ComputableInPolyTime (encodedRows (rationalExpressionProgramEncoding (r := r)))
      (encodedRows binaryRationalWord) (List.map (fun p => p.expression.run.1)) :=
  machineMapRows_polytime (rationalExpressionProgram_polytime r) none

/-- A possibly different-sized expression may occupy each row of the tape. -/
structure RationalExpressionMachineInput where
  expression : BinaryRationalExpression
  literalWidth : ℕ
  literalsFit : expression.literalsBounded literalWidth

private def dynamicExpressionTapeInput (p : RationalExpressionMachineInput) :
    RationalExpressionTapeInput (p.expression.size-1) :=
  ⟨p.expression,p.literalWidth,p.literalsFit,by have := expr_size_pos p.expression; omega⟩

private def dynamicExpressionState (p : RationalExpressionMachineInput) : Σ r, RationalProgramState r :=
  ⟨p.expression.size-1,expressionProgramState (dynamicExpressionTapeInput p)⟩

def rationalExpressionMachineEncoding (p : RationalExpressionMachineInput) : List (Option RationalProgramLetter) :=
  rationalProgramInput (dynamicExpressionState p).2

theorem rationalExpressionMachineEncoding_length_le (p : RationalExpressionMachineInput) :
    let n := p.expression.size
    let W := n*(p.literalWidth+1)
    (rationalExpressionMachineEncoding p).length ≤ n*(4*n+3)+W+n*(2*W+2)+2 := by
  intro n W
  have hp : 1 ≤ n := expr_size_pos p.expression
  have he : n-1+1=n := by omega
  have h := rationalExpressionProgramEncoding_length_le (dynamicExpressionTapeInput p)
  change (rationalExpressionMachineEncoding p).length ≤ n*(4*(n-1)+3)+W+(n-1+1)*(2*W+2)+2 at h
  rw [he] at h
  exact h.trans (by have := Nat.mul_le_mul_left n (show 4*(n-1)+3 ≤ 4*n+3 by omega); omega)

private noncomputable def dynamicRegisterZero_polytime :
    TM2ComputableInPolyTime (fun s : Σ r, Fin (r+1) → BinaryRational => rationalRegisterTape s.2)
      binaryRationalWord (fun s => s.2 0) := by
  let F := registerRead_polytime (.inr false : RationalWordLetter)
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  rintro ⟨r,s⟩
  have h : (rationalRegisterWords s)[0]?=some (binaryRationalWord (s 0)) := by
    simp only [rationalRegisterWords,List.getElem?_ofFn,Nat.zero_lt_succ,dite_eq_left]
    rfl
  simpa only [h,Option.getD_some,registerReadInput,rationalRegisterTape,List.replicate_zero,List.nil_append]
    using F.outputsFun (0,rationalRegisterWords s)

/-- One finite machine evaluates lowered expressions of arbitrary size. -/
noncomputable def rationalExpressionRunUniform_polytime :
    TM2ComputableInPolyTime rationalExpressionMachineEncoding binaryRationalWord
      (fun p => p.expression.run.1) := by
  let A := machineComposition_polytime rationalProgramRunUniform_polytime dynamicRegisterZero_polytime (some none)
  refine {toTM2ComputableAux:=A.toTM2ComputableAux,time:=A.time,outputsFun:=?_}
  intro p
  have h := A.outputsFun (dynamicExpressionState p)
  have he := expressionProgramState_exact (dynamicExpressionTapeInput p)
  have hf : (dynamicExpressionTapeInput p).expression=p.expression := rfl
  simpa only [Function.comp_def,dynamicExpressionState,he,hf,rationalExpressionMachineEncoding] using h

noncomputable def rationalExpressionRunUniformBatch_polytime :
    TM2ComputableInPolyTime (encodedRows rationalExpressionMachineEncoding)
      (encodedRows binaryRationalWord) (List.map (fun p => p.expression.run.1)) :=
  machineMapRows_polytime rationalExpressionRunUniform_polytime none

end QMA1D
