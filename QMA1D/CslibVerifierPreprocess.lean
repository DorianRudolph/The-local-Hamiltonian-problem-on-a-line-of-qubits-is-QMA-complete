import QMA1D.CslibVerifierHandoff
import QMA1D.CslibRuntimeRegisters
import CslibFrontier.Computability.Complexity.Problems.CircuitValue.Compilation

/-! Fixed-output-width classical preprocessing for a Cslib quantum verifier. -/

namespace QMA1D

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Quantum.Reversible
open Cslib.Circuits.Boolean Turing.MultiTapeTM

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private abbrev BoolCircuit (n m : ℕ) := Cslib.Circuits.Circuit signature n m

private theorem shiftClassical {gs : List GateCode} {o m N : ℕ}
    (h : o+m ≤ N) (hg : IsClassical m gs) : IsClassical N (gs.map (shift o)) := by
  intro g hmem
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hmem
  exact ⟨(hg k hk).1,(hg k hk).2.shift h⟩

private theorem shiftCodes_polytime {X : Type} {enc : X ↪ List Bool}
    {o : X → ℕ} {gs : X → List GateCode}
    (ho : ComputableInPolyTime o enc encUnary) (hg : ComputableInPolyTime gs enc (encList encGateCode)) :
    ComputableInPolyTime (fun x => (gs x).map (shift (o x))) enc (encList encGateCode) := by
  apply ComputableInPolyTime.mapWithInput hg
  let e := encPair enc encGateCode
  have ho' := ho.comp (ComputableInPolyTime.fst enc encGateCode)
  change ComputableInPolyTime (fun p : X × GateCode => shift (o p.1) p.2) e encGateCode
  unfold shift
  fun_prop

private theorem samplerClassicalCodes_polytime {X : Type} {e : X ↪ List Bool}
    {n : X → ℕ} {c : X → List (Op × List ℕ) × List ℕ}
    (hn : ComputableInPolyTime n e encUnary) (hc : ComputableInPolyTime c e encCode) :
    ComputableInPolyTime (fun x => samplerClassicalCodes (n x) (c x)) e (encList encGateCode) := by
  have hz : ComputableInPolyTime (fun x => samplerZero (n x) (c x)) e encUnary := by
    fun_prop [samplerZero]
  have hG := computableInPolyTime_codes hn hz (gates := fun x => (c x).1) hc.fst'
  have hO := computableInPolyTime_outputCopyCodes hz
    (computableInPolyTime_samplerOutputStart hn hc) hc.snd'
  exact ComputableInPolyTime.listAppend' hG hO

private def preprocessBase (V : UniformVerifierFamily) (L n : ℕ) : ℕ :=
  n + V.witnessLength L + 1

private def preprocessOutput (V : UniformVerifierFamily) {n L : ℕ} (C : BoolCircuit n L) : ℕ :=
  preprocessBase V L n + samplerOutputStart n C.code

private def preprocessWidth (V : UniformVerifierFamily) {n L : ℕ} (C : BoolCircuit n L) : ℕ :=
  preprocessOutput V C + V.width L

private def preprocessCodes (V : UniformVerifierFamily) {n L : ℕ} (C : BoolCircuit n L) : List GateCode :=
  let b := preprocessBase V L n
  copyWireCodes b n id ++ (samplerClassicalCodes n C.code).map (shift b)

private def preprocessedGates (V : UniformVerifierFamily) {n L : ℕ} (C : BoolCircuit n L) : List GateCode :=
  let o := preprocessOutput V C
  preprocessCodes V C ++ witnessSwapCodes n (o+L) (V.witnessLength L) ++
    (V.gates L).map (shift o) ++ swapCodes o

private theorem preprocess_fits (V : UniformVerifierFamily) {n L : ℕ} (C : BoolCircuit n L) :
    preprocessBase V L n + samplerWidth n C.code ≤ preprocessWidth V C := by
  have h := V.le_width L
  simp only [preprocessWidth,preprocessOutput,samplerWidth,Cslib.Circuits.Circuit.code,List.length_ofFn]
  omega

private theorem preprocessTargets (V : UniformVerifierFamily) {n L : ℕ} (C : BoolCircuit n L)
    {g : GateCode} (hg : g ∈ preprocessCodes V C) :
    n+V.witnessLength L < g.2.1 ∧ ∀ j ∈ g.2.2, j < n ∨ n+V.witnessLength L < j := by
  rw [preprocessCodes,List.mem_append] at hg
  rcases hg with h | h
  · obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have hJ := List.mem_range.mp hj
    simp [preprocessBase,id,hJ]
    omega
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp h
    constructor
    · simp [shift,preprocessBase]; omega
    · intro j hj
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
      right
      unfold preprocessBase
      omega

private theorem preprocessCodes_classical (V : UniformVerifierFamily) {n L : ℕ} (C : BoolCircuit n L) :
    IsClassical (preprocessWidth V C) (preprocessCodes V C) := by
  have h := preprocess_fits V C
  have h₀ : n ≤ samplerWidth n C.code := by
    unfold samplerWidth samplerOutputStart samplerZero
    omega
  apply IsClassical.append.mpr
  refine ⟨copyWireCodes_classical (source := id) (hW := by omega) ?_,
    shiftClassical h (isClassical_samplerClassicalCodes _ _)⟩
  intro i hi
  change i < preprocessBase V L n
  unfold preprocessBase
  omega

private theorem preprocess_run (V : UniformVerifierFamily) {n L : ℕ} (C : BoolCircuit n L)
    (x : List Bool) (hx : x.length = n) (y : List Bool) (hy : y.length = L)
    (hC : ∀ i : Fin L, C.eval interpretation (fun j => x.getD j.val false) i = y.getD i.val false) :
    let b := preprocessBase V L n
    let o := preprocessOutput V C
    let N := preprocessWidth V C
    let Z := classicalRun (preprocessCodes V C) (inputState N x)
    Z ∘ blockEmb o (by rfl : o+V.width L ≤ N) = inputState (V.width L) y := by
  intro b o N Z
  let e : Fin (V.width L) ↪ Fin N := blockEmb o (by rfl)
  let W := samplerWidth n C.code
  let r := copyWireCodes b n id
  let X := inputState N x
  let Y := classicalRun r X
  let a (j : Fin n) := x.getD j.val false
  have hn : n ≤ b := by unfold b preprocessBase; omega
  have hF : b+W ≤ N := preprocess_fits V C
  have hWL : n ≤ W := by unfold W samplerWidth samplerOutputStart samplerZero; omega
  have hxN : x.length ≤ N := by omega
  have hA : List.ofFn a = x := by
    apply List.ext_getElem (by simp [hx])
    intro j h₁ h₂
    simp [a, List.getD_eq_getElem?_getD, h₂]
  have hY : Y ∘ blockEmb b hF = inputState W (List.ofFn a) := by
    funext j
    rw [hA]
    change Y (blockEmb b hF j) = x.getD j.val false
    rw [← readBit_fin Y (blockEmb b hF j)]
    rw [show (blockEmb b hF j).val=b+j.val by simp [Nat.add_comm]]
    by_cases hj : j.val<n
    · exact (copyWireCodes_read (source := id) (by omega : b+n≤N) (fun _ hi => hi.trans_le hn)
        X hj (by rw [readBit_inputState hxN]; exact List.getD_eq_default _ _ (by omega))).trans
        (readBit_inputState hxN _)
    · rw [copyWireCodes_read_other (source := id) (offset := b) (count := n) (Or.inr (by omega)) X,
        readBit_inputState hxN, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
  funext j
  have hj : o+j.val<N := by have := j.isLt; unfold N preprocessWidth; omega
  change Z (e j) = y.getD j.val false
  rw [← readBit_fin Z (e j)]
  have ho : o+V.width L≤N := by rfl
  rw [show (e j).val=o+j.val from (blockEmb_apply_val o ho j).trans (Nat.add_comm _ _)]
  have hZ : Z = classicalRun ((samplerClassicalCodes n C.code).map (shift b)) Y := by
    change classicalRun (copyWireCodes b n id ++ (samplerClassicalCodes n C.code).map (shift b)) X = _
    rw [classicalRun_append]
  rw [hZ]
  by_cases hJ : j.val<L
  · have hs := samplerClassicalCodes_shift_output C hF Y a hY ⟨j.val,hJ⟩
    exact hs.trans (hC ⟨j.val,hJ⟩)
  · have hJ' : b+W ≤ o+j.val := by
      simp only [W,o,samplerWidth,preprocessOutput,Cslib.Circuits.Circuit.code,List.length_ofFn]
      omega
    rw [classicalRun_shift_glue hF (isClassical_samplerClassicalCodes _ _),readBit_of_lt _ hj,
      glue_of_not _ _ _ (fun i he => by
        have hI := i.isLt
        have hh := congrArg Fin.val he
        rw [blockEmb_apply_val] at hh
        change i.val+b=o+j.val at hh
        omega),
      ← readBit_fin Y ⟨o+j.val,hj⟩]
    simp only [Fin.val_mk]
    have hOn : b+n ≤ o := by unfold o preprocessOutput samplerOutputStart samplerZero; omega
    rw [copyWireCodes_read_other (source := id) (offset := b) (count := n) (Or.inr (by omega)) X,
      readBit_inputState hxN, List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

private theorem swapWitness_on_glue {n r o N : ℕ} (hSep : n+r ≤ o) (hFit : o+r ≤ N)
    (Z : Fin N → Bool)
    (hOld : ∀ i : Fin r, Z (blockEmb n (by omega : n+r≤N) i) = false)
    (hNew : ∀ i : Fin r, Z (blockEmb o hFit i) = false) (z : Fin r → Bool) :
    classicalRun (witnessSwapCodes n o r) (glue (blockEmb n (by omega : n+r≤N)) z Z) =
      glue (blockEmb o hFit) z Z := by
  have hN : n+r ≤ N := by omega
  funext j
  have hh := readBit_witnessSwapCodes hSep hFit (glue (blockEmb n hN) z Z) j.val
  rw [readBit_fin] at hh
  rw [glue_blockEmb_apply]
  by_cases h₁ : n≤j.val ∧ j.val<n+r
  · have h₂ : ¬(o≤j.val ∧ j.val<o+r) := by omega
    rw [dite_eq_right h₂]
    rw [ite_eq_left h₁] at hh
    let i : Fin r := ⟨j.val-n,by omega⟩
    have hOther : ¬(n≤o+i.val ∧ o+i.val<n+r) := by omega
    rw [show o+(j.val-n)=(blockEmb o hFit i).val by rw [blockEmb_apply_val]; dsimp [i]; omega,
      readBit_fin,glue_blockEmb_apply,dite_eq_right (by simpa only [blockEmb_apply_val,Nat.add_comm] using hOther)] at hh
    have hJ : blockEmb n hN i = j := Fin.ext (by rw [blockEmb_apply_val]; dsimp [i]; omega)
    exact (hh.trans (hNew i)).trans (((congrArg Z hJ).symm.trans (hOld i)).symm)
  · rw [ite_eq_right h₁] at hh
    by_cases h₂ : o≤j.val ∧ j.val<o+r
    · rw [dite_eq_left h₂]
      rw [ite_eq_left h₂] at hh
      let i : Fin r := ⟨j.val-o,by omega⟩
      rw [show n+(j.val-o)=(blockEmb n hN i).val by rw [blockEmb_apply_val]; dsimp [i]; omega,
        readBit_fin,glue_apply_emb] at hh
      exact hh
    · rw [ite_eq_right h₂,readBit_fin,glue_blockEmb_apply,dite_eq_right h₁] at hh
      simpa only [dite_eq_right h₂] using hh

private theorem preprocessedGates_wellFormed (V : UniformVerifierFamily) {n L : ℕ} (C : BoolCircuit n L) :
    ∀ g ∈ preprocessedGates V C, g.WellFormed (preprocessWidth V C) := by
  let o := preprocessOutput V C
  let N := preprocessWidth V C
  have hSep : n+V.witnessLength L ≤ o+L := by
    simp [o,preprocessOutput,preprocessBase]
    omega
  have hFit : (o+L)+V.witnessLength L ≤ N := by
    have := V.add_witnessLength_le L
    dsimp [N,preprocessWidth]
    omega
  have hw : o+V.width L ≤ N := le_rfl
  have ho : 0<o := by simp [o,preprocessOutput,preprocessBase]
  have hlt : o<N := by have := V.width_pos L; dsimp [N,preprocessWidth]; omega
  intro g hg
  simp only [preprocessedGates,List.mem_append] at hg
  rcases hg with ((hg | hg) | hg) | hg
  · exact (preprocessCodes_classical V C g hg).2
  · exact (witnessSwapCodes_classical hSep hFit g hg).2
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
    exact (V.wellFormed L k hk).shift hw
  · exact (isClassical_swapCodes ho hlt g hg).2

/-- Perform the Boolean preprocessing on the input basis state, move the
unmodified witness into the inner verifier, and measure its output. -/
noncomputable def preprocessedVerifier (V : UniformVerifierFamily) (L : ℕ → ℕ)
    (hL : ComputableInPolyTime L encUnary encUnary)
    (C : (n : ℕ) → BoolCircuit n (L n))
    (hC : ComputableInPolyTime (fun n => (C n).code) encUnary encCode) : UniformVerifierFamily where
  width n := preprocessWidth V (C n)
  gates n := preprocessedGates V (C n)
  computableInPolyTime_width := by
    have hR := V.computableInPolyTime_witnessLength.comp hL
    have hW := V.computableInPolyTime_width.comp hL
    have hO := computableInPolyTime_samplerOutputStart (ComputableInPolyTime.id' (encIn := encUnary)) hC
    fun_prop [preprocessWidth,preprocessOutput,preprocessBase]
  computableInPolyTime_gates := by
    have hId := ComputableInPolyTime.id' (encIn := encUnary)
    have hR := V.computableInPolyTime_witnessLength.comp hL
    have hB : ComputableInPolyTime (fun n => preprocessBase V (L n) n) encUnary encUnary := by
      unfold preprocessBase
      fun_prop
    have hA := computableInPolyTime_samplerOutputStart hId hC
    have hO : ComputableInPolyTime (fun n => preprocessOutput V (C n)) encUnary encUnary := by
      unfold preprocessOutput
      fun_prop
    have hCopy : ComputableInPolyTime (fun n => copyWireCodes (preprocessBase V (L n) n) n id)
        encUnary (encList encGateCode) := by
      unfold copyWireCodes
      apply ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hId)
      have hN := hB.comp (ComputableInPolyTime.fst encUnary encUnary)
      have hI := ComputableInPolyTime.snd encUnary encUnary
      have hT := ComputableInPolyTime.unary_add' hN hI
      have hCs := (ComputableInPolyTime.cons encUnary).comp (hI.prod (ComputableInPolyTime.const []))
      exact (ComputableInPolyTime.const false).prod (hT.prod hCs)
    have hS := shiftCodes_polytime hB (samplerClassicalCodes_polytime hId hC)
    have hSwap := witnessSwapCodes_polytime hId (ComputableInPolyTime.unary_add' hO hL) hR
    have hG := shiftCodes_polytime hO (V.computableInPolyTime_gates.comp hL)
    have hOut : ComputableInPolyTime (fun n => swapCodes (preprocessOutput V (C n)))
        encUnary (encList encGateCode) := by
      unfold swapCodes swapWireCodes
      fun_prop
    exact (((hCopy.listAppend' hS).listAppend' hSwap).listAppend' hG).listAppend' hOut
  le_width n := by simp [preprocessWidth,preprocessOutput,preprocessBase]; omega
  width_pos n := by simp [preprocessWidth,preprocessOutput,preprocessBase]
  wellFormed n := preprocessedGates_wellFormed V (C n)
  witnessLength n := V.witnessLength (L n)
  computableInPolyTime_witnessLength := V.computableInPolyTime_witnessLength.comp hL
  add_witnessLength_le n := by simp [preprocessWidth,preprocessOutput,preprocessBase]; omega

private theorem acceptProb_of_input_length (V : UniformVerifierFamily) {l : ℕ} (y : List Bool)
    (hy : y.length = l) (v : Qubits (V.witnessLength l)) :
    measureProb ((Circuit.ofCodes (V.width l) (V.gates l)).eval
      (embedState (blockEmb l (V.add_witnessLength_le l)) (inputState (V.width l) y) v))
      (accepting (V.width l)) = V.acceptProb y (hy.symm ▸ v) := by
  subst l
  rfl

/-- The witness is passed through unchanged. The equality holds for all
witness states, including superpositions across the entire witness block. -/
theorem preprocessedVerifier_acceptProb (V : UniformVerifierFamily) {L : ℕ → ℕ}
    (hL : ComputableInPolyTime L encUnary encUnary)
    {C : (n : ℕ) → BoolCircuit n (L n)}
    (hC : ComputableInPolyTime (fun n => (C n).code) encUnary encCode)
    (x y : List Bool) (hy : y.length = L x.length)
    (h : ∀ i : Fin (L x.length), (C x.length).eval interpretation (fun j => x.getD j.val false) i =
      y.getD i.val false)
    (v : Qubits (V.witnessLength (L x.length))) :
    (preprocessedVerifier V L hL C hC).acceptProb x v = V.acceptProb y (hy.symm ▸ v) := by
  let n := x.length
  let l := L n
  let r := V.witnessLength l
  let c := C n
  let o := preprocessOutput V c
  let N := preprocessWidth V c
  let e : Fin (V.width l) ↪ Fin N := blockEmb o (by rfl)
  let X := inputState N x
  let Y := inputState (V.width l) y
  let Z := classicalRun (preprocessCodes V c) X
  have hO : o = n+r+1+samplerOutputStart n c.code := rfl
  have hN : N=o+V.width l := rfl
  have hBlock : o+V.width l≤N := hN.ge
  have hSep : n+r≤o+l := by omega
  have hFit : (o+l)+r≤N := by
    have := V.add_witnessLength_le l
    change l+r≤V.width l at this
    omega
  let E : Fin r ↪ Fin N := blockEmb n (by omega)
  let D : Fin r ↪ Fin N := blockEmb (o+l) hFit
  let f : Fin r ↪ Fin (V.width l) := blockEmb l (V.add_witnessLength_le l)
  have hEmb : f.trans e = D := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    change (blockEmb o hBlock (f i)).val=(D i).val
    rw [blockEmb_apply_val]
    simp only [f,D,blockEmb_apply_val]
    omega
  have hY : Z ∘ e = Y := preprocess_run V c x rfl y hy h
  have hEvalE (i : Fin r) : (E i).val=n+i.val := by rw [show E=blockEmb n (by omega) from rfl,blockEmb_apply_val,Nat.add_comm]
  have hZold (i : Fin r) : Z (E i) = false := by
    have hOff (g : GateCode) (hg : g ∈ preprocessCodes V c) : g.2.1 ≠ n+i.val := by
      have hT := (preprocessTargets V c hg).1
      have hi := i.isLt
      change n+r<g.2.1 at hT
      omega
    rw [← readBit_fin Z (E i)]
    rw [hEvalE]
    rw [readBit_classicalRun_of_forall_ne hOff X,readBit_inputState (by omega : x.length≤N)]
    exact List.getD_eq_default _ _ (by change n≤n+i.val; omega)
  have hZnew (i : Fin r) : Z (D i) = false := by
    rw [← hEmb]
    change (Z ∘ e) (f i) = false
    rw [hY]
    change y.getD (f i).val false=false
    rw [show (f i).val=i.val+l from blockEmb_apply_val ..]
    exact List.getD_eq_default _ _ (by have hy' : y.length=l := hy; omega)
  have hPre : (Circuit.ofCodes N (preprocessCodes V c)).eval (embedState E X v) = embedState E Z v := by
    apply Circuit.eval_ofCodes_embedState (preprocessCodes_classical V c)
    intro z
    apply classicalRun_glue E
    · intro g hg i
      have hT := (preprocessTargets V c hg).1
      have hi := i.isLt
      rw [hEvalE]
      change n+r<g.2.1 at hT
      omega
    · intro g hg i hj
      have hT := (preprocessTargets V c hg).2 _ hj
      have hi := i.isLt
      rw [hEvalE] at hT
      change n+i.val<n ∨ n+r<n+i.val at hT
      omega
  have hSwap : (Circuit.ofCodes N (witnessSwapCodes n (o+l) r)).eval (embedState E Z v) =
      embedState D Z v := by
    apply Circuit.eval_ofCodes_embedState (witnessSwapCodes_classical hSep hFit)
    exact swapWitness_on_glue hSep hFit Z hZold hZnew
  have hGlue : glue e Y Z = Z := by
    funext j
    by_cases hj : ∃ i, e i=j
    · obtain ⟨i,rfl⟩ := hj
      exact (glue_apply_emb e Y Z i).trans (congrFun hY i).symm
    · exact glue_of_not _ _ _ (fun i hi => hj ⟨i,hi⟩)
  have hState : embedState D Z v = embedState e Z (embedState f Y v) := by
    rw [embedState_nested,hEmb,hGlue]
  let U := (Circuit.ofCodes (V.width l) (V.gates l)).eval (embedState f Y v)
  have ha : 0<o := by simp [o,preprocessOutput,preprocessBase]
  have hlt : o<N := by have := V.width_pos l; omega
  have hProb : measureProb ((Circuit.ofCodes N (swapCodes o)).eval (embedState e Z U)) (accepting N) =
      measureProb U (accepting (V.width l)) := by
    rw [Circuit.measureProb_eval_ofCodes (isClassical_swapCodes ha hlt),← measureProb_embedState_pullback e Z U]
    unfold measureProb
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    have hh : classicalRun (swapCodes o) j ∈ accepting N ↔ j ∘ e ∈ accepting (V.width l) := by
      rw [mem_accepting (by omega : 0<N),mem_accepting (V.width_pos l)]
      have h₀ := readBit_classicalRun_swapCodes ha hlt j
      rw [show readBit (classicalRun (swapCodes o) j) 0 =
          classicalRun (swapCodes o) j ⟨0,by omega⟩ from readBit_fin _ ⟨0,by omega⟩] at h₀
      have hAddr : (e ⟨0,V.width_pos l⟩).val=o := by
        exact (blockEmb_apply_val o hBlock ⟨0,V.width_pos l⟩).trans (zero_add _)
      have he : readBit j o = j (e ⟨0,V.width_pos l⟩) :=
        hAddr ▸ readBit_fin j (e ⟨0,V.width_pos l⟩)
      change classicalRun (swapCodes o) j ⟨0,by omega⟩ = true ↔ j (e ⟨0,V.width_pos l⟩) = true
      exact congrArg (· = true) (h₀.trans he) |>.to_iff
    by_cases hj : j ∘ e ∈ accepting (V.width l)
    · simp [hj,hh.mpr hj]
    · have hJ : ¬ classicalRun (swapCodes o) j ∈ accepting N := fun hc => hj (hh.mp hc)
      simp only [if_neg hJ,if_neg hj]
  have hLeft : (preprocessedVerifier V L hL C hC).acceptProb x v =
      measureProb ((Circuit.ofCodes N (swapCodes o)).eval (embedState e Z U)) (accepting N) := by
    change measureProb ((Circuit.ofCodes N (preprocessedGates V c)).eval (embedState E X v)) _ = _
    rw [preprocessedGates,Circuit.ofCodes_append,Circuit.ofCodes_append,Circuit.ofCodes_append,
      Circuit.eval_append,Circuit.eval_append,Circuit.eval_append,hPre,hSwap,hState,
      Circuit.ofCodes_map_shift (by rfl : o+V.width l≤N) (V.wellFormed l),
      Circuit.eval_mapWires_embedState]
    rfl
  rw [hLeft,hProb]
  exact acceptProb_of_input_length V y hy v

end QMA1D
