import CslibFrontier.Computability.Circuit.Quantum.Reversible.Sampling
import CslibFrontier.Computability.Circuit.Quantum.Input

/-! The reversible compiler's input and output registers inside a larger
native circuit. -/

namespace QMA1D

open Cslib.Quantum Cslib.Quantum.GateCode Cslib.Quantum.Reversible
open Cslib.Circuits Cslib.Circuits.Boolean

private theorem ket_as_injective {m : ℕ} : Function.Injective (ket (ι := Fin m → Bool)) := by
  intro x y he
  by_contra hn
  have h := congrArg (fun v : Qubits m => v.ofLp x) he
  simp [ket_apply,hn] at h

private theorem glue_id {m N : ℕ} (e : Fin m ↪ Fin N) (y : Fin N → Bool) :
    glue e (y∘e) y=y := by
  funext j
  by_cases hj : ∃ i, e i=j
  · obtain ⟨i,rfl⟩ := hj
    rw [glue_apply_emb]
    rfl
  · exact glue_of_not _ _ _ (fun i hi => hj ⟨i,hi⟩)

/-- A shifted classical circuit evaluates its selected register in the
ambient state, with all other wires left in place. -/
theorem classicalRun_shift_glue {o m N : ℕ} {gs : List GateCode}
    (h : o+m≤N) (hg : IsClassical m gs) (y : Fin N → Bool) :
    classicalRun (gs.map (shift o)) y =
      glue (blockEmb o h) (classicalRun gs (y ∘ blockEmb o h)) y := by
  let e : Fin m ↪ Fin N := blockEmb o h
  have hshift : IsClassical N (gs.map (shift o)) := by
    intro g hm
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hm
    exact ⟨(hg c hc).1,(hg c hc).2.shift h⟩
  apply ket_as_injective
  rw [← Circuit.eval_ofCodes_ket hshift,Circuit.ofCodes_map_shift h (fun g hg' => (hg g hg').2)]
  have hInput : ket y=embedState e y (ket (y ∘ e)) := by
    rw [embedState_ket,glue_id]
  rw [show (Circuit.ofCodes m gs).mapWires (blockEmb o h) =
    (Circuit.ofCodes m gs).mapWires e from rfl,hInput,Circuit.eval_mapWires_embedState,
    Circuit.eval_ofCodes_ket hg,embedState_ket]

/-- Once the selected input block has been populated, the copied output of the
shifted reversible compiler agrees with the typed Boolean circuit. -/
theorem samplerClassicalCodes_shift_output {m n o N : ℕ}
    (C : Circuit signature n m) (h : o+samplerWidth n C.code≤N)
    (y : Fin N → Bool) (x : Fin n → Bool)
    (hInput : y ∘ blockEmb o h = inputState (samplerWidth n C.code) (List.ofFn x))
    (i : Fin m) :
    readBit (classicalRun ((samplerClassicalCodes n C.code).map (shift o)) y)
      (o+samplerOutputStart n C.code+i.val) = C.eval interpretation x i := by
  let w := samplerWidth n C.code
  let e : Fin w ↪ Fin N := blockEmb o h
  let q : Fin w := ⟨samplerOutputStart n C.code+i.val,by
    have hi := i.isLt
    simp only [w,samplerWidth,Cslib.Circuits.Circuit.code,List.length_ofFn]
    omega⟩
  have hAddr : (e q).val = o+samplerOutputStart n C.code+i.val := by
    simp [q,e,Nat.add_left_comm,Nat.add_comm]
  rw [← hAddr,readBit_fin,classicalRun_shift_glue h (isClassical_samplerClassicalCodes n C.code),
    glue_apply_emb,hInput]
  exact (readBit_fin _ q).symm.trans (congrFun (samplerReadout_classicalRun C x) i)

/-- Copy a list of bit addresses below a fresh output block. -/
def copyWireCodes (offset count : ℕ) (source : ℕ → ℕ) : List GateCode :=
  (List.range count).map fun i => (false,offset+i,[source i])

theorem copyWireCodes_classical {N offset count : ℕ} {source : ℕ → ℕ}
    (hW : offset+count≤N) (hs : ∀ i<count, source i<offset) :
    IsClassical N (copyWireCodes offset count source) := by
  intro g hg
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  have hI := List.mem_range.mp hi
  have hS := hs i hI
  refine ⟨rfl,by simp,by simp; omega,?_⟩
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl | rfl <;> omega

theorem copyWireCodes_xor {N offset count : ℕ} {source : ℕ → ℕ}
    (hW : offset+count≤N) (hs : ∀ i<count, source i<offset)
    (y : Fin N → Bool) {i : ℕ} (hi : i<count) :
    readBit (classicalRun (copyWireCodes offset count source) y) (offset+i)=
      (readBit y (offset+i) ^^ readBit y (source i)) := by
  let gs := copyWireCodes offset count source
  have hLT : ∀ g∈gs, target g<N := by
    intro g hg
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp hj
    change offset+j<N
    omega
  have hn : (gs.map target).Nodup := by
    unfold gs copyWireCodes
    rw [List.map_map]
    exact List.nodup_range.map (fun _ _ he => Nat.add_left_cancel he)
  have hRead : ∀ g∈gs, ∀ g'∈gs, target g∉controls g' := by
    intro g hg g' hg'
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg'
    have hh := hs k (List.mem_range.mp hk)
    change offset+j∉[source k]
    simp
    omega
  have hmem : (false,offset+i,[source i]) ∈ gs := List.mem_map_of_mem (List.mem_range.mpr hi)
  simpa [GateCode.target,GateCode.controls] using readBit_classicalRun_of_mem hLT hn hRead y hmem

theorem copyWireCodes_read {N offset count : ℕ} {source : ℕ → ℕ}
    (hW : offset+count≤N) (hs : ∀ i<count, source i<offset)
    (y : Fin N → Bool) {i : ℕ} (hi : i<count) (hz : readBit y (offset+i)=false) :
    readBit (classicalRun (copyWireCodes offset count source) y) (offset+i)=readBit y (source i) := by
  simp [copyWireCodes_xor hW hs y hi,hz]

theorem copyWireCodes_read_other {N offset count q : ℕ} {source : ℕ → ℕ}
    (hq : q<offset ∨ offset+count≤q) (y : Fin N → Bool) :
    readBit (classicalRun (copyWireCodes offset count source) y) q=readBit y q := by
  apply readBit_classicalRun_of_forall_ne _ y
  intro g hg
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  have := List.mem_range.mp hi
  change offset+i≠q
  omega

/-- The classical input copy on a subspace with an already fixed input,
expressed by the corresponding unconditional flips. -/
def fixedInputCopies (x : List Bool) (offset : ℕ) : List GateCode :=
  ((List.range x.length).filter (fun i => x.getD i false)).map (fun i => (false,offset+i,[]))

theorem fixedInputCopies_classical {N offset : ℕ} {x : List Bool} (h : offset+x.length≤N) :
    IsClassical N (fixedInputCopies x offset) := by
  intro g hg
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  have hi' := List.mem_range.mp (List.mem_filter.mp hi).1
  exact ⟨rfl,by simp,by simp,by simp; omega⟩

theorem fixedInputCopies_read {N offset : ℕ} {x : List Bool} (h : offset+x.length≤N)
    (y : Fin N → Bool) {i : ℕ} (hi : i<x.length) :
    readBit (classicalRun (fixedInputCopies x offset) y) (offset+i) =
      (readBit y (offset+i) ^^ x.getD i false) := by
  let gs := fixedInputCopies x offset
  have hLT : ∀ g∈gs, target g<N := by
    intro g hg
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hg
    have := List.mem_range.mp (List.mem_filter.mp hk).1
    change offset+k<N
    omega
  by_cases hb : x.getD i false=true
  · have hn : (gs.map target).Nodup := by
      unfold gs fixedInputCopies
      rw [List.map_map]
      exact (List.nodup_range.filter _).map (fun _ _ he => Nat.add_left_cancel he)
    have hRead : ∀ g∈gs, ∀ g'∈gs, target g∉controls g' := by
      intro g _ g' hg'
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hg'
      simp
    have hmem : (false,offset+i,[]) ∈ gs :=
      List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hi,hb⟩)
    rw [hb]
    simpa [GateCode.target,GateCode.controls] using readBit_classicalRun_of_mem hLT hn hRead y hmem
  · have hb' : x.getD i false=false := Bool.eq_false_iff.mpr hb
    simp only [hb',Bool.xor_false]
    apply readBit_classicalRun_of_forall_ne _ y
    intro g hg he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hg
    have hh : j=i := Nat.add_left_cancel he
    exact hb (hh ▸ (List.mem_filter.mp hj).2)

theorem fixedInputCopies_read_other {N offset q : ℕ} (x : List Bool)
    (hq : q<offset ∨ offset+x.length≤q) (y : Fin N → Bool) :
    readBit (classicalRun (fixedInputCopies x offset) y) q=readBit y q := by
  apply readBit_classicalRun_of_forall_ne _ y
  intro g hg
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
  have hi' := List.mem_range.mp (List.mem_filter.mp hi).1
  change offset+i≠q
  omega

private theorem classicalRun_copy_eq_fixed {N offset : ℕ} {x : List Bool}
    (hl : x.length≤offset) (hN : offset+x.length≤N) (y : Fin N → Bool)
    (hy : ∀ i<x.length, readBit y i=x.getD i false) :
    classicalRun (copyWireCodes offset x.length id) y=classicalRun (fixedInputCopies x offset) y := by
  apply funext_readBit
  intro q
  by_cases h : offset≤q ∧ q<offset+x.length
  · let i := q-offset
    have hi : i<x.length := by dsimp [i]; omega
    have hq : q=offset+i := by dsimp [i]; omega
    rw [hq,copyWireCodes_xor (source := id) hN (fun j hj => hj.trans_le hl) y hi,
      fixedInputCopies_read hN y hi]
    change (readBit y (offset+i) ^^ readBit y i)=_
    rw [hy i hi]
  · have hq : q<offset ∨ offset+x.length≤q := by omega
    rw [copyWireCodes_read_other hq,fixedInputCopies_read_other x hq]


/-- On arbitrary superpositions with a fixed basis input, replacing each
input-copy control by its fixed value preserves the entire output state. -/
theorem eval_copyWireCodes_of_fixedInput {N offset : ℕ} {x : List Bool}
    (hl : x.length≤offset) (hN : offset+x.length≤N) (v : Qubits N)
    (hv : ∀ y, v.ofLp y≠0 → ∀ i<x.length, readBit y i=x.getD i false) :
    (Circuit.ofCodes N (copyWireCodes offset x.length id)).eval v =
      (Circuit.ofCodes N (fixedInputCopies x offset)).eval v := by
  classical
  conv_lhs => rw [← sum_smul_ket v]
  conv_rhs => rw [← sum_smul_ket v]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro y _
  simp only [map_smul]
  by_cases h : v.ofLp y=0
  · simp [h]
  · rw [Circuit.eval_ofCodes_ket (copyWireCodes_classical (source := id) hN (fun j hj => hj.trans_le hl)),
      Circuit.eval_ofCodes_ket (fixedInputCopies_classical hN),classicalRun_copy_eq_fixed hl hN y (hv y h)]

end QMA1D
