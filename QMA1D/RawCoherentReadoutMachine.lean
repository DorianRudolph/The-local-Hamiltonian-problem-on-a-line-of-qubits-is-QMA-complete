import QMA1D.RawCoherentReadoutFrames

/-! Connect the generated readout records to the verifier's quantum gates. -/

namespace QMA1D

open Turing

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

private theorem rawReadoutTermCount (p : RawVerifierInstance) :
    (rawCoherentNumerators p).length=xyzPauliTermCount p.bounds.sites := by
  rw [rawCoherentNumerators_exact]
  exact List.length_ofFn

def rawCoherentTrialInput (p : RawVerifierInstance) : CoherentTrialMachineInput :=
  ⟨rawCoherentNumerators p,p.bounds.sites,fun i =>
    (xyzPauliTermIndex p.bounds.sites).symm (Fin.cast (rawReadoutTermCount p) i)⟩

private theorem branchTermTape_exact (p : RawVerifierInstance)
    (i : Fin (rawCoherentNumerators p).length) :
    let q := rawCoherentTrialInput p
    readoutTermTape (rawReadoutDimensions p,decide ((rawCoherentNumerators p)[i.val]<0),i.val) =
      encodedRows circuitTemplateInputWord (branchRecords (trialBranch q.1 q.2.2 i)) := by
  intro q
  let zs := rawCoherentNumerators p
  let n := p.bounds.sites
  let t : XYZPauliTerm n := q.2.2 i
  have hi : (xyzPauliTermIndex n t).val=i.val := by
    change ((xyzPauliTermIndex n) ((xyzPauliTermIndex n).symm (Fin.cast (rawReadoutTermCount p) i))).val=_
    rw [Equiv.apply_symm_apply,Fin.val_cast]
  have hFlag : (trialFlagGlobal zs n (Fin.castSucc i)).val=
      samplerFlagAddress (rawVerifierCoinCount p+1) i.val := by
    change (trialFlag zs (Fin.castSucc i)).val=_
    rw [trialFlag_address,← rawVerifierCoinCount_matches]
    rfl
  change readoutTermTape (rawReadoutDimensions p,decide (zs[i.val]<0),i.val) =
    encodedRows circuitTemplateInputWord (branchRecords (trialBranch zs (fun j => q.2.2 j) i))
  have hB (a : PauliAxis) (q : Fin (n-1)) :
      (xyzPauliTermIndex n (.inr (.inl (q,a)))).val=
        1+(3*q.val+(match a with | .X => 0 | .Y => 1 | .Z => 2)) := by
    have hf : (xyzPauliTermIndex n (.inr (.inl (q,a)))).val =
        1+((match a with | .X => 0 | .Y => 1 | .Z => 2)+3*q.val) := by cases a <;> rfl
    rw [hf]
    omega
  have hS (a : PauliAxis) (q : Fin n) :
      (xyzPauliTermIndex n (.inr (.inr (q,a)))).val=
        1+((n-1)*3+(3*q.val+(match a with | .X => 0 | .Y => 1 | .Z => 2))) := by
    have hf : (xyzPauliTermIndex n (.inr (.inr (q,a)))).val =
        1+((n-1)*3+((match a with | .X => 0 | .Y => 1 | .Z => 2)+3*q.val)) := by cases a <;> rfl
    rw [hf]
    omega
  unfold trialBranch
  change readoutTermTape (rawReadoutDimensions p,decide (zs[i.val]<0),i.val) =
    encodedRows circuitTemplateInputWord (branchRecords (coherentXYZBranch (trialData zs)
      (trialFlagGlobal zs n (Fin.castSucc i)) (trialOutput zs n)
      (trialFlagGlobal_ne_output zs n (Fin.castSucc i)) (fun j => trialData_ne_flag zs j _) (trialData_ne_output zs)
      t (decide (zs[i.val]<0))))
  have hOut : (trialOutput zs n).val=trialSelectorWidth zs+n := rfl
  have hData (j : Fin n) : (trialData zs j).val=trialSelectorWidth zs+j.val := rfl
  have hRead (tag : ReadoutTemplate) (a b c : Fin (trialWidth zs n)) :
      circuitTemplateInputWord (readoutRecord tag a b c)=
        circuitTemplateWord (trialWidth zs n) tag ![a.val,b.val,c.val,a.val] := rfl
  have hW : trialWidth zs n=trialSelectorWidth zs+n+1 := by simp only [trialWidth,Nat.add_assoc]
  rcases t with _|⟨e,axis⟩|⟨j,axis⟩
  · have h0 : i.val=0 := hi.symm
    simp only [readoutTermTape,rawReadoutDimensions,h0,ite_true,List.nil_append,branchRecords,coherentXYZBranch,
      coherentXYZSites,xyzTermReadoutSites,List.map_nil,List.reverse_nil,hRead,hFlag,hOut,hW]
    by_cases hz : zs[i.val]<0 <;>
      simp only [h0] at hz <;>
      simp only [hz,ite_true,ite_false,decide_true,decide_false,Bool.false_eq_true,readoutPacket,encodedRows,
        List.flatMap_cons,List.flatMap_nil,List.append_nil,hRead,hFlag,hOut,hW,h0,n,zs]
  · have he := hB axis e
    have hLt := e.isLt
    cases axis <;>
      simp only [readoutTermTape,rawReadoutDimensions,branchRecords,coherentXYZBranch,coherentXYZSites,
        xyzTermReadoutSites,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.singleton_append,hRead,hFlag,hOut,hW,hData,basisTag,bondLeft,bondRight] at hi he ⊢
    all_goals
      have hi0 : i.val≠0 := by omega
      have hj : i.val-1<3*(p.bounds.sites-1) := by omega
      have hd : (i.val-1)/3=e.val := by omega
      have ha : (i.val-1)%3 = (i.val-1-3*e.val) := by omega
      rw [ha]
      have hAX : i.val-1-3*e.val=0 ∨ i.val-1-3*e.val=1 ∨ i.val-1-3*e.val=2 := by omega
      rcases hAX with hAX|hAX|hAX <;> try omega
      all_goals
        by_cases hz : zs[i.val]<0 <;>
          simp only [hi0,hj,hd,hAX,hz,ite_true,ite_false,decide_true,decide_false,Bool.false_eq_true,
            Nat.reduceEqDiff,readoutPacket,encodedRows,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
            List.append_nil,List.nil_append,List.append_assoc,hRead,hFlag,hOut,hData,n,zs,bondLeft,bondRight,Nat.add_assoc]
  · have he := hS axis j
    cases axis <;>
      simp only [readoutTermTape,rawReadoutDimensions,branchRecords,coherentXYZBranch,coherentXYZSites,
        xyzTermReadoutSites,List.map_cons,List.map_nil,List.reverse_cons,List.reverse_nil,List.nil_append,
        List.singleton_append,hRead,hFlag,hOut,hW,hData,basisTag] at hi he ⊢
    all_goals
      have hi0 : i.val≠0 := by omega
      have hj : ¬ i.val-1<3*(p.bounds.sites-1) := by omega
      have hd : (i.val-1-3*(p.bounds.sites-1))/3=j.val := by omega
      have ha : (i.val-1)%3 = (i.val-1-3*(n-1)-3*j.val) := by omega
      rw [ha]
      have hAX : i.val-1-3*(n-1)-3*j.val=0 ∨ i.val-1-3*(n-1)-3*j.val=1 ∨
          i.val-1-3*(n-1)-3*j.val=2 := by omega
      rcases hAX with hAX|hAX|hAX <;> try omega
      all_goals
        by_cases hz : zs[i.val]<0 <;>
          simp only [hi0,hj,hd,hAX,hz,ite_true,ite_false,decide_true,decide_false,Bool.false_eq_true,
            Nat.reduceEqDiff,readoutPacket,encodedRows,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
            List.append_nil,List.nil_append,List.append_assoc,hRead,hFlag,hOut,hData,n,zs,Nat.add_assoc]

private theorem rawPauliBranchRecords_exact (p : RawVerifierInstance) :
    ((rawReadoutTermFrames p).map readoutTermTape).flatten =
      encodedRows circuitTemplateInputWord
        ((List.ofFn (trialBranch (rawCoherentTrialInput p).1 (rawCoherentTrialInput p).2.2)).flatMap branchRecords) := by
  let zs := rawCoherentNumerators p
  let q := rawCoherentTrialInput p
  have he : rawReadoutTermFrames p = List.ofFn (fun i : Fin zs.length =>
      (rawReadoutDimensions p,decide (zs[i.val]<0),i.val)) := by
    apply List.ext_getElem
    · simp [rawReadoutTermFrames,rawCoherentReadoutSigns,zs]
    · intro i hi hj
      simp only [rawReadoutTermFrames,rawCoherentReadoutSigns,List.getElem_map,List.getElem_zipIdx,List.getElem_ofFn,
        Nat.zero_add,zs]
  rw [he,List.map_ofFn]
  unfold encodedRows
  rw [List.flatMap_assoc,List.flatMap_def,List.map_ofFn]
  exact congrArg List.flatten (congrArg List.ofFn (funext (branchTermTape_exact p)))

private noncomputable def rawReadoutFairRecord_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape id (fun p =>
      let q := rawCoherentTrialInput p
      let F := trialFlagGlobal q.1 q.2.1 (Fin.last q.1.length)
      encodedRows circuitTemplateInputWord [readoutRecord .fair F (trialOutput q.1 q.2.1) F]) := by
  let a := verifierLayoutBlank
  let C := UnaryTapeRoutine.constant (encoding := rawVerifierInputTape)
  let k : UnaryTapeRoutine rawVerifierInputTape :=
    ⟨fun p => rawVerifierCoinCount p+1,unaryThen rawCoinCount_polytime (.add .input (.constant 1))⟩
  let i : UnaryTapeRoutine rawVerifierInputTape := ⟨_,rawTermCount_polytime⟩
  let mul := UnaryTapeRoutine.mul (encoding := rawVerifierInputTape) a
  let add := UnaryTapeRoutine.add (encoding := rawVerifierInputTape) a
  let flag := (add k (mul (add i (C 1)) (add (C 4) (mul (C 6) k)))).pred
  let out : UnaryTapeRoutine rawVerifierInputTape := ⟨_,rawCoherentReadout_polytime⟩
  let w : UnaryTapeRoutine rawVerifierInputTape := ⟨_,rawCoherentCopyWidth_polytime⟩
  let R := circuitTemplateRowOn_polytime a ReadoutTemplate.fair w ![flag,out,flag,flag]
  refine {toTM2ComputableAux:=R.toTM2ComputableAux,time:=R.time,outputsFun:=?_}
  intro p
  have hFlag : flag.value p=(trialFlagGlobal (rawCoherentNumerators p) p.bounds.sites
      (Fin.last (rawCoherentNumerators p).length)).val := by
    change (rawVerifierCoinCount p+1+((rawVerifierNumerators p).length+1)*(4+6*(rawVerifierCoinCount p+1))).pred=_
    rw [show (rawVerifierNumerators p).length=(rawCoherentNumerators p).length from by
      simp only [rawCoherentNumerators,List.length_map],Nat.pred_eq_sub_one]
    change samplerFlagAddress (rawVerifierCoinCount p+1) (rawCoherentNumerators p).length=
      (trialFlag (rawCoherentNumerators p) (Fin.last (rawCoherentNumerators p).length)).val
    rw [trialFlag_address,← rawVerifierCoinCount_matches]
    rfl
  have hAddr : out.value p=(trialOutput (rawCoherentNumerators p) p.bounds.sites).val := rfl
  have hWidth : w.value p=trialWidth (rawCoherentNumerators p) p.bounds.sites := rfl
  have hRoles (l : Fin 4) : (![flag,out,flag,flag] l).value p =
      ![flag.value p,out.value p,flag.value p,flag.value p] l := by
    fin_cases l <;> rfl
  have hw (tag : ReadoutTemplate) {width : ℕ} (a b c : Fin width) :
      circuitTemplateInputWord (readoutRecord tag a b c)=
        circuitTemplateWord width tag ![a.val,b.val,c.val,a.val] := rfl
  simpa only [hRoles,hFlag,hAddr,hWidth,id,rawCoherentTrialInput,encodedRows,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,hw] using R.outputsFun p

/-- Generate the complete Pauli readout record tape, including the final
controlled fair branch, from the original verifier input. -/
noncomputable def rawCoherentReadoutTape_polytime :
    TM2ComputableInPolyTime rawVerifierInputTape trialBasisTape rawCoherentTrialInput := by
  let F := machineCollect_polytime rawCoherentPauliBranchRecords_polytime rawReadoutFairRecord_polytime
    verifierLayoutBlank none
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  simpa only [id,rawPauliBranchRecords_exact,trialBasisTape,coherentReadoutEncoding,readoutRecords,
    trialReadoutInput,encodedRows,List.flatMap_append] using F.outputsFun p

/-- Lower the generated Pauli record tape to the exact readout gates. -/
noncomputable def rawCoherentReadoutGates_polytime :=
  machineComposition_polytime rawCoherentReadoutTape_polytime trialReadoutGates_polytime none

end QMA1D
