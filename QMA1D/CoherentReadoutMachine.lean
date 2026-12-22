import QMA1D.CoherentControlMachine

/-! Classical gate emission for the coherent basis changes, signed parity and
fair branch. The input specifies the actual wire addresses and Pauli axes. -/

namespace QMA1D

open Turing

inductive ReadoutTemplate
  | basisX | basisY | basisZ | parity | sign | fair | coin
  deriving DecidableEq

instance : Fintype ReadoutTemplate :=
  ⟨{.basisX,.basisY,.basisZ,.parity,.sign,.fair,.coin},by intro x; cases x <;> decide⟩

private def ReadoutTemplate.gates : ReadoutTemplate → List (CircuitPairInstruction 4)
  | .basisX => controlledPauliReadout .X 0 1 (by decide)
  | .basisY => controlledPauliReadout .Y 0 1 (by decide)
  | .basisZ => controlledPauliReadout .Z 0 1 (by decide)
  | .parity => applyControlledReadoutBit 0 1 2 (by decide) (by decide) (by decide)
  | .sign => [cnotInstruction 0 1 (by decide)]
  | .fair => controlledHadamardCircuit 0 1 (by decide)
  | .coin => [hadamardInstruction 0 1 (by decide)]

private def readoutTags : List ReadoutTemplate := [.basisX,.basisY,.basisZ,.parity,.sign,.fair,.coin]

private def readoutTemplateTable : List (ReadoutTemplate × CircuitPairInstruction 4) :=
  readoutTags.flatMap (fun t => t.gates.map (fun g => (t,g)))

private theorem readoutTemplateTable_filter (t : ReadoutTemplate) :
    (readoutTemplateTable.filter (fun x => t=x.1))=t.gates.map (fun g => (t,g)) := by
  have ha (a : ReadoutTemplate) :
      ((a.gates.map (fun g => (a,g))).filter (fun x => t=x.1))=
        if t=a then a.gates.map (fun g => (a,g)) else [] := by
    by_cases h : t=a <;> simp [List.filter_map,h,Function.comp_def]
  simp only [readoutTemplateTable,List.filter_flatMap,ha]
  cases t <;> simp [readoutTags,List.flatMap_cons]

def readoutRecord {w : ℕ} (t : ReadoutTemplate) (i j k : Fin w) : CircuitTemplateInput ReadoutTemplate :=
  ⟨t,w,![i.val,j.val,k.val,i.val],by
    intro l
    fin_cases l <;> simp [Matrix.cons_val]⟩

def basisTag : PauliAxis → ReadoutTemplate
  | .X => .basisX
  | .Y => .basisY
  | .Z => .basisZ

private theorem readoutRecord_exact {w : ℕ} (t : ReadoutTemplate) (i j k : Fin w)
    (g : List (CircuitPairInstruction w))
    (h : (t.gates.map (fun a =>
      ((![i.val,j.val,k.val,i.val] : Fin 4 → ℕ) a.left,
        (![i.val,j.val,k.val,i.val] : Fin 4 → ℕ) a.right,a.gate)))=g.map circuitPairSignature) :
    circuitTemplateResult readoutTemplateTable (readoutRecord t i j k)=circuitPairTape g := by
  apply circuitTemplateResult_exact
  rw [show (readoutRecord t i j k).tag=t from rfl,readoutTemplateTable_filter,List.map_map]
  exact h

private theorem basisRecord_exact {w : ℕ} {flag : Fin w} (s : ControlledPauliSite flag) :
    circuitTemplateResult readoutTemplateTable (readoutRecord (basisTag s.axis) flag s.wire flag)=
      circuitPairTape s.controlled := by
  apply readoutRecord_exact
  obtain ⟨a,i,hi⟩ := s
  cases a <;> rfl

private theorem parityRecord_exact {w : ℕ} {flag out : Fin w} (s : ControlledPauliSite flag)
    (hfo : flag≠out) (h : s.wire≠out) :
    circuitTemplateResult readoutTemplateTable (readoutRecord .parity flag s.wire out)=
      circuitPairTape (applyControlledReadoutBit flag s.wire out s.wellPlaced.symm hfo h) := by
  apply readoutRecord_exact
  rfl

def branchRecords {w : ℕ} {out : Fin w} (b : CoherentPauliBranch out) :
    List (CircuitTemplateInput ReadoutTemplate) :=
  (b.sites.map (fun s => readoutRecord (basisTag s.axis) b.flag s.wire b.flag))++
    (b.sites.reverse.map (fun s => readoutRecord .parity b.flag s.wire out))++
    (if b.negative then [readoutRecord .sign b.flag out b.flag] else [])

private theorem circuitPairTape_append {w : ℕ} (g h : List (CircuitPairInstruction w)) :
    circuitPairTape (g++h)=circuitPairTape g++circuitPairTape h := by
  simp only [circuitPairTape,encodedRows,List.flatMap_append]

private theorem basisRecords_exact {w : ℕ} {flag : Fin w} (ss : List (ControlledPauliSite flag)) :
    (ss.flatMap (fun s => circuitTemplateResult readoutTemplateTable
      (readoutRecord (basisTag s.axis) flag s.wire flag)))=
      circuitPairTape (ss.flatMap ControlledPauliSite.controlled) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [List.flatMap_cons,List.flatMap_cons,ih,basisRecord_exact,circuitPairTape_append]

private theorem parityRecords_exact {w : ℕ} {flag out : Fin w} (hfo : flag≠out)
    (ss : List (ControlledPauliSite flag)) (h : ∀ s∈ss, s.wire≠out) :
    (ss.reverse.flatMap (fun s => circuitTemplateResult readoutTemplateTable
      (readoutRecord .parity flag s.wire out)))=circuitPairTape (controlledWordParityCircuit flag out hfo ss h) := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    simp only [List.reverse_cons,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
      controlledWordParityCircuit,circuitPairTape_append,ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    rw [parityRecord_exact s hfo (h s (List.mem_cons_self ..))]

private theorem branchRecords_exact {w : ℕ} {out : Fin w} (b : CoherentPauliBranch out) :
    ((branchRecords b).map (circuitTemplateResult readoutTemplateTable)).flatten=circuitPairTape b.circuit := by
  have hs : circuitTemplateResult readoutTemplateTable (readoutRecord .sign b.flag out b.flag)=
      circuitPairTape [cnotInstruction b.flag out b.flag_ne_out] :=
    readoutRecord_exact .sign b.flag out b.flag _ (by rfl)
  unfold branchRecords CoherentPauliBranch.circuit controlledSignedPauliWordCircuit
  simp only [List.map_append,List.flatten_append,List.map_map,Function.comp_def,circuitPairTape_append]
  have hB := basisRecords_exact b.sites
  have hP := parityRecords_exact b.flag_ne_out b.sites b.sites_ne_out
  simp only [List.flatten_eq_flatMap,List.flatMap_map,Function.comp_def,id] at *
  rw [hB,hP]
  cases b.negative <;> simp [hs,circuitPairTape,encodedRows]

private theorem fairRecord_exact {w : ℕ} (fair out : Fin w) (hf : fair≠out) :
    circuitTemplateResult readoutTemplateTable (readoutRecord .fair fair out fair)=
      circuitPairTape (controlledHadamardCircuit fair out hf) := readoutRecord_exact .fair fair out fair _ (by rfl)

private theorem allBranchRecords_exact {w : ℕ} {out : Fin w} (bs : List (CoherentPauliBranch out)) :
    ((bs.flatMap branchRecords).map (circuitTemplateResult readoutTemplateTable)).flatten=
      circuitPairTape (bs.flatMap CoherentPauliBranch.circuit) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.flatMap_cons,List.map_append,List.flatten_append,branchRecords_exact,ih,circuitPairTape_append]

structure CoherentReadoutMachineInput where
  width : ℕ
  output : Fin width
  branches : List (CoherentPauliBranch output)
  fair : Fin width
  fairDistinct : fair≠output

def readoutRecords (p : CoherentReadoutMachineInput) : List (CircuitTemplateInput ReadoutTemplate) :=
  p.branches.flatMap branchRecords++[readoutRecord .fair p.fair p.output p.fair]

def coherentReadoutEncoding (p : CoherentReadoutMachineInput) : List (Option (CircuitTemplateLetter ReadoutTemplate)) :=
  encodedRows circuitTemplateInputWord (readoutRecords p)

private def coherentReadoutResult (p : CoherentReadoutMachineInput) : List (CircuitPairInstruction p.width) :=
  coherentSamplerReadoutCircuit p.branches p.fair p.fairDistinct

/-- Emit the exact arbitrary-wire gate tape for a sequence of coherently
controlled Pauli branches and the final fair branch. -/
noncomputable def coherentSamplerReadout_polytime :
    TM2ComputableInPolyTime coherentReadoutEncoding (fun p => circuitPairTape (coherentReadoutResult p)) id := by
  let F := circuitTemplateBatch_polytime readoutTemplateTable
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h : ((readoutRecords p).map (circuitTemplateResult readoutTemplateTable)).flatten=
      circuitPairTape (coherentReadoutResult p) := by
    simp only [readoutRecords,coherentReadoutResult,coherentSamplerReadoutCircuit,List.map_append,List.flatten_append,
      allBranchRecords_exact,fairRecord_exact p.fair p.output p.fairDistinct,List.map_cons,List.map_nil,
      List.flatten_cons,List.flatten_nil,List.append_nil,circuitPairTape_append]
  simpa only [coherentReadoutEncoding,id,h] using F.outputsFun (readoutRecords p)

def trialReadoutInput (zs : List ℤ) {n : ℕ} (term : Fin zs.length → XYZPauliTerm n) : CoherentReadoutMachineInput :=
  ⟨trialWidth zs n,trialOutput zs n,List.ofFn (trialBranch zs term),trialFlagGlobal zs n (Fin.last zs.length),
    trialFlagGlobal_ne_output zs n (Fin.last zs.length)⟩

/-- Emit the Pauli and fair-coin suffix of the paper's coherent trial. -/
noncomputable def trialReadoutGates_polytime :
    TM2ComputableInPolyTime
      (fun p : Σ (zs : List ℤ) (n : ℕ), Fin zs.length → XYZPauliTerm n => coherentReadoutEncoding (trialReadoutInput p.1 p.2.2))
      (fun p : Σ w, List (CircuitPairInstruction w) => circuitPairTape p.2)
      (fun p => ⟨trialWidth p.1 p.2.1,trialReadoutGates p.1 p.2.2⟩) := by
  let F := coherentSamplerReadout_polytime
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  exact F.outputsFun (trialReadoutInput p.1 p.2.2)

private def coinRecords {w : ℕ} (spare : Fin w) (wires : List (Fin w)) :
    List (CircuitTemplateInput ReadoutTemplate) :=
  wires.reverse.map (fun q => readoutRecord .coin q spare q)

private theorem coinRecords_exact {w : ℕ} (spare : Fin w) (wires : List (Fin w))
    (h : ∀ i∈wires, i≠spare) :
    ((coinRecords spare wires).map (circuitTemplateResult readoutTemplateTable)).flatten=
      circuitPairTape (coinHadamardCircuit spare wires h) := by
  induction wires with
  | nil => rfl
  | cons g gs ih =>
    have hg : circuitTemplateResult readoutTemplateTable (readoutRecord .coin g spare g)=
        circuitPairTape [hadamardInstruction g spare (h g (List.mem_cons_self ..))] :=
      readoutRecord_exact .coin g spare g _ (by rfl)
    simp only [coinRecords,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,List.flatten_append,
      List.flatten_cons,List.flatten_nil,List.append_nil,coinHadamardCircuit,circuitPairTape_append,hg]
    exact congrArg (·++circuitPairTape [hadamardInstruction g spare (h g (List.mem_cons_self ..))])
      (ih (fun u hu => h u (List.mem_cons_of_mem _ hu)))

def trialCoinEncoding (zs : List ℤ) : List (Option (CircuitTemplateLetter ReadoutTemplate)) :=
  encodedRows circuitTemplateInputWord (coinRecords (trialSpare zs) (trialCoinWires zs))

/-- Emit the Hadamard prefix from its aligned unary wire records. -/
noncomputable def trialCoinGates_polytime :
    TM2ComputableInPolyTime trialCoinEncoding (fun zs => circuitPairTape (trialCoinGates zs)) id := by
  let F := circuitTemplateBatch_polytime readoutTemplateTable
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro zs
  have he : ((coinRecords (trialSpare zs) (trialCoinWires zs)).map
      (circuitTemplateResult readoutTemplateTable)).flatten=circuitPairTape (trialCoinGates zs) := by
    unfold trialCoinGates
    apply coinRecords_exact
  simpa only [trialCoinEncoding,he,id] using F.outputsFun (coinRecords (trialSpare zs) (trialCoinWires zs))

private theorem circuitPairTape_liftLeft {w : ℕ} (g : List (CircuitPairInstruction w)) (n : ℕ) :
    circuitPairTape (g.map (CircuitPairInstruction.liftLeft n))=circuitPairTape g := by
  simp only [circuitPairTape,encodedRows,List.flatMap_map,Function.comp_def]
  rfl

abbrev CoherentTrialMachineInput := Σ (zs : List ℤ) (n : ℕ), Fin zs.length → XYZPauliTerm n

def trialBasisTape (p : CoherentTrialMachineInput) : List (Option (CircuitTemplateLetter ReadoutTemplate)) :=
  coherentReadoutEncoding (trialReadoutInput p.1 p.2.2)

private def trialPrefixEncoding (p : CoherentTrialMachineInput) :
    List (Option (CircuitTemplateLetter ReadoutTemplate) ⊕ Option ReversibleControlLetter) :=
  (trialCoinEncoding p.1).map Sum.inl++(trialSelectorTape p.1).map Sum.inr

abbrev CoherentTrialLetter :=
  (Option (CircuitTemplateLetter ReadoutTemplate) ⊕ Option ReversibleControlLetter) ⊕
    Option (CircuitTemplateLetter ReadoutTemplate)

def coherentTrialEncoding (p : CoherentTrialMachineInput) : List CoherentTrialLetter :=
  (trialPrefixEncoding p).map Sum.inl++(trialBasisTape p).map Sum.inr

private def coherentTrialResult (p : CoherentTrialMachineInput) : Σ w, List (CircuitPairInstruction w) :=
  ⟨trialWidth p.1 p.2.1,coherentTrialCircuit p.1 p.2.2⟩

/-- Assemble the exact coherent trial gate list from the prepared coin,
reversible selector and signed Pauli address records. -/
noncomputable def coherentTrialCircuit_polytime :
    TM2ComputableInPolyTime coherentTrialEncoding
      (fun p : Σ w, List (CircuitPairInstruction w) => circuitPairTape p.2) coherentTrialResult := by
  let F := trialCoinGates_polytime
  let G := trialSelectorGates_polytime
  let H := trialReadoutGates_polytime
  let A : TM2ComputableInPolyTime (fun p : CoherentTrialMachineInput => trialCoinEncoding p.1)
      (fun zs => circuitPairTape (trialCoinGates zs)) (fun p => p.1) :=
    {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=fun p => F.outputsFun p.1}
  let B : TM2ComputableInPolyTime (fun p : CoherentTrialMachineInput => trialSelectorTape p.1)
      (fun p : Σ w, List (CircuitPairInstruction w) => circuitPairTape p.2)
      (fun p => ⟨trialSelectorWidth p.1,trialSelectorGates p.1⟩) :=
    {toTM2ComputableAux:=G.toTM2ComputableAux,time:=G.time,outputsFun:=fun p => G.outputsFun p.1}
  let P := machineEncodedAppend_polytime A B none none none
  let M := machineEncodedAppend_polytime P H (.inl none) none none
  refine {toTM2ComputableAux:=M.toTM2ComputableAux,time:=M.time,outputsFun:=?_}
  intro p
  have he : circuitPairTape (coherentTrialResult p).2=
      (circuitPairTape (trialCoinGates p.1)++circuitPairTape (trialSelectorGates p.1))++
        circuitPairTape (trialReadoutGates p.1 p.2.2) := by
    simp only [coherentTrialResult,coherentTrialCircuit,circuitPairTape_append,circuitPairTape_liftLeft,List.append_assoc]
  simpa only [he,coherentTrialEncoding,trialPrefixEncoding,trialBasisTape] using M.outputsFun p

private theorem branchRecords_length {w : ℕ} {out : Fin w} (b : CoherentPauliBranch out) :
    (branchRecords b).length≤2*b.sites.length+1 := by
  cases h : b.negative <;> simp [branchRecords,h] <;> omega

private theorem branchRecords_width {w : ℕ} {out : Fin w} (b : CoherentPauliBranch out)
    (r : CircuitTemplateInput ReadoutTemplate) (hr : r∈branchRecords b) : r.width=w := by
  simp only [branchRecords,List.mem_append,List.mem_map] at hr
  rcases hr with (⟨s,_,rfl⟩|⟨s,_,rfl⟩)|h
  · rfl
  · rfl
  · split at h
    · have he := List.mem_singleton.mp h
      rw [he]
      rfl
    · exact (List.not_mem_nil h).elim

private theorem branchListRecords_length {w : ℕ} {out : Fin w} (bs : List (CoherentPauliBranch out))
    (h : ∀ b∈bs, b.sites.length≤2) : (bs.flatMap branchRecords).length≤5*bs.length := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    have hb := branchRecords_length b
    have hc := h b (List.mem_cons_self ..)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.flatMap_cons,List.length_append,List.length_cons]
    omega

private theorem coherentReadoutEncoding_length_le (p : CoherentReadoutMachineInput) (h : ∀ b∈p.branches, b.sites.length≤2) :
    (coherentReadoutEncoding p).length≤(5*p.branches.length+1)*(p.width+3) := by
  have hw (r : CircuitTemplateInput ReadoutTemplate) (hr : r∈readoutRecords p) : r.width=p.width := by
    simp only [readoutRecords,List.mem_append,List.mem_flatMap,List.mem_singleton] at hr
    rcases hr with ⟨b,_,hb⟩ | rfl
    · exact branchRecords_width b r hb
    · rfl
  have hs : (readoutRecords p).length≤5*p.branches.length+1 := by
    simp only [readoutRecords,List.length_append,List.length_cons,List.length_nil]
    exact Nat.add_le_add_right (branchListRecords_length p.branches h) 1
  apply (encodedRows_length_le _ _ (p.width+2) (fun r hr => ?_)).trans (Nat.mul_le_mul_right _ hs)
  rw [circuitTemplateInputWord,circuitTemplateWord_length,hw r hr]

private theorem trialBranch_sites_length (zs : List ℤ) {n : ℕ} (term : Fin zs.length → XYZPauliTerm n)
    (i : Fin zs.length) : (trialBranch zs term i).sites.length≤2 := by
  simp only [trialBranch,coherentXYZBranch,coherentXYZSites,List.length_map]
  exact xyzTermReadoutSites_length (term i)

private theorem trialBasisTape_length_le (p : CoherentTrialMachineInput) :
    (trialBasisTape p).length≤(5*p.1.length+1)*(trialWidth p.1 p.2.1+3) := by
  let q := trialReadoutInput p.1 p.2.2
  have h (b : CoherentPauliBranch q.output) (hb : b∈q.branches) : b.sites.length≤2 := by
    change b∈List.ofFn (trialBranch p.1 p.2.2) at hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact trialBranch_sites_length p.1 p.2.2 i
  have he : q.branches.length=p.1.length := List.length_ofFn
  have hb := coherentReadoutEncoding_length_le q h
  rw [he] at hb
  exact hb

private theorem trialCoinEncoding_length_le (zs : List ℤ) :
    (trialCoinEncoding zs).length≤dyadicVerifierSamplingBits zs*(trialSelectorWidth zs+3) := by
  have hl : (coinRecords (trialSpare zs) (trialCoinWires zs)).length=dyadicVerifierSamplingBits zs := by
    simp only [coinRecords,trialCoinWires,List.length_map,List.length_reverse,List.length_ofFn]
  rw [← hl]
  apply encodedRows_length_le
  intro r hr
  simp only [coinRecords,List.mem_map] at hr
  obtain ⟨i,_,rfl⟩ := hr
  rw [circuitTemplateInputWord,circuitTemplateWord_length]
  rfl

theorem coherentTrialEncoding_length_le (p : CoherentTrialMachineInput) :
    let W := trialSelectorWidth p.1
    let B := (p.1.length+1)*(4+6*(dyadicVerifierSamplingBits p.1+1))
    (coherentTrialEncoding p).length ≤ dyadicVerifierSamplingBits p.1*(W+3)+
      3*B*(W+3)+(5*p.1.length+1)*(trialWidth p.1 p.2.1+3) := by
  intro W B
  have hc := trialCoinEncoding_length_le p.1
  have hs := reversibleControlEncoding_length_le (trialSelectorMachineInput p.1)
  have hg := (trialSelector_size p.1).2.1
  have hS : (trialSelectorTape p.1).length≤3*B*(W+3) :=
    hs.trans (Nat.mul_le_mul hg (by unfold W trialSelectorWidth; change (trialSelector p.1).next+3≤_; omega))
  have hb := trialBasisTape_length_le p
  simp only [coherentTrialEncoding,trialPrefixEncoding,List.length_append,List.length_map]
  exact Nat.add_le_add (Nat.add_le_add hc hS) hb

end QMA1D
