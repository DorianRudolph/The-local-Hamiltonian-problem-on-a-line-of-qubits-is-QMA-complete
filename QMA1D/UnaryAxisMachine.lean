import QMA1D.UnaryTapeArithmetic

/-! Division and residue modulo three on a unary tape. -/

namespace QMA1D

open Turing

private def axisStep (r : Fin 3) (_ : Unit) : Fin 3 × Option Unit :=
  (r+1,if r=2 then some () else none)

private theorem axisStep_exact (r : Fin 3) (n : ℕ) :
    columnScan axisStep (fun _ => []) r (unaryRationalWord n)=unaryRationalWord ((r.val+n)/3) := by
  induction n generalizing r with
  | zero =>
    have h : r.val/3=0 := Nat.div_eq_of_lt r.isLt
    rw [Nat.add_zero,h]
    rfl
  | succ n ih =>
    fin_cases r
    · change columnScan axisStep (fun _ => []) 1 (unaryRationalWord n)=_
      simpa only [show (0 : Fin 3).val=0 from rfl,show (1 : Fin 3).val=1 from rfl,
        show 0+(n+1)=1+n by omega] using ih 1
    · change columnScan axisStep (fun _ => []) 2 (unaryRationalWord n)=_
      simpa only [show (1 : Fin 3).val=1 from rfl,show (2 : Fin 3).val=2 from rfl,
        show 1+(n+1)=2+n by omega] using ih 2
    · change ()::columnScan axisStep (fun _ => []) 0 (unaryRationalWord n)=_
      rw [ih]
      have hR : (((fun i : Fin 3 => i) ⟨2,by decide⟩).val+(n+1))/3=n/3+1 := by
        change (2+(n+1))/3=n/3+1
        omega
      simp only [show (0 : Fin 3).val=0 from rfl,Nat.zero_add,hR]
      rfl

noncomputable def unaryDivideThree_polytime :
    TM2ComputableInPolyTime unaryRationalWord unaryRationalWord (·/3) := by
  let F := columnScanOptional_polytime (0 : Fin 3) axisStep (fun _ => none) ()
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (unaryRationalWord p)
  change TM2OutputsInTime F.tm _ (some ((columnScan axisStep (fun _ => []) 0 (unaryRationalWord p)).reverse.map _)) _ at h
  rw [axisStep_exact] at h
  simpa only [unaryRationalWord,List.reverse_replicate,show (0 : Fin 3).val=0 from rfl,Nat.zero_add] using h

private def axisResidue (r : Fin 3) (_ : Unit) : Fin 3 × Option Bool :=
  (r+1,none)

private theorem axisResidue_exact (a r : Fin 3) (n : ℕ) :
    columnScan axisResidue (fun s => [decide (s=a)]) r (unaryRationalWord n)=
      [decide ((r.val+n)%3=a.val)] := by
  induction n generalizing r with
  | zero =>
    simp only [unaryRationalWord,List.replicate_zero,columnScan,Nat.add_zero,
      Nat.mod_eq_of_lt r.isLt,Fin.val_inj]
  | succ n ih =>
    change columnScan axisResidue (fun s => [decide (s=a)]) (r+1) (unaryRationalWord n)=_
    rw [ih]
    simp only [Fin.val_add,show (1 : Fin 3).val=1 from rfl]
    have h : ((r.val+1)%3+n)%3=(r.val+(n+1))%3 := by omega
    rw [h]

noncomputable def unaryResidueThree_polytime (a : Fin 3) :
    TM2ComputableInPolyTime unaryRationalWord (fun b => [b]) (fun n => decide (n%3=a.val)) := by
  let F := columnScanOptional_polytime (0 : Fin 3) axisResidue (fun s => some (decide (s=a))) false
  refine {toTM2ComputableAux:=F.toTM2ComputableAux,time:=F.time,outputsFun:=?_}
  intro p
  have h := F.outputsFun (unaryRationalWord p)
  change TM2OutputsInTime F.tm _
    (some ((columnScan axisResidue (fun s => [decide (s=a)]) 0 (unaryRationalWord p)).reverse.map _)) _ at h
  simp only [axisResidue_exact,show (0 : Fin 3).val=0 from rfl,Nat.zero_add,List.reverse_singleton] at h
  exact h

end QMA1D
