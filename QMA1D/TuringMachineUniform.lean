import QMA1D.TuringMachineTaggedMap
import QMA1D.TuringMachineIteration

/-! Composition and looping depend on the encoded-machine hardware and its
time bound, independently of the types used to state correctness. -/

namespace QMA1D

open Turing

def machineHardware {X Y A B : Type} {ea : X → List A} {eb : Y → List B} {f : X → Y}
    (F : TM2ComputableInPolyTime ea eb f) : TM2ComputableAux A B × Polynomial ℕ :=
  (F.toTM2ComputableAux,F.time)

theorem compositionHardware_congr {X Y Z X' Y' Z' A B C : Type}
    {ea : X → List A} {eb : Y → List B} {ec : Z → List C} {f : X → Y} {g : Y → Z}
    {ea' : X' → List A} {eb' : Y' → List B} {ec' : Z' → List C} {f' : X' → Y'} {g' : Y' → Z'}
    {F : TM2ComputableInPolyTime ea eb f} {G : TM2ComputableInPolyTime eb ec g}
    {F' : TM2ComputableInPolyTime ea' eb' f'} {G' : TM2ComputableInPolyTime eb' ec' g'}
    (hF : machineHardware F=machineHardware F') (hG : machineHardware G=machineHardware G') (blank : B) :
    machineHardware (machineComposition_polytime F G blank)=
      machineHardware (machineComposition_polytime F' G' blank) := by
  obtain ⟨F,tF,pF⟩ := F
  obtain ⟨F',tF',pF'⟩ := F'
  obtain ⟨G,tG,pG⟩ := G
  obtain ⟨G',tG',pG'⟩ := G'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hF
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hG
  rfl

theorem keepInputHardware_congr {X Y X' Y' A B : Type} [Fintype B]
    {ea : X → List A} {eb : Y → List B} {f : X → Y}
    {ea' : X' → List A} {eb' : Y' → List B} {f' : X' → Y'}
    {F : TM2ComputableInPolyTime ea eb f} {F' : TM2ComputableInPolyTime ea' eb' f'}
    (hF : machineHardware F=machineHardware F') (a : A) (b : B) :
    machineHardware (machineKeepInput_polytime F a b)=machineHardware (machineKeepInput_polytime F' a b) := by
  obtain ⟨F,tF,pF⟩ := F
  obtain ⟨F',tF',pF'⟩ := F'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hF
  rfl

theorem encodedFanoutHardware_congr {X Y Z X' Y' Z' A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    {ea : X → List A} {eb : Y → List B} {ec : Z → List C} {f : X → Y} {g : X → Z}
    {ea' : X' → List A} {eb' : Y' → List B} {ec' : Z' → List C} {f' : X' → Y'} {g' : X' → Z'}
    {F : TM2ComputableInPolyTime ea eb f} {G : TM2ComputableInPolyTime ea ec g}
    {F' : TM2ComputableInPolyTime ea' eb' f'} {G' : TM2ComputableInPolyTime ea' ec' g'}
    (hF : machineHardware F=machineHardware F') (hG : machineHardware G=machineHardware G')
    (a : A) (b : B) (c : C) :
    machineHardware (machineEncodedFanout_polytime F G a b c)=
      machineHardware (machineEncodedFanout_polytime F' G' a b c) := by
  obtain ⟨F,tF,pF⟩ := F
  obtain ⟨F',tF',pF'⟩ := F'
  obtain ⟨G,tG,pG⟩ := G
  obtain ⟨G',tG',pG'⟩ := G'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hF
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hG
  rfl

theorem encodedIterationHardware_congr {X S X' S' A : Type} [Fintype A]
    {ea : S → List A} {f : S → S} {ea' : S' → List A} {f' : S' → S'}
    {F : TM2ComputableInPolyTime ea ea f} {F' : TM2ComputableInPolyTime ea' ea' f'}
    (hF : machineHardware F=machineHardware F') (blank : A) (W : Polynomial ℕ)
    (n : X → ℕ) (s : X → S) (n' : X' → ℕ) (s' : X' → S')
    (h : ∀ x j, j ≤ n x → (ea ((f^[j]) (s x))).length ≤ W.eval (n x+(ea (s x)).length))
    (h' : ∀ x j, j ≤ n' x → (ea' ((f'^[j]) (s' x))).length ≤ W.eval (n' x+(ea' (s' x)).length)) :
    machineHardware (machineEncodedIteration_polytime F blank n s W h)=
      machineHardware (machineEncodedIteration_polytime F' blank n' s' W h') := by
  obtain ⟨F,tF,pF⟩ := F
  obtain ⟨F',tF',pF'⟩ := F'
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj hF
  rfl

end QMA1D
