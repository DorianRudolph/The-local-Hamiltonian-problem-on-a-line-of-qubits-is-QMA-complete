import QMA1D.BinaryCanonicalMachine
import QMA1D.BinaryRationalNormalize
import QMA1D.TuringMachineKeepInput
import QMA1D.TuringMachineZip

/-! A polynomial-time machine for rational normalization, using the checked
Euclidean algorithm and two checked divisions. -/

namespace QMA1D

open Turing

private abbrev Column := Bool × Bool
private abbrev NormColumn := Column × Bool

private def normInput (xs : List Column) : List NormColumn :=
  xs.zip (binaryPairedGCDWord xs)

private def numeratorColumn (x : NormColumn) : Column := (x.1.1,x.2)
private def denominatorColumn (x : NormColumn) : Column := (x.1.2,x.2)

private def normalizerNumerator (xs : List NormColumn) : List Bool :=
  binaryDivisionQuotientWord (xs.map numeratorColumn)

private def denominatorInput : NormColumn ⊕ Bool → Option Column
  | .inl x => some (denominatorColumn x)
  | .inr _ => none

private def normalizerDenominator (xs : List (NormColumn ⊕ Bool)) : List Bool :=
  binaryDivisionQuotientWord (xs.filterMap denominatorInput)

private def untagNormalizer : (NormColumn ⊕ Bool) ⊕ Bool → Option (Bool ⊕ Bool)
  | .inl (.inr a) => some (.inl a)
  | .inr b => some (.inr b)
  | .inl (.inl _) => none

private theorem taggedZip_concat {A B : Type} (xs : List A) (ys : List B) (h : xs.length=ys.length) :
    taggedZip (xs.map Sum.inl++ys.map Sum.inr)=xs.zip ys := by
  simp only [taggedZip,taggedLeft,taggedRight,List.filterMap_append,List.filterMap_map,Function.comp_def,
    Sum.elim_inl,Sum.elim_inr,List.filterMap_none,List.append_nil,List.nil_append,List.zip_eq_zipWith]
  have hx : xs.filterMap (fun x => some x)=xs := by simp
  have hy : ys.filterMap (fun y => some y)=ys := by simp
  rw [hx,hy,← List.reverse_zipWith h,List.reverse_reverse]

private noncomputable def normInput_polytime :
    TM2ComputableInPolyTime (fun xs : List Column => xs) (fun ys : List NormColumn => ys) normInput := by
  have he : (fun xs : List Column => taggedZip (xs.map Sum.inl++(binaryPairedGCDWord xs).map Sum.inr))=normInput := by
    funext xs
    exact taggedZip_concat xs _ (binaryPairedGCDWord_length xs).symm
  rw [← he]
  let F := machineKeepInput_polytime binaryPairedGCDWord_polytime (false,false) false
  let G := taggedZip_polytime (false,false) false
  let H := machineComposition_polytime F G (Sum.inr false : Column ⊕ Bool)
  exact H

private noncomputable def normalizerNumerator_polytime :
    TM2ComputableInPolyTime (fun xs : List NormColumn => xs) (fun ys : List Bool => ys) normalizerNumerator := by
  unfold normalizerNumerator
  simp only [← List.filterMap_eq_map']
  exact machineComposition_polytime (g := binaryDivisionQuotientWord)
    (wordFilterMap_polytime (fun x => some (numeratorColumn x)) (false,false))
    binaryDivisionQuotientWord_polytime (false,false)

private noncomputable def normalizerDenominator_polytime :
    TM2ComputableInPolyTime (fun xs : List (NormColumn ⊕ Bool) => xs) (fun ys : List Bool => ys)
      normalizerDenominator :=
  machineComposition_polytime (wordFilterMap_polytime denominatorInput (false,false))
    binaryDivisionQuotientWord_polytime (false,false)

private theorem denominatorInput_tagged (xs : List NormColumn) (ns : List Bool) :
    (xs.map Sum.inl++ns.map Sum.inr).filterMap denominatorInput=xs.map denominatorColumn := by
  simp only [List.filterMap_append,List.filterMap_map,Function.comp_def,denominatorInput,List.filterMap_none,
    List.filterMap_eq_map',List.append_nil]

private theorem untagNormalizer_tagged (xs : List NormColumn) (ns ds : List Bool) :
    (((xs.map Sum.inl++ns.map Sum.inr).map Sum.inl++ds.map Sum.inr).filterMap untagNormalizer)=
      ns.map Sum.inl++ds.map Sum.inr := by
  simp only [List.filterMap_append,List.filterMap_map,List.map_append,List.map_map,Function.comp_def,
    untagNormalizer,List.filterMap_none,List.filterMap_eq_map',List.nil_append]

/-- Divide both magnitudes by their gcd and keep the two resulting words in
separate tagged segments. Inputs use equally wide binary columns. -/
def binaryPairedNormalizeWord (xs : List Column) : List (Bool ⊕ Bool) :=
  let word := normInput xs
  (normalizerNumerator word).map Sum.inl++
    (binaryDivisionQuotientWord (word.map denominatorColumn)).map Sum.inr

noncomputable def binaryPairedNormalizeWord_polytime :
    TM2ComputableInPolyTime (fun xs : List Column => xs) (fun ys : List (Bool ⊕ Bool) => ys)
      binaryPairedNormalizeWord := by
  let A := machineKeepInput_polytime normalizerNumerator_polytime ((false,false),false) false
  let B := machineKeepInput_polytime normalizerDenominator_polytime (.inr false) false
  let C := machineComposition_polytime normInput_polytime A ((false,false),false)
  let D := machineComposition_polytime C B (.inr false)
  let E := machineComposition_polytime D (wordFilterMap_polytime untagNormalizer (.inr false)) (.inr false)
  have he : (fun xs : List Column =>
      let w := normInput xs
      let a := w.map Sum.inl++(normalizerNumerator w).map Sum.inr
      ((a.map Sum.inl++(normalizerDenominator a).map Sum.inr).filterMap untagNormalizer)) =
      binaryPairedNormalizeWord := by
    funext xs
    dsimp only [binaryPairedNormalizeWord,normalizerDenominator]
    rw [untagNormalizer_tagged,denominatorInput_tagged]
  rw [← he]
  exact E

theorem binaryValueLE_injective_width (xs ys : List Bool) (hw : xs.length=ys.length)
    (hv : binaryValueLE xs=binaryValueLE ys) : xs=ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons a xs ih =>
    cases ys with
    | nil => cases hw
    | cons b ys =>
      have hw' : xs.length=ys.length := Nat.succ.inj hw
      change a.toNat+2*binaryValueLE xs=b.toNat+2*binaryValueLE ys at hv
      cases a <;> cases b <;> simp only [Bool.toNat_false,Bool.toNat_true,zero_add] at hv
      · rw [ih ys hw' (by omega)]
      · omega
      · omega
      · rw [ih ys hw' (by omega)]

private theorem zip_map_norm (xs : List Column) (gs : List Bool) :
    (xs.zip gs).map numeratorColumn=(xs.map Prod.fst).zip gs ∧
    (xs.zip gs).map denominatorColumn=(xs.map Prod.snd).zip gs := by
  rw [List.zip_map_left,List.zip_map_left]
  exact ⟨rfl,rfl⟩

private theorem padColumns_eq_zip (xs ys : List Bool) (h : xs.length=ys.length) :
    binaryPadColumns xs ys=xs.zip ys := by
  induction xs generalizing ys with
  | nil =>
    have e : ys=[] := List.length_eq_zero_iff.mp h.symm
    subst ys
    rfl
  | cons a xs ih =>
    cases ys with
    | nil => cases h
    | cons b ys => simp only [binaryPadColumns,List.zip_cons_cons,ih ys (Nat.succ.inj h)]

/-- On a positive denominator, the machine emits the same two binary words as
the rational compiler's normalization routine. -/
theorem binaryPairedNormalizeWord_exact (xs : List Column) (hp : 0<binaryValueLE (xs.map Prod.snd)) :
    let r := binaryRationalNormalize (xs.map Prod.fst) (xs.map Prod.snd)
    binaryPairedNormalizeWord xs=r.numerator.map Sum.inl++r.denominator.map Sum.inr := by
  intro r
  let a := xs.map Prod.fst
  let b := xs.map Prod.snd
  let gs := binaryPairedGCDWord xs
  let oldG := (binaryGCDColumns (max a.length b.length) (max a.length b.length) a b).1
  have hgs := binaryPairedGCDWord_value xs
  have hOld := (binaryGCDColumns_spec a b (le_max_left ..) (le_max_right ..)).1
  have hEq : binaryValueLE gs=binaryValueLE oldG := hgs.trans hOld.symm
  have hG : 0<binaryValueLE gs := hgs ▸ Nat.gcd_pos_of_pos_right _ hp
  have hG' : 0<binaryValueLE oldG := hEq ▸ hG
  have hz : (normInput xs).map numeratorColumn=binaryPadColumns a gs := by
    rw [normInput,(zip_map_norm xs gs).1,padColumns_eq_zip _ _]
    rw [binaryPairedGCDWord_length,List.length_map]
  have hw : (normInput xs).map denominatorColumn=binaryPadColumns b gs := by
    rw [normInput,(zip_map_norm xs gs).2,padColumns_eq_zip _ _]
    rw [binaryPairedGCDWord_length,List.length_map]
  have quotient_value (u : List Bool) :
      binaryValueLE (binaryDivideColumns gs u).quotient=binaryValueLE (binaryDivideColumns oldG u).quotient := by
    rw [binaryDivision_quotient u gs hG,binaryDivision_quotient u oldG hG',hEq]
  have numerator_eq :
      (binaryDivideColumns gs a).quotient=r.numerator :=
    binaryValueLE_injective_width _ _ ((binaryDivideColumns_cost a gs).1.trans (binaryDivideColumns_cost a oldG).1.symm)
      (quotient_value a)
  have denominator_eq :
      (binaryDivideColumns gs b).quotient=r.denominator :=
    binaryValueLE_injective_width _ _ ((binaryDivideColumns_cost b gs).1.trans (binaryDivideColumns_cost b oldG).1.symm)
      (quotient_value b)
  have hPad (u : List Bool) (hu : gs.length≤u.length) :
      binaryDivisionQuotientWord (binaryPadColumns u gs)=(binaryDivideColumns gs u).quotient := by
    let cs := binaryPadColumns u gs
    have hc := binaryPadColumns_value u gs
    have hv : 0<binaryValueLE (cs.map Prod.snd) := hc.2.symm ▸ hG
    have hlen : (binaryPadColumns u gs).length=u.length := by
      rw [binaryPadColumns_length,max_eq_left hu]
    apply binaryValueLE_injective_width
    · exact (binaryDivideColumns_cost (cs.map Prod.fst) (cs.map Prod.snd)).1.trans
        ((List.length_map _).trans (hlen.trans (binaryDivideColumns_cost u gs).1.symm))
    · rw [binaryDivisionQuotientWord,binaryDivision_quotient _ _ hv,binaryDivision_quotient u gs hG,hc.1,hc.2]
  have ha : gs.length≤a.length := by simp only [gs,a,binaryPairedGCDWord_length,List.length_map,le_refl]
  have hb : gs.length≤b.length := by simp only [gs,b,binaryPairedGCDWord_length,List.length_map,le_refl]
  dsimp only [binaryPairedNormalizeWord,normalizerNumerator]
  rw [hz,hw,hPad a ha,hPad b hb,numerator_eq,denominator_eq]

end QMA1D
