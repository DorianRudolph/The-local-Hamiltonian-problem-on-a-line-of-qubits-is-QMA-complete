import QMA1D.ResponseWideRadix
import QMA1D.ResponseBinaryWitness

/-! The supplied inverse-action witness as integer literals. Reading the file is a
term-elaboration step. The numerical certificate must still be checked in Lean. -/

namespace QMA1D

open Lean Lean.Elab Term

private def responseWitnessRowGrid (entryType : Expr) (entry : Nat → Expr) : TermElabM Expr := do
  let rowBlock := mkApp (mkConst ``Array [Level.zero]) entryType
  let blockGroup := mkApp (mkConst ``Array [Level.zero]) rowBlock
  let mut groups : Array Expr := #[]
  for g in [:32] do
    let mut blocks : Array Expr := #[]
    for b in [:min 32 (1023 - 32 * g)] do
      let mut rows : Array Expr := #[]
      for r in [:64] do
        rows := rows.push (entry (2048 * g + 64 * b + r))
      blocks := blocks.push (← Meta.mkArrayLit entryType rows.toList)
    groups := groups.push (← Meta.mkArrayLit rowBlock blocks.toList)
  Meta.mkArrayLit blockGroup groups.toList

elab "includeResponseWitness " path:str : term => do
  let bytes ← responseReadWitnessBytes path.getString
  responseWitnessRowGrid (Lean.mkConst ``Nat) (fun i => mkNatLit (responsePackWitnessRow bytes i))

-- Produce candidate packed actions as literals. The block theorems check them in the kernel.
elab "deriveResponsePackedActions " path:str : term => do
  let bytes ← responseReadWitnessBytes path.getString
  let rows : Array Nat := Array.ofFn (n := 65472) (fun i => responsePackWitnessRow bytes i.val)
  let X : Matrix (Fin 65472) Unit GaussianInt := fun i _ =>
    let p := rows[i.val]!
    ⟨responseWideWitnessSigned p, responseWideWitnessSigned (p >>> 1920)⟩
  let action := responseFastStencilMultiply X
  responseWitnessRowGrid (Lean.mkConst ``GaussianInt) fun i =>
    let z := action ⟨i % 65472, Nat.mod_lt _ (by decide)⟩ ()
    mkApp3 (Lean.mkConst ``Zsqrtd.mk) (mkIntLit (-1)) (mkIntLit z.re) (mkIntLit z.im)

-- The real and imaginary words occupy separate 24-digit blocks with 16 guard bits per word.
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private noncomputable def responseWitnessPayload : Array (Array (Array Nat)) :=
  includeResponseWitness "../data/active_inverse_witness.bin"

private noncomputable def responseWitnessRow (i : Fin 65472) : ℕ :=
  let chunks := responseWitnessPayload[i.val / 2048]!
  let rows := chunks[i.val / 64 % 32]!
  rows[i.val % 64]!

/-- The witness's little-endian pairs of signed 64-bit numerators, at denominator (2^{62}). -/
noncomputable def responseStoredWitnessNumerator : Matrix (Fin 65472) (Fin 24) GaussianInt :=
  fun i j =>
    ⟨responseWideWitnessWord (responseWitnessRow i) j,
      responseWideWitnessWord (responseWitnessRow i >>> 1920) j⟩

/-- All 24 columns of a stored witness row, ready for one packed sparse product. -/
noncomputable def responseStoredPackedWitness : Matrix (Fin 65472) Unit GaussianInt :=
  fun i _ =>
    ⟨responseWideWitnessSigned (responseWitnessRow i),
      responseWideWitnessSigned (responseWitnessRow i >>> 1920)⟩

theorem responseStoredPackedWitness_eq :
    responseStoredPackedWitness = responsePackColumns responseWitnessRadius responseStoredWitnessNumerator := by
  apply Matrix.ext
  intro i j
  cases j
  apply Zsqrtd.ext
  · rw [responsePackColumns_re]
    exact responseWideWitnessSigned_eq _
  · rw [responsePackColumns_im]
    exact responseWideWitnessSigned_eq _

/-- Each component of the supplied witness has the signed 64-bit bound. -/
theorem responseStoredWitness_component_bound (i : Fin 65472) (j : Fin 24) :
    |(responseStoredWitnessNumerator i j).re| ≤ (2 : ℤ)^63 ∧
    |(responseStoredWitnessNumerator i j).im| ≤ (2 : ℤ)^63 :=
  ⟨responseWideWitnessWord_bound _ _, responseWideWitnessWord_bound _ _⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem responseStoredWitness_sample :
    responseStoredWitnessNumerator 0 0 = ⟨-28845296726524, -112863733747844⟩ ∧
    responseStoredWitnessNumerator 0 23 = ⟨-2645093423, -7057987045⟩ ∧
    responseStoredWitnessNumerator 12345 7 = ⟨-787953329717, 365742764839⟩ ∧
    responseStoredWitnessNumerator 65471 23 = ⟨-680858658101, -371145206631⟩ := by
  decide +kernel

end QMA1D
