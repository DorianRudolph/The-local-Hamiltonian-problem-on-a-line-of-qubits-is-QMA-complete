import Lean.Elab.Term

/-! Decode the little-endian pairs of signed integers supplied with the response certificate. -/

namespace QMA1D

open Lean Lean.Elab Term

private def responseReadWord (bytes : ByteArray) (start : Nat) : Nat := Id.run do
  let mut word := 0
  for i in [:8] do
    word := word + (bytes[start + i]!.toNat <<< (8 * i))
  return word

def responsePackWitnessRow (bytes : ByteArray) (row : Nat) : Nat := Id.run do
  let mut re := 0
  let mut im := 0
  for j in [:24] do
    let start := row * 384 + 16 * j
    re := re + ((responseReadWord bytes start ^^^ 2^63) <<< (80 * j))
    im := im + ((responseReadWord bytes (start + 8) ^^^ 2^63) <<< (80 * j))
  return re + (im <<< 1920)

def responseReadWitnessBytes (path : String) : TermElabM ByteArray := do
  let ctx ← readThe Lean.Core.Context
  let file := System.FilePath.mk ctx.fileName
  let some root := file.parent
    | throwError "Cannot determine the witness path from {file}."
  let bytes ← IO.FS.readBinFile (root / path)
  let expectedSize : Nat := 65472 * 24 * 16
  if bytes.size != expectedSize then
    throwError "Unexpected witness size {bytes.size}. Expected {expectedSize} bytes."
  pure bytes

end QMA1D
