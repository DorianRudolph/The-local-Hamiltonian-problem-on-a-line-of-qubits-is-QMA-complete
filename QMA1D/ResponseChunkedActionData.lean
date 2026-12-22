import QMA1D.ResponseChunkedAction

/-! Generate candidates by the original sparse row action. Soundness is checked independently. -/

namespace QMA1D

open Lean Lean.Elab Term

private def responseCandidateInputRow (bytes : ByteArray) (i : Fin 65472) : GaussianInt :=
  let word := responsePackWitnessRow bytes i.val
  ⟨responseWideWitnessSigned word, responseWideWitnessSigned (word >>> 1920)⟩

private def responseCandidateActionRow (X : Matrix (Fin 65472) Unit GaussianInt)
    (r : Fin 65536) : GaussianInt :=
  match responseCertificateReducedRow r with
  | some i => responseFastStencilMultiply X i ()
  | none => responseFullWindowStencil (responseLiftWitness (fun i => X i ())) r.val

private def responseCandidateActionChunk (X : Matrix (Fin 65472) Unit GaussianInt) (c : ℕ) :
    ℕ × ℕ := Id.run do
  let mut re := 0
  let mut im := 0
  let bias : ℤ := ((1 : ℕ) <<< 1919 : ℕ)
  for k in [:64] do
    let r := Fin.ofNat 65536 (64 * c + k)
    let z := responseCandidateActionRow X r
    re := re ||| ((z.re + bias).toNat <<< (1920 * k))
    im := im ||| ((z.im + bias).toNat <<< (1920 * k))
  return (re, im)

private def responseActionChunkType : Expr :=
  mkApp2 (.const ``Prod [.zero, .zero]) (.const ``Nat []) (.const ``Nat [])

private def responseMkActionChunk (word : ℕ × ℕ) : Expr :=
  mkApp4 (.const ``Prod.mk [.zero, .zero]) (.const ``Nat []) (.const ``Nat [])
    (mkNatLit word.1) (mkNatLit word.2)

elab "deriveResponseActionChunk " path:str " chunk " c:num : term => do
  let bytes ← responseReadWitnessBytes path.getString
  let X : Matrix (Fin 65472) Unit GaussianInt := fun i _ => responseCandidateInputRow bytes i
  return responseMkActionChunk (responseCandidateActionChunk X c.getNat)

elab "deriveResponseActionChunkTable " path:str : term => do
  let bytes ← responseReadWitnessBytes path.getString
  let rows : Array GaussianInt := Array.ofFn (responseCandidateInputRow bytes)
  let X : Matrix (Fin 65472) Unit GaussianInt := fun i _ => rows[i.val]!
  let mut groups : Array Expr := #[]
  for g in [:32] do
    let mut group : Array Expr := #[]
    for b in [:32] do
      group := group.push (responseMkActionChunk (responseCandidateActionChunk X (32 * g + b)))
    groups := groups.push (← Meta.mkArrayLit responseActionChunkType group.toList)
  Meta.mkArrayLit (mkApp (.const ``Array [.zero]) responseActionChunkType) groups.toList

end QMA1D
