import QMA1D.HNNPropagationDiagonals
import QMA1D.HNNLocalMatrices
import QMA1D.HNNGroupSiteTerms

/-! The local Hamiltonian of the eight-state verifier construction. -/

namespace QMA1D

open Matrix

set_option maxHeartbeats 1500000

def hnnBasisIndex : HNNBasis → Fin 8
  | .dead => 0
  | .unborn => 1
  | .idle => 2
  | .pusher => 3
  | .data false => 4
  | .data true => 5
  | .active false => 6
  | .active true => 7

def hnnBasisOfIndex (i : Fin 8) : HNNBasis :=
  ![.dead,.unborn,.idle,.pusher,.data false,.data true,.active false,.active true] i

def hnnBasisIndexEquiv : HNNBasis ≃ Fin 8 where
  toFun := hnnBasisIndex
  invFun := hnnBasisOfIndex
  left_inv := by decide
  right_inv := by decide

noncomputable section

def hnnPropagationDiagonalBlock (pos : HNNBondPosition) : Matrix HNNPairBasis HNNPairBasis ℂ :=
  hnnLocalProjector (fun x => hnnForwardDiagonalAt pos (hnnPairLabel x)) +
    hnnLocalProjector (fun x => hnnBackwardDiagonalAt pos (hnnPairLabel x))

def hnnPropagationBondBlock (width i : ℕ) (gate : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix HNNPairBasis HNNPairBasis ℂ :=
  hnnPropagationDiagonalBlock (hnnBondPosition width i) +
    ∑ r : HNNRule, if r.atBond width i then hnnPropagationHop r gate else 0

private theorem hnnHermitian_sum {ι τ : Type*} (s : Finset τ) (A : τ → Matrix ι ι ℂ)
    (h : ∀ i ∈ s, (A i).IsHermitian) : (∑ i ∈ s, A i).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  rw [Matrix.sum_apply, Matrix.sum_apply, star_sum]
  exact Finset.sum_congr rfl fun x hx => (h x hx).apply i j

theorem hnnPropagationBondBlock_hermitian (width i : ℕ) (gate : Matrix (Fin 4) (Fin 4) ℂ) :
    (hnnPropagationBondBlock width i gate).IsHermitian := by
  refine (hnnLocalProjector_hermitian _ |>.add (hnnLocalProjector_hermitian _)).add ?_
  apply hnnHermitian_sum
  intro r _
  split
  · exact hnnPropagationHop_hermitian r gate
  · exact Matrix.isHermitian_zero

def hnnPhysicalBondBlock (width i : ℕ) (Jpen Jprop : ℝ) (gate : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix HNNPairBasis HNNPairBasis ℂ :=
  (Jpen : ℂ) • hnnForbiddenPairProjector (hnnBondPosition width i) +
    (Jprop : ℂ) • hnnPropagationBondBlock width i gate

def hnnHamiltonianBondBlock (width i : ℕ) (Jpen Jprop : ℝ) (gate : Matrix (Fin 4) (Fin 4) ℂ) :
    Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ :=
  let e := hnnBasisIndexEquiv.symm.prodCongr hnnBasisIndexEquiv.symm
  (hnnPhysicalBondBlock width i Jpen Jprop gate).submatrix e e

theorem hnnHamiltonianBondBlock_hermitian (width i : ℕ) (Jpen Jprop : ℝ)
    (gate : Matrix (Fin 4) (Fin 4) ℂ) :
    (hnnHamiltonianBondBlock width i Jpen Jprop gate).IsHermitian := by
  exact ((hnnLocalProjector_hermitian _).smul (Complex.conj_ofReal Jpen) |>.add
    ((hnnPropagationBondBlock_hermitian width i gate).smul (Complex.conj_ofReal Jprop))).submatrix _

def hnnPhysicalSiteBlock (length ancillas i : ℕ) (Jpen Jin : ℝ) : Matrix HNNBasis HNNBasis ℂ :=
  let left := if i=0 then (Jpen : ℂ) • hnnLeftPenaltyProjector else 0
  let right := if i+1=length then (Jpen : ℂ) • hnnRightPenaltyProjector + hnnRejectProjector else 0
  let init := if i%2=0 ∧ i/2<ancillas then (Jin : ℂ) • hnnAncillaProjector (i==0) else 0
  left+right+init

def hnnHamiltonianSiteBlock (length ancillas i : ℕ) (Jpen Jin : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  (hnnPhysicalSiteBlock length ancillas i Jpen Jin).submatrix hnnBasisIndexEquiv.symm hnnBasisIndexEquiv.symm

theorem hnnHamiltonianSiteBlock_hermitian (length ancillas i : ℕ) (Jpen Jin : ℝ) :
    (hnnHamiltonianSiteBlock length ancillas i Jpen Jin).IsHermitian := by
  unfold hnnHamiltonianSiteBlock hnnPhysicalSiteBlock
  apply Matrix.IsHermitian.submatrix
  apply Matrix.IsHermitian.add
  · apply Matrix.IsHermitian.add
    · split
      · exact (hnnLocalProjector_hermitian _).smul (Complex.conj_ofReal _)
      · exact Matrix.isHermitian_zero
    · split
      · exact ((hnnLocalProjector_hermitian _).smul (Complex.conj_ofReal _)).add (hnnLocalProjector_hermitian _)
      · exact Matrix.isHermitian_zero
  · split
    · exact (hnnLocalProjector_hermitian _).smul (Complex.conj_ofReal _)
    · exact Matrix.isHermitian_zero

def hnnGroupedHamiltonianBlock (width ancillas n : ℕ) (Jpen Jprop Jin : ℝ)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) ℂ) (e : Fin (n+1)) : Matrix (Fin 64) (Fin 64) ℂ :=
  (hnnGroupSiteTerms (d := 8) (n := n)
    (fun i => hnnHamiltonianSiteBlock (n+2) ancillas i.val Jpen Jin)
    (fun i => hnnHamiltonianBondBlock width i.val Jpen Jprop (gate i)) e).submatrix
    (finProdFinEquiv (m := 8) (n := 8)).symm (finProdFinEquiv (m := 8) (n := 8)).symm

theorem hnnGroupedHamiltonianBlock_hermitian (width ancillas n : ℕ) (Jpen Jprop Jin : ℝ)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) ℂ) (e : Fin (n+1)) :
    (hnnGroupedHamiltonianBlock width ancillas n Jpen Jprop Jin gate e).IsHermitian := by
  unfold hnnGroupedHamiltonianBlock
  apply Matrix.IsHermitian.submatrix
  apply hnnGroupSiteTerms_hermitian
  · intro j
    exact hnnHamiltonianSiteBlock_hermitian (n+2) ancillas j.val Jpen Jin
  · intro j
    exact hnnHamiltonianBondBlock_hermitian width j.val Jpen Jprop (gate j)

def hnnRawHamiltonian (width ancillas n : ℕ) (Jpen Jprop Jin a b : ℝ) (hab : a < b)
    (gate : Fin (n+1) → Matrix (Fin 4) (Fin 4) ℂ) : RawHNNBondInput where
  n := n+2
  hn := by omega
  a := a
  b := b
  hGap := hab
  bond := hnnGroupedHamiltonianBlock width ancillas n Jpen Jprop Jin gate
  bond_hermitian := hnnGroupedHamiltonianBlock_hermitian width ancillas n Jpen Jprop Jin gate

end
end QMA1D
