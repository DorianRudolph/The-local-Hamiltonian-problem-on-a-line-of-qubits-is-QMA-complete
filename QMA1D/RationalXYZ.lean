import QMA1D.DyadicBitBounds
import QMA1D.XYZAssembly

/-! Computable coefficient tables for the two physical reductions. -/

namespace QMA1D

structure RationalXYZChain (n : ℕ) where
  scalar : ℚ
  exchange : Fin (n-1) → PauliAxis → ℚ
  field : Fin n → PauliAxis → ℚ

def RationalXYZChain.add {n : ℕ} (H G : RationalXYZChain n) : RationalXYZChain n where
  scalar := H.scalar+G.scalar
  exchange e a := H.exchange e a+G.exchange e a
  field i a := H.field i a+G.field i a

def RationalXYZChain.scale {n : ℕ} (c : ℚ) (H : RationalXYZChain n) : RationalXYZChain n where
  scalar := c*H.scalar
  exchange e a := c*H.exchange e a
  field i a := c*H.field i a

def RationalXYZChain.sum {n : ℕ} {ι : Type*} [Fintype ι] (H : ι → RationalXYZChain n) : RationalXYZChain n where
  scalar := ∑ i, (H i).scalar
  exchange e a := ∑ i, (H i).exchange e a
  field j a := ∑ i, (H i).field j a

def RationalXYZChain.roundDown {n : ℕ} (bits : ℕ) (H : RationalXYZChain n) : RationalXYZChain n where
  scalar := roundDyadicRat bits H.scalar
  exchange e a := roundDyadicRat bits (H.exchange e a)
  field i a := roundDyadicRat bits (H.field i a)

def RationalXYZChain.scalarless {n : ℕ} (H : RationalXYZChain n) : RationalXYZChain n := { H with scalar := 0 }

noncomputable section

def RationalXYZChain.interpret {n : ℕ} (H : RationalXYZChain n) : XYZChain n where
  scalar := H.scalar
  exchange e a := H.exchange e a
  field i a := H.field i a

@[simp] theorem RationalXYZChain.interpret_add {n : ℕ} (H G : RationalXYZChain n) :
    (H.add G).interpret=xyzChainAdd H.interpret G.interpret := by
  simp only [RationalXYZChain.interpret,RationalXYZChain.add,xyzChainAdd,Rat.cast_add]

@[simp] theorem RationalXYZChain.interpret_scale {n : ℕ} (c : ℚ) (H : RationalXYZChain n) :
    (H.scale c).interpret=xyzChainScale (c : ℝ) H.interpret := by
  simp only [RationalXYZChain.interpret,RationalXYZChain.scale,xyzChainScale,Rat.cast_mul]

@[simp] theorem RationalXYZChain.interpret_sum {n : ℕ} {ι : Type*} [Fintype ι] (H : ι → RationalXYZChain n) :
    (RationalXYZChain.sum H).interpret=xyzChainSum (fun i => (H i).interpret) := by
  simp only [RationalXYZChain.interpret,RationalXYZChain.sum,xyzChainSum,Rat.cast_sum]

@[simp] theorem RationalXYZChain.interpret_roundDown {n : ℕ} (bits : ℕ) (H : RationalXYZChain n) :
    (H.roundDown bits).interpret=xyzChainRound bits H.interpret := by
  simp only [RationalXYZChain.interpret,RationalXYZChain.roundDown,xyzChainRound,roundDyadicRat_eq]

end
end QMA1D
