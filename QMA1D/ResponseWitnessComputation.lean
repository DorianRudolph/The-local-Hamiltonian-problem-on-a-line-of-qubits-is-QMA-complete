import QMA1D.ResponseWitnessArithmetic
import QMA1D.ResponseWitnessData
import QMA1D.ResponseFastStencil

/-! Sparse integer computation of the two witness quantities. -/

namespace QMA1D

open Matrix

set_option exponentiation.threshold 2048
set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- Apply the exact operator numerator using the local stencil and diagonal shift. -/
def responseComputedAction (X : Matrix (Fin 65472) (Fin 24) GaussianInt) :
    Matrix (Fin 65472) (Fin 24) GaussianInt :=
  (2 : GaussianInt)^256 • responseFastStencilMultiply X + (responseCertificateShiftNum : GaussianInt) • X

theorem responseComputedAction_correct (X : Matrix (Fin 65472) (Fin 24) GaussianInt) :
    responseComputedAction X = responseNumericalOperatorNumerator * X := by
  rw [responseComputedAction, responseNumericalOperatorNumerator, responseFastStencilMultiply_eq,
    Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]

def responseComputedResidual (X : Matrix (Fin 65472) (Fin 24) GaussianInt) :
    Matrix (Fin 65472) (Fin 24) GaussianInt :=
  (2 : GaussianInt)^62 • responseNumericalSourceNumerator - responseComputedAction X

theorem responseComputedResidual_correct (X : Matrix (Fin 65472) (Fin 24) GaussianInt) :
    responseComputedResidual X = responseWitnessResidualNumerator X := by
  rw [responseComputedResidual, responseComputedAction_correct, responseWitnessResidualNumerator]

def responseComputedGram (X : Matrix (Fin 65472) (Fin 24) GaussianInt) :
    Matrix (Fin 24) (Fin 24) GaussianInt :=
  (2 : GaussianInt)^62 • (responseNumericalSourceNumeratorᴴ * X + Xᴴ * responseNumericalSourceNumerator) -
    Xᴴ * responseComputedAction X

theorem responseComputedGram_correct (X : Matrix (Fin 65472) (Fin 24) GaussianInt) :
    responseComputedGram X = responseWitnessGramNumerator X := by
  rw [responseComputedGram, responseComputedAction_correct, responseWitnessGramNumerator, Matrix.mul_assoc]

set_option maxHeartbeats 5000000 in
/-- Independently reduce two residual entries of the supplied witness in Lean. -/
theorem responseStoredWitness_residual_sample :
    responseComputedResidual responseStoredWitnessNumerator 0 0 =
      ⟨235114864746228361827298822067053848935707722391289688820829554974036515245736,
        -42751199461274429703637166470296612192682559823780531803493249039351537891240⟩ ∧
    responseComputedResidual responseStoredWitnessNumerator 65471 23 =
      ⟨1028311854630565173018437591246472824349253803516939786684867323916005843593934,
        -332255940910483306120883971145736643639473907154576276694452719851661255012966⟩ := by
  decide +kernel

end QMA1D
