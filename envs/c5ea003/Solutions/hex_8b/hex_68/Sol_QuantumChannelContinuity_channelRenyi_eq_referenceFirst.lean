-- Prove2me | solution 1 for QuantumChannelContinuity.channelRenyi_eq_referenceFirst
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-10-08T04:05:41.180821+00:00
-- url     : https://prove2.me/submissions/9de58608-0278-48c0-947b-c8355dc8ba55

import Mathlib.Algebra.Central.End
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Unitary.Span
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.LinearMapPiProd
import Mathlib.Topology.Algebra.Star.Unitary
import Definitions.hex_21.hex_df.Def_CRCD_ChannelContinuity_Testing
import Definitions.hex_f9.hex_bf.Def_CRCD_Quantum_QuantumEntropy_CFCDeriv
import Definitions.hex_09.hex_76.Def_CRCD_Quantum_QuantumEntropy_HaarUnitary
import Definitions.hex_14.hex_f1.Def_CRCD_Quantum_QuantumEntropy_SandwichedQuasiJensen_part_3
import Definitions.hex_30.hex_68.Def_CRCD_Quantum_QuantumEntropy_SandwichedRenyiNonNeg_part_5
import Definitions.hex_f2.hex_f3.Def_CRCD_Quantum_QuantumEntropy_SandwichedRenyiRelativeEntropy_part_3
import Definitions.hex_a2.hex_90.Def_CRCD_Quantum_QuantumEntropy_SandwichedRenyiUmegaki_part_2
import Definitions.hex_1b.hex_68.Def_CRCD_Quantum_QuantumEntropy_TensorCFC
import Definitions.hex_38.hex_aa.Def_CRCD_Quantum_QuantumEntropy_YoungInequality_part_2
import Definitions.hex_87.hex_4a.Def_CRCD_Quantum_QuantumMechanics_QuantumChannel_part_4
import Definitions.hex_ab.hex_ab.Def_CRCD_Quantum_QuantumMechanics_QuantumState
import Definitions.hex_f0.hex_5e.Def_CRCD_Quantum_TraceInequality_BlockDiagonal
import Definitions.hex_77.hex_9d.Def_CRCD_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Definitions.hex_9b.hex_9a.Def_CRCD_Quantum_TraceInequality_HilbertSchmidtOperatorSpace
import Definitions.hex_f5.hex_94.Def_CRCD_Quantum_TraceInequality_JensenOperatorInequality
import Definitions.hex_73.hex_29.Def_CRCD_Quantum_TraceInequality_JensenOperatorInequalityIImpIV_part_2
import Definitions.hex_f9.hex_ba.Def_CRCD_Quantum_TraceInequality_LiebAndoTrace_part_2
import Definitions.hex_0a.hex_b3.Def_CRCD_Quantum_TraceInequality_LownerHeinzCore_part_3
import Definitions.hex_9c.hex_a0.Def_CRCD_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_c2.hex_af.Def_CRCD_Quantum_TraceInequality_OperatorGeometricMean
import Definitions.hex_e4.hex_78.Def_CRCD_QuantumChannelContinuity_ChannelTesting
import Definitions.hex_72.hex_d9.Def_CRCD_QuantumChannelContinuity_Channels
import Definitions.hex_ac.hex_d7.Def_CRCD_QuantumChannelContinuity_DivergenceSchatten
import Definitions.hex_6a.hex_11.Def_CRCD_QuantumChannelContinuity_Filter
import Definitions.hex_93.hex_fa.Def_CRCD_QuantumChannelContinuity_FilterTensor
import Definitions.hex_cc.hex_e6.Def_CRCD_QuantumChannelContinuity_Foundations
import Definitions.hex_23.hex_0b.Def_CRCD_QuantumChannelContinuity_FoundationsDiagonal
import Definitions.hex_6c.hex_63.Def_CRCD_QuantumChannelContinuity_FoundationsMeasurement
import Definitions.hex_4e.hex_77.Def_CRCD_QuantumChannelContinuity_FoundationsTesting
import Definitions.hex_2a.hex_de.Def_CRCD_QuantumChannelContinuity_FoundationsWeakTesting
import Definitions.hex_10.hex_ba.Def_CRCD_QuantumChannelContinuity_HockeyStick
import Definitions.hex_da.hex_9d.Def_CRCD_QuantumChannelContinuity_Regularization
import Definitions.hex_be.hex_b8.Def_CRCD_QuantumChannelContinuity_Schatten
import Definitions.hex_4c.hex_5d.Def_CRCD_QuantumChannelContinuity_SourceCorrespondence
import Definitions.hex_78.hex_17.Def_CRCD_QuantumChannelContinuity_StabilizedSchatten
import Definitions.hex_45.hex_81.Def_CRCD_QuantumChannelContinuity_TensorChannels
import Definitions.hex_69.hex_60.Def_CRCD_QuantumChannelContinuity_TensorDilation
import Definitions.hex_50.hex_9a.Def_CRCD_QuantumChannelContinuity_TensorOrder
import Definitions.hex_fa.hex_a4.Def_CRCD_QuantumChannelContinuity_TensorPowers
import Definitions.hex_c6.hex_d7.Def_CRCD_QuantumChannelContinuity_TensorRegrouping
import Definitions.hex_ca.hex_dd.Def_CRCD_QuantumChannelContinuity_TensorWords

section

/-
Copyright (c) 2026 Jinzhao Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzhao Wang (AI-assisted formalization)
-/



/-!
# Correspondence with the manuscript's tensor-factor convention

The manuscript writes stabilized outputs as `(id ⊗ N)(|ψ⟩⟨ψ|)`, with the
reference first. The implementation's `amplifiedOutput` acts on the first
factor. Tensor swaps identify the two output states and their optimized
support-aware divergences at every admissible Rényi order.
-/

open QuantumState QuantumChannel
open scoped ComplexOrder TensorProduct ENNReal

namespace QuantumChannelContinuity

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {A B : Type} [Qudit A] [Qudit B]

/-- Conjugating by the tensor swap exchanges tensor-product operators. -/
private theorem isoConj_comm_tensor (X : L A) (Y : L B) :
    isoConj (TensorProduct.commIsometry ℂ A B) (TensorProduct.map X Y) =
      TensorProduct.map Y X := by
  change (TensorProduct.commIsometry ℂ A B).toLinearMap.comp
    ((TensorProduct.map X Y).comp
      (LinearMap.adjoint (TensorProduct.commIsometry ℂ A B).toLinearMap)) = _
  rw [LinearIsometryEquiv.adjoint_toLinearMap_eq_symm]
  ext a b
  simp

/-- The tensor swap intertwines the actual reference-first superoperator with
`amplifyWithId` on every input operator. -/
private theorem tensorSuperoperator_id_swap (N : CPTP A B) (X : L (A ⊗[ℂ] A)) :
    tensorSuperoperator (LinearMap.id : T A A) N.toLinearMap
      (isoConj (TensorProduct.commIsometry ℂ A A) X) =
    isoConj (TensorProduct.commIsometry ℂ B A) (amplifyWithId N.toLinearMap X) := by
  obtain ⟨x, rfl⟩ := (l_tensor_equiv (ℋ₁ := A) (ℋ₂ := A)).symm.surjective X
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul X Y =>
    rw [l_tensor_equiv_symm_tmul, isoConj_comm_tensor, tensorSuperoperator_apply,
      amplifyWithId_tensor, isoConj_comm_tensor]
    rfl
  | add x y hx hy => simp_all

variable [Nontrivial A] [Nontrivial B]



/-- Swapping input and output factors intertwines the two actual channel actions
on arbitrary density operators, including entangled inputs. -/
private theorem referenceFirstOutput_swap (N : CPTP A B)
    (ρ : DensityState (A ⊗[ℂ] A)) :
    referenceFirstOutput N
      (ρ.map (isometryChannel (TensorProduct.commIsometry ℂ A A))) =
    (amplifiedOutput N ρ).map
      (isometryChannel (TensorProduct.commIsometry ℂ B A)) := by
  apply DensityState.ext
  exact tensorSuperoperator_id_swap N ρ.op



end QuantumChannelContinuity

open QuantumChannelContinuity
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
variable {A B : Type} [Qudit A] [Qudit B]
variable [Nontrivial A] [Nontrivial B]
open QuantumChannelContinuity in
/-- The implementation's channel Rényi divergence equals the manuscript's
reference-first pure-input supremum, with the same reference dimension. -/
theorem solution {p : ℝ} (hp : 1 / 2 ≤ p) (hp1 : p ≠ 1)
    (N M : CPTP A B) :
    channelRenyi p N M =
      ⨆ ψ : PureInput (A ⊗[ℂ] A),
        (stateRenyi p (referenceFirstOutput N ψ.density)
          (referenceFirstOutput M ψ.density)).toENNReal := by
  rw [← (pureInputEquiv (TensorProduct.commIsometry ℂ A A)).iSup_comp]
  apply iSup_congr
  intro ψ
  change (stateRenyi p (amplifiedOutput N ψ.density)
    (amplifiedOutput M ψ.density)).toENNReal =
      (stateRenyi p (referenceFirstOutput N (ψ.mapIso
        (TensorProduct.commIsometry ℂ A A)).density)
        (referenceFirstOutput M (ψ.mapIso
          (TensorProduct.commIsometry ℂ A A)).density)).toENNReal
  rw [PureInput.density_mapIso, referenceFirstOutput_swap, referenceFirstOutput_swap,
    stateRenyi_isometry hp hp1]

end
