-- Prove2me | solution 1 for QuantumChannelContinuity.regularizedRenyi_tendsto_one_left_of_mono
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-10-08T04:07:54.517988+00:00
-- url     : https://prove2.me/submissions/cf8c2ad7-d66d-45ca-b6bb-039604ba2d6a

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Ring.Finset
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
import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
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
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Data.ENNReal.Inv
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.LinearMapPiProd
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_51.hex_d6.Def_CRCD_ChannelContinuity_Main
import Definitions.hex_82.hex_83.Def_CRCD_ChannelContinuity_Parameters
import Definitions.hex_21.hex_df.Def_CRCD_ChannelContinuity_Testing
import Definitions.hex_be.hex_54.Def_CRCD_ChannelContinuity_ThreePiece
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
import Definitions.hex_d1.hex_52.Def_CRCD_QuantumChannelContinuity_ChannelDominationBounds
import Definitions.hex_e7.hex_3e.Def_CRCD_QuantumChannelContinuity_ChannelProducts
import Definitions.hex_e4.hex_78.Def_CRCD_QuantumChannelContinuity_ChannelTesting
import Definitions.hex_72.hex_d9.Def_CRCD_QuantumChannelContinuity_Channels
import Definitions.hex_46.hex_de.Def_CRCD_QuantumChannelContinuity_ChoiSupport
import Definitions.hex_f9.hex_de.Def_CRCD_QuantumChannelContinuity_ConcreteMain
import Definitions.hex_28.hex_0f.Def_CRCD_QuantumChannelContinuity_ContinuityAssembly
import Definitions.hex_95.hex_4d.Def_CRCD_QuantumChannelContinuity_DilationExistence
import Definitions.hex_ac.hex_d7.Def_CRCD_QuantumChannelContinuity_DivergenceSchatten
import Definitions.hex_6a.hex_11.Def_CRCD_QuantumChannelContinuity_Filter
import Definitions.hex_39.hex_b2.Def_CRCD_QuantumChannelContinuity_FilterAlignment
import Definitions.hex_9b.hex_86.Def_CRCD_QuantumChannelContinuity_FilterHockey
import Definitions.hex_9b.hex_15.Def_CRCD_QuantumChannelContinuity_FilterSlack
import Definitions.hex_93.hex_fa.Def_CRCD_QuantumChannelContinuity_FilterTensor
import Definitions.hex_b9.hex_90.Def_CRCD_QuantumChannelContinuity_FiniteInfinite
import Definitions.hex_cc.hex_e6.Def_CRCD_QuantumChannelContinuity_Foundations
import Definitions.hex_23.hex_0b.Def_CRCD_QuantumChannelContinuity_FoundationsDiagonal
import Definitions.hex_60.hex_fd.Def_CRCD_QuantumChannelContinuity_FoundationsInfiniteLimit
import Definitions.hex_6c.hex_63.Def_CRCD_QuantumChannelContinuity_FoundationsMeasurement
import Definitions.hex_4e.hex_77.Def_CRCD_QuantumChannelContinuity_FoundationsTesting
import Definitions.hex_2a.hex_de.Def_CRCD_QuantumChannelContinuity_FoundationsWeakTesting
import Definitions.hex_10.hex_ba.Def_CRCD_QuantumChannelContinuity_HockeyStick
import Definitions.hex_a4.hex_5a.Def_CRCD_QuantumChannelContinuity_PowerRegrouping
import Definitions.hex_64.hex_86.Def_CRCD_QuantumChannelContinuity_QuantumMain
import Definitions.hex_da.hex_9d.Def_CRCD_QuantumChannelContinuity_Regularization
import Definitions.hex_6e.hex_3c.Def_CRCD_QuantumChannelContinuity_RegularizationIdentities
import Definitions.hex_7a.hex_69.Def_CRCD_QuantumChannelContinuity_RegularizationSup
import Definitions.hex_e4.hex_ef.Def_CRCD_QuantumChannelContinuity_RegularizedExponential
import Definitions.hex_0e.hex_74.Def_CRCD_QuantumChannelContinuity_SDPCone
import Definitions.hex_ff.hex_c5.Def_CRCD_QuantumChannelContinuity_SDPPartialTrace
import Definitions.hex_4f.hex_b1.Def_CRCD_QuantumChannelContinuity_SDPTrace
import Definitions.hex_be.hex_b8.Def_CRCD_QuantumChannelContinuity_Schatten
import Definitions.hex_15.hex_1e.Def_CRCD_QuantumChannelContinuity_SlackAttainment
import Definitions.hex_58.hex_2f.Def_CRCD_QuantumChannelContinuity_SlackTester
import Definitions.hex_a8.hex_9a.Def_CRCD_QuantumChannelContinuity_SlackTraceBound
import Definitions.hex_78.hex_17.Def_CRCD_QuantumChannelContinuity_StabilizedSchatten
import Definitions.hex_67.hex_e7.Def_CRCD_QuantumChannelContinuity_StateDominationBounds
import Definitions.hex_96.hex_ea.Def_CRCD_QuantumChannelContinuity_StateSupportLimits
import Definitions.hex_45.hex_81.Def_CRCD_QuantumChannelContinuity_TensorChannels
import Definitions.hex_69.hex_60.Def_CRCD_QuantumChannelContinuity_TensorDilation
import Definitions.hex_4d.hex_a6.Def_CRCD_QuantumChannelContinuity_TensorNaturality
import Definitions.hex_50.hex_9a.Def_CRCD_QuantumChannelContinuity_TensorOrder
import Definitions.hex_fa.hex_a4.Def_CRCD_QuantumChannelContinuity_TensorPowers
import Definitions.hex_c6.hex_d7.Def_CRCD_QuantumChannelContinuity_TensorRegrouping
import Definitions.hex_94.hex_3e.Def_CRCD_QuantumChannelContinuity_TensorStates
import Definitions.hex_ca.hex_dd.Def_CRCD_QuantumChannelContinuity_TensorWords
import Definitions.hex_e2.hex_7b.Def_CRCD_QuantumChannelContinuity_ThreePieceExponential
import Definitions.hex_d0.hex_f0.Def_CRCD_QuantumChannelContinuity_ThreePieceFilter
import Definitions.hex_da.hex_4b.Def_CRCD_QuantumChannelContinuity_TracePowerBounds

section

/-
Copyright (c) 2026 Jinzhao Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzhao Wang (AI-assisted formalization)
-/






/-! # Order-one limits on the full finite support domain -/

open QuantumState QuantumChannel SandwichedRenyiRelativeEntropy Filter Set MeasureTheory
open scoped ComplexOrder Topology

namespace QuantumChannelContinuity

set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false







universe u
variable {H : Type u} [Qudit H] [Nontrivial H]




































/-- The state limit needed by the optimization over every block and input,
with no faithfulness, support, or commutativity hypothesis. -/
private theorem stateRenyi_tendsto_one_left {H : Type} [Qudit H] [Nontrivial H] (ρ σ : DensityState H) :
    Tendsto (fun α => stateRenyi α ρ σ) (𝓝[<] (1 : ℝ))
      (𝓝 (stateRelative ρ σ)) :=
  (stateRenyi_tendsto_one ρ σ).mono_left (nhdsWithin_mono _ (fun _ h => ne_of_lt h))

end QuantumChannelContinuity

end


section

/-
Copyright (c) 2026 Jinzhao Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzhao Wang (AI-assisted formalization)
-/





/-!
# Complete finite/infinite classification and pointwise limits

The support dichotomy is connected to the actual block-supremum divergences.
Finiteness is equivalent to finite CP domination; infinite relative entropy
has a concrete one-use Choi witness and satisfies the whole continuity claim.
-/

open QuantumState QuantumChannel SandwichedRenyiRelativeEntropy Filter Set
open scoped ComplexOrder TensorProduct ENNReal Topology
namespace QuantumChannelContinuity

variable {H K : Type} [Qudit H] [Qudit K] [Nontrivial H] [Nontrivial K]

/-- Every concrete normalized block output has the required left limit. -/
private theorem inputRenyi_tendsto_one_left (N M : CPTP H K) (i : BlockInput H) :
    Tendsto (fun α => inputRenyi N M α i) (𝓝[<] (1 : ℝ))
      (𝓝 (inputRelative N M i)) := by
  have hs := stateRenyi_tendsto_one_left
    (amplifiedOutput (channelPower N i.1.val) i.2.density)
    (amplifiedOutput (channelPower M i.1.val) i.2.density)
  have he := (EReal.continuous_toENNReal.tendsto _).comp hs
  exact ENNReal.Tendsto.div_const he
    (Or.inr (by exact_mod_cast i.1.property.ne'))









end QuantumChannelContinuity

end


section

/-
Copyright (c) 2026 Jinzhao Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jinzhao Wang (AI-assisted formalization)
-/





/-!
# Assembly from order monotonicity

This intermediate module isolates order monotonicity as the final state-level
input. All state limits, support cases, CP caps, exact slack attainment, and
regularization identities are supplied by the preceding concrete proofs.
-/

open QuantumState QuantumChannel Filter Set
open scoped ComplexOrder TensorProduct ENNReal Topology
namespace QuantumChannelContinuity

variable {H K : Type} [Qudit H] [Qudit K] [Nontrivial H] [Nontrivial K]









end QuantumChannelContinuity

open QuantumChannelContinuity
variable {H K : Type} [Qudit H] [Qudit K] [Nontrivial H] [Nontrivial K]
open QuantumChannelContinuity in
/-- The open interval suffices for the left limit, avoiding any need to
include the endpoint α = 1/2 in the order-monotonicity statement. -/
theorem solution (N M : CPTP H K)
    (hmono : ∀ i : BlockInput H,
      MonotoneOn (fun α => inputRenyi N M α i) (Ioo (1 / 2) 1)) :
    Tendsto (fun α => regularizedRenyi α N M) (𝓝[<] (1 : ℝ))
      (𝓝 (regularizedRelative N M)) := by
  have hle {α : ℝ} (hα : α ∈ Ioo (1 / 2) 1) (i : BlockInput H) :
      inputRenyi N M α i ≤ inputRelative N M i := by
    apply ge_of_tendsto (inputRenyi_tendsto_one_left N M i)
    filter_upwards [Ioo_mem_nhdsLT hα.2] with β hβ
    exact hmono i hα ⟨hα.1.trans hβ.1, hβ.2⟩ hβ.1.le
  simp_rw [regularizedRenyi_eq_input_sup, regularizedRelative_eq_input_sup]
  apply tendsto_order.mpr
  constructor
  · intro b hb
    obtain ⟨i, hi⟩ := lt_iSup_iff.mp hb
    filter_upwards [(tendsto_order.mp (inputRenyi_tendsto_one_left N M i)).1 b hi]
      with α hα
    exact hα.trans_le (le_iSup (inputRenyi N M α) i)
  · intro b hb
    filter_upwards [Ioo_mem_nhdsLT (show (1 / 2 : ℝ) < 1 by norm_num)] with α hα
    exact (iSup_le fun i => (hle hα i).trans
      (le_iSup (inputRelative N M) i)).trans_lt hb

end
