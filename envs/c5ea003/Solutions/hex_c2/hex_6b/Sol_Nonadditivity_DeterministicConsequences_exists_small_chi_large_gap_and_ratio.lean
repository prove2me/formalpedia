-- Prove2me | solution 1 for Nonadditivity.DeterministicConsequences.exists_small_chi_large_gap_and_ratio
-- status  : ACCEPTED   (prove)
-- author  : @JWang226
-- created : 2026-10-07T21:22:03.287583+00:00
-- url     : https://prove2.me/submissions/4e610b72-98ba-42a3-b669-464b7bfd1a46

import Definitions.hex_fe.hex_20.Def_Nonadditivity_ActualConsequences
import Definitions.hex_84.hex_95.Def_Nonadditivity_AdjointPurity
import Definitions.hex_80.hex_7c.Def_Nonadditivity_Asymptotics
import Definitions.hex_01.hex_c3.Def_Nonadditivity_BellOutput
import Definitions.hex_6f.hex_69.Def_Nonadditivity_BlockBell
import Definitions.hex_28.hex_74.Def_Nonadditivity_BlockConstruction
import Definitions.hex_8f.hex_e1.Def_Nonadditivity_BlockScalars
import Definitions.hex_3d.hex_47.Def_Nonadditivity_CanonicalBlockBell
import Definitions.hex_68.hex_dd.Def_Nonadditivity_ChannelEntropy
import Definitions.hex_d5.hex_51.Def_Nonadditivity_ChannelExtensions
import Definitions.hex_0a.hex_2c.Def_Nonadditivity_ChannelReindex
import Definitions.hex_e0.hex_1f.Def_Nonadditivity_ChannelTensorControl
import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_64.hex_df.Def_Nonadditivity_CollinsYoun
import Definitions.hex_a2.hex_6d.Def_Nonadditivity_CollinsYounProduct
import Definitions.hex_a5.hex_7c.Def_Nonadditivity_CollinsYounTensor
import Definitions.hex_e8.hex_85.Def_Nonadditivity_ComplementaryAdjoint
import Definitions.hex_c1.hex_d9.Def_Nonadditivity_ConditionalStates
import Definitions.hex_48.hex_2f.Def_Nonadditivity_ConjugateChannel
import Definitions.hex_a7.hex_c9.Def_Nonadditivity_Conversion
import Definitions.hex_0d.hex_e8.Def_Nonadditivity_DampedBellStability
import Definitions.hex_fd.hex_7e.Def_Nonadditivity_DampedChannel
import Definitions.hex_cd.hex_1b.Def_Nonadditivity_DampedPositivity
import Definitions.hex_b8.hex_65.Def_Nonadditivity_DampedRealization
import Definitions.hex_b7.hex_1a.Def_Nonadditivity_DampingNet
import Definitions.hex_77.hex_44.Def_Nonadditivity_DeterministicConsequences
import Definitions.hex_2b.hex_a7.Def_Nonadditivity_DeterministicQualitative
import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Definitions.hex_d9.hex_99.Def_Nonadditivity_EntropyContinuity
import Definitions.hex_d1.hex_46.Def_Nonadditivity_EntropyMixtures
import Definitions.hex_e8.hex_2d.Def_Nonadditivity_EntropyProducts
import Definitions.hex_e3.hex_a3.Def_Nonadditivity_EntropyStability
import Definitions.hex_9b.hex_3b.Def_Nonadditivity_FiniteBlockModel
import Definitions.hex_09.hex_19.Def_Nonadditivity_FiniteFreeModel
import Definitions.hex_4b.hex_57.Def_Nonadditivity_FiniteMomentMatching
import Definitions.hex_7e.hex_79.Def_Nonadditivity_FiniteRealization
import Definitions.hex_d4.hex_39.Def_Nonadditivity_FiniteRegularMatrix
import Definitions.hex_d7.hex_44.Def_Nonadditivity_FiniteSetFactorization
import Definitions.hex_89.hex_94.Def_Nonadditivity_FreeBridge
import Definitions.hex_a6.hex_28.Def_Nonadditivity_FreeCreation
import Definitions.hex_27.hex_33.Def_Nonadditivity_FreeEmbedding
import Definitions.hex_ec.hex_77.Def_Nonadditivity_FreeModel
import Definitions.hex_ec.hex_f2.Def_Nonadditivity_GeneralBell
import Definitions.hex_16.hex_1e.Def_Nonadditivity_HaarModel
import Definitions.hex_37.hex_69.Def_Nonadditivity_HaarMomentTail
import Definitions.hex_53.hex_d4.Def_Nonadditivity_HolevoBits
import Definitions.hex_84.hex_5b.Def_Nonadditivity_HolevoRateLimit
import Definitions.hex_44.hex_8d.Def_Nonadditivity_HolevoTensorSuperadditivity
import Definitions.hex_ce.hex_22.Def_Nonadditivity_InitialNetReduction
import Definitions.hex_ff.hex_68.Def_Nonadditivity_Linearization
import Definitions.hex_f7.hex_c8.Def_Nonadditivity_MatrixRegularRestriction
import Definitions.hex_a3.hex_51.Def_Nonadditivity_Net
import Definitions.hex_1d.hex_46.Def_Nonadditivity_NetPolynomial
import Definitions.hex_57.hex_59.Def_Nonadditivity_NetPolynomialSupport
import Definitions.hex_f7.hex_07.Def_Nonadditivity_ObservableDimension
import Definitions.hex_28.hex_5f.Def_Nonadditivity_PolynomialDilation
import Definitions.hex_ff.hex_4e.Def_Nonadditivity_PolynomialReduction
import Definitions.hex_7b.hex_6e.Def_Nonadditivity_PositiveHolevo
import Definitions.hex_b0.hex_8d.Def_Nonadditivity_ProductPolynomialReduction
import Definitions.hex_96.hex_68.Def_Nonadditivity_PureChannelEntropy
import Definitions.hex_44.hex_b7.Def_Nonadditivity_Qualitative
import Definitions.hex_be.hex_2c.Def_Nonadditivity_QuantumHolevo
import Definitions.hex_57.hex_20.Def_Nonadditivity_RegularCoefficientEnergy
import Definitions.hex_c2.hex_02.Def_Nonadditivity_RegularDilation
import Definitions.hex_a8.hex_87.Def_Nonadditivity_RegularFactorization
import Definitions.hex_80.hex_ff.Def_Nonadditivity_RegularFubini
import Definitions.hex_e1.hex_e2.Def_Nonadditivity_RegularRestriction
import Definitions.hex_16.hex_aa.Def_Nonadditivity_RegularShiftedDilation
import Definitions.hex_00.hex_64.Def_Nonadditivity_RegularizedHolevo
import Definitions.hex_df.hex_07.Def_Nonadditivity_Scalar
import Definitions.hex_1f.hex_53.Def_Nonadditivity_SpectralDamping
import Definitions.hex_a5.hex_20.Def_Nonadditivity_StateEnsembles
import Definitions.hex_01.hex_33.Def_Nonadditivity_StrictEntropy
import Definitions.hex_61.hex_8d.Def_Nonadditivity_StructuredFiniteChannel
import Definitions.hex_81.hex_22.Def_Nonadditivity_StructuredHaarModel
import Definitions.hex_83.hex_46.Def_Nonadditivity_StructuredLinearization
import Definitions.hex_49.hex_52.Def_Nonadditivity_SwitchChannel
import Definitions.hex_d6.hex_f5.Def_Nonadditivity_TensorPartitionReduction
import Definitions.hex_e5.hex_3b.Def_Nonadditivity_TensorPowers
import Definitions.hex_1b.hex_99.Def_Nonadditivity_Weyl
import Definitions.hex_3f.hex_67.Def_Nonadditivity_WeylTensor
import Definitions.hex_94.hex_b0.Def_Nonadditivity_WordBallReduction
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Units.Equiv
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Vector
import Mathlib.Data.Int.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Probability.Independence.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.UniformSpace.HeineCantor
import Theorems.hex_a8.hex_81.Thm_Nonadditivity_DeterministicConsequences_actual_vanishing_diverging

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/




/-!
# Ensembles of actual quantum states

Every average below is proved positive semidefinite and trace one. The
Holevo quantity is a supremum over normalized finite ensembles of states in
the specified output set. Entropies use natural logarithms.
-/

noncomputable section

namespace Nonadditivity.Entropy

open scoped BigOperators ComplexOrder Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]













end Nonadditivity.Entropy

namespace Nonadditivity.StateEnsembles

open Entropy
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]























theorem quantity_nonneg [Nonempty ι] {outputs : Set (DensityMatrix ι)}
    (hne : outputs.Nonempty) : 0 ≤ quantity outputs := by
  obtain ⟨ρ, hρ⟩ := hne
  have h := le_csSup (information_bddAbove outputs)
    (show (singleton ρ hρ).information ∈ Set.range (fun e : Ensemble outputs => e.information)
      from ⟨singleton ρ hρ, rfl⟩)
  simpa [quantity] using h









end Nonadditivity.StateEnsembles

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-! # Holevo information of concrete Kraus channels

The quantity below is defined by all finite ensembles of actual channel
outputs. The adjoint certificate theorem supplies its entropy hypotheses
from the Kraus formula, without assuming trace duality or positivity.
-/

noncomputable section

namespace Nonadditivity.Channels.KrausChannel

open Nonadditivity Entropy AdjointPurity
open scoped Matrix.Norms.L2Operator

variable {ι ο κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ο] [DecidableEq ο] [Fintype κ]









theorem holevo_nonneg [Nonempty ι] [Nonempty ο] (T : KrausChannel ι ο κ) :
    0 ≤ T.holevo := StateEnsembles.quantity_nonneg T.outputs_nonempty









end Nonadditivity.Channels.KrausChannel

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/




/-!
# The actual channel bounds in the manuscript's base-two convention

The underlying Holevo information is defined on finite ensembles of genuine
quantum output states.  Division by the positive constant `log 2` converts
the proved natural-logarithm results without changing any channel or model.
-/

noncomputable section

namespace Nonadditivity.Channels.KrausChannel

variable {ι ο κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype ο] [DecidableEq ο] [Fintype κ]





theorem holevoBits_nonneg [Nonempty ι] [Nonempty ο] (T : KrausChannel ι ο κ) :
    0 ≤ T.holevoBits :=
  div_nonneg T.holevo_nonneg Scalar.log_two_pos.le



end Nonadditivity.Channels.KrausChannel

namespace Nonadditivity.HolevoBits

open Entropy Channels Channels.KrausChannel AdjointPurity BlockConstruction Conversion Scalar
open scoped Matrix.Norms.L2Operator





variable {K : ℕ} [NeZero K]



end Nonadditivity.HolevoBits

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-!
# Asymptotic separation for actual finite quantum channels

The channels in this file are actual finite Kraus CPTP maps. They are chosen
from the proved qualitative realization using the specified normalized Haar
matrix model. The two remaining analytic inputs are displayed explicitly:
Collins--Youn's free-operator bound and the canonical Haar strong convergence
statement. No numerical Holevo family or entropy inequality is assumed.

The quantities here are Holevo information in bits. The file makes no
operational-capacity assertion and requires no coding theorem.
-/

noncomputable section

namespace Nonadditivity.ActualConsequences

open Filter Topology
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.Channels.KrausChannel
open scoped BigOperators Matrix ComplexOrder



attribute [instance] FiniteQuantumChannel.inputFinite FiniteQuantumChannel.inputDecidable
  FiniteQuantumChannel.inputNonempty FiniteQuantumChannel.outputFinite
  FiniteQuantumChannel.outputDecidable FiniteQuantumChannel.outputNonempty
  FiniteQuantumChannel.environmentFinite

namespace FiniteQuantumChannel

















theorem chiTwo_nonneg (T : FiniteQuantumChannel) : 0 ≤ T.chiTwo :=
  (T.channel.tensor T.channel).holevoBits_nonneg

end FiniteQuantumChannel

































end Nonadditivity.ActualConsequences

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/




/-! Unconditional vanishing single-use information and unbounded additive
nonadditivity for actual finite channels. The fixed-moment finite-group model and
spectral damping supply all analytic inputs. An arbitrarily small slack in the
finite two-use bound suffices for these qualitative limits. -/
noncomputable section
namespace Nonadditivity.DeterministicConsequences
open Filter Topology ActualConsequences
open Channels Channels.KrausChannel







theorem separatingFamily_pos {K : ℕ} (hK : 2 ≤ K) : 0 < (separatingFamily K).chi := by
  simp only [separatingFamily,dif_pos hK]
  exact (Classical.choose_spec (exists_actual_separating_channel_positive hK)).1



theorem actual_gap_tendsto_atTop :
    Tendsto (fun K => (separatingFamily K).gap) atTop atTop := by
  obtain ⟨h₁,h₂⟩ := actual_vanishing_diverging
  have hp := h₂.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
  have hn := h₁.const_mul (-2)
  have hh := hp.atTop_add hn
  convert hh using 1
  ext K
  unfold FiniteQuantumChannel.gap
  ring



theorem actual_ratio_tendsto_atTop :
    Tendsto (fun K => (separatingFamily K).twoUseRatio) atTop atTop := by
  obtain ⟨hχ,htwo⟩ := actual_vanishing_diverging
  have hsmall : ∀ᶠ K in atTop, (separatingFamily K).chi < 1 :=
    hχ.eventually (gt_mem_nhds (by norm_num : (0 : ℝ)<1))
  have hbound : ∀ᶠ K in atTop,
      (separatingFamily K).chiTwo/2 ≤ (separatingFamily K).twoUseRatio := by
    filter_upwards [hsmall,eventually_ge_atTop 2] with K hs hK
    have hp := separatingFamily_pos hK
    have hn := (separatingFamily K).chiTwo_nonneg
    have hm := mul_le_mul_of_nonneg_left hs.le hn
    unfold FiniteQuantumChannel.twoUseRatio
    apply (le_div_iff₀ (by positivity : 0<2*(separatingFamily K).chi)).2
    nlinarith
  exact tendsto_atTop_mono' atTop hbound htwo















end Nonadditivity.DeterministicConsequences

end

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/




/-! Unconditional vanishing single-use information and unbounded additive
nonadditivity for actual finite channels. The fixed-moment finite-group model and
spectral damping supply all analytic inputs. An arbitrarily small slack in the
finite two-use bound suffices for these qualitative limits. -/

open Nonadditivity
open Nonadditivity.DeterministicConsequences
open Filter Topology ActualConsequences
open Channels Channels.KrausChannel

theorem solution {ε : ℝ} (hε : 0<ε) (A R : ℝ) :
    ∃ T : FiniteQuantumChannel,
      0<T.chi ∧ T.chi≤ε ∧ A≤T.gap ∧ R≤T.twoUseRatio := by
  have hs : ∀ᶠ K in atTop, (separatingFamily K).chi<ε :=
    actual_vanishing_diverging.1.eventually (gt_mem_nhds hε)
  have hg : ∀ᶠ K in atTop, A≤(separatingFamily K).gap :=
    actual_gap_tendsto_atTop.eventually (eventually_ge_atTop A)
  have hr : ∀ᶠ K in atTop, R≤(separatingFamily K).twoUseRatio :=
    actual_ratio_tendsto_atTop.eventually (eventually_ge_atTop R)
  obtain ⟨K,hK,hs,hg,hr⟩ := ((eventually_ge_atTop 2).and (hs.and (hg.and hr))).exists
  exact ⟨separatingFamily K,separatingFamily_pos hK,hs.le,hg,hr⟩
