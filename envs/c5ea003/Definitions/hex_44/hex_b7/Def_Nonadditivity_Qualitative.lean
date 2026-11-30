-- Prove2me | Definitions.hex_44.hex_b7.Def_Nonadditivity_Qualitative
-- name    : Nonadditivity_Qualitative
-- status  : Definition
-- author  : @JWang226
-- created : 2026-10-07T20:40:17.692989+00:00
-- url     : https://prove2.me/theorems/44b78353-e10c-431c-b4e7-849d411eaee9
-- title:
--   Exact input dimension of the block construction
-- statement:
--   Let $K>0$ and $n\ge0$ be integers, let $I$ be a finite local matrix index set of cardinality $N$, and let $I_n(I)$ denote the recursively nested $n$-fold tensor index. The input index of the switched, Weyl-extended block construction has cardinality
--   $$\left|\bigl(\mathbb Z/(K^n\mathbb Z)\bigr)^2\times\bigl(\{0,1\}\times I_n(I)\bigr)\right|=2N^nK^{2n}.$$
--   The two residue coordinates encode the Weyl labels, and the Boolean coordinate encodes the switch. This bundle supplies the exact combinatorial dimension identity used after the finite local realization has been chosen.
-- source:
--   https://github.com/JWang226/Holevo-Additivity-Gap/blob/635aa93eb3a2310b79fd5371e2ce311914ec5887/Nonadditivity/Qualitative.lean#L30-L37

import Definitions.hex_84.hex_95.Def_Nonadditivity_AdjointPurity
import Definitions.hex_01.hex_c3.Def_Nonadditivity_BellOutput
import Definitions.hex_6f.hex_69.Def_Nonadditivity_BlockBell
import Definitions.hex_28.hex_74.Def_Nonadditivity_BlockConstruction
import Definitions.hex_8f.hex_e1.Def_Nonadditivity_BlockScalars
import Definitions.hex_68.hex_dd.Def_Nonadditivity_ChannelEntropy
import Definitions.hex_d5.hex_51.Def_Nonadditivity_ChannelExtensions
import Definitions.hex_0a.hex_2c.Def_Nonadditivity_ChannelReindex
import Definitions.hex_e0.hex_1f.Def_Nonadditivity_ChannelTensorControl
import Definitions.hex_91.hex_f2.Def_Nonadditivity_Channels
import Definitions.hex_c1.hex_d9.Def_Nonadditivity_ConditionalStates
import Definitions.hex_48.hex_2f.Def_Nonadditivity_ConjugateChannel
import Definitions.hex_a7.hex_c9.Def_Nonadditivity_Conversion
import Definitions.hex_e8.hex_a2.Def_Nonadditivity_Entropy
import Definitions.hex_d1.hex_46.Def_Nonadditivity_EntropyMixtures
import Definitions.hex_e8.hex_2d.Def_Nonadditivity_EntropyProducts
import Definitions.hex_7e.hex_79.Def_Nonadditivity_FiniteRealization
import Definitions.hex_89.hex_94.Def_Nonadditivity_FreeBridge
import Definitions.hex_ec.hex_77.Def_Nonadditivity_FreeModel
import Definitions.hex_a3.hex_51.Def_Nonadditivity_Net
import Definitions.hex_96.hex_68.Def_Nonadditivity_PureChannelEntropy
import Definitions.hex_be.hex_2c.Def_Nonadditivity_QuantumHolevo
import Definitions.hex_a5.hex_20.Def_Nonadditivity_StateEnsembles
import Definitions.hex_49.hex_52.Def_Nonadditivity_SwitchChannel
import Definitions.hex_e5.hex_3b.Def_Nonadditivity_TensorPowers
import Definitions.hex_1b.hex_99.Def_Nonadditivity_Weyl
import Definitions.hex_3f.hex_67.Def_Nonadditivity_WeylTensor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Nonadditivity.FiniteChannelRealization
end Nonadditivity.FiniteChannelRealization

/-
Copyright (c) 2026 the Nonadditivity project contributors.
All rights reserved. See COPYRIGHT.md for licensing and attribution.
-/





/-! # Qualitative realization by actual finite quantum channels

All Bell, entropy, finite-net, switch, and Weyl steps are proved. The
remaining premises are an upper bound on the limiting observable norm and
convergence in probability of the concrete finite block adjoints. There is
no assumed finite-matrix norm certificate or assumed Holevo inequality.

The entropies and Holevo quantities in this module use natural logarithms.
-/

noncomputable section

namespace Nonadditivity.Qualitative

open Entropy Channels Channels.KrausChannel AdjointPurity
open BlockConstruction Conversion BlockScalars
open scoped Matrix.Norms.L2Operator

variable {K : ℕ} [NeZero K]

/-- The exact input dimension of the constructed channel, before any
quantitative choice of the local matrix dimension is made. -/
theorem constructed_input_dimension (ι : Type*) [Fintype ι] (n : ℕ) :
    Fintype.card ((ZMod (K ^ n) × ZMod (K ^ n)) × (Bool × TensorChainIndex ι n)) =
      2 * Fintype.card ι ^ n * K ^ (2 * n) := by
  simp only [Fintype.card_prod, ZMod.card, Fintype.card_bool, tensorChainIndex_card]
  rw [show 2 * n = n * 2 by omega, pow_mul]
  ring









end Nonadditivity.Qualitative


