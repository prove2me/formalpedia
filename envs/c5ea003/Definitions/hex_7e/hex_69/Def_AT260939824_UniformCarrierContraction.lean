-- Prove2me | Definitions.hex_7e.hex_69.Def_AT260939824_UniformCarrierContraction
-- name    : AT260939824_UniformCarrierContraction
-- status  : Definition
-- author  : @username
-- created : 2026-10-19T03:26:41.085329+00:00
-- url     : https://prove2.me/theorems/7e69eb76-051c-4e89-be34-b4ca592e0959
-- title:
--   Uniform carrier speeds and weakening contraction bounds
-- statement:
--   For a controlled contraction $H$ to a point $p$ in a metric space, with track-speed bound $D$ and joint bound $J$, any larger bounds $D'\ge D$, $J'\ge J$ give a controlled contraction with the same underlying map. The common carrier track-speed constant is defined for natural parameters $m,T$ by
--   $$D_{\mathrm{car}}(m,T)=2(3m+8)(T+1).$$
--   It depends on the carrier height and presentation base, rather than the interval width. These definitions allow individually constructed contractions to be recorded with one common pair of bounds across a finite width family.
-- source:
--   Ruijun Wang, Continuous graph homomorphisms of higher dimensional abelian group actions, arXiv:2609.39824v1 (30 September 2026), Sections 2–7, supporting construction for Theorem 1.4 and Proposition 7.1; https://arxiv.org/html/2609.39824v1. Formalization-specific infrastructure in the import closure; individual helper assertions are not represented as separately numbered paper theorems. Original Lean module AbelianTargets/UniformCarrierContraction.lean, selected declaration lines 10-19, 28; SHA-256 8f857ef5753408357ac8e08e4f41dfbf4382b936e76df54b4af2ef5fb4005917. Selected spans are from the final generated manifest. The original source snapshot is local; no public repository URL or commit was available.

import Definitions.hex_1e.hex_c6.Def_AT260939824_Actions
import Definitions.hex_ec.hex_c1.Def_AT260939824_BottomEdgeSplice
import Definitions.hex_ea.hex_d7.Def_AT260939824_CarrierCellRealization
import Definitions.hex_a2.hex_20.Def_AT260939824_CarrierControlledContraction
import Definitions.hex_d8.hex_8c.Def_AT260939824_CarrierFanMoves
import Definitions.hex_67.hex_58.Def_AT260939824_CarrierGeometry
import Definitions.hex_07.hex_d0.Def_AT260939824_CarrierHeightChain
import Definitions.hex_62.hex_6e.Def_AT260939824_CarrierHeightDeformation
import Definitions.hex_80.hex_b4.Def_AT260939824_CommonHeightCarrierContraction
import Definitions.hex_d6.hex_87.Def_AT260939824_CompressedWords
import Definitions.hex_4f.hex_26.Def_AT260939824_DigitBottomCombing
import Definitions.hex_27.hex_47.Def_AT260939824_DigitPathRealization
import Definitions.hex_07.hex_19.Def_AT260939824_EndpointCorrection
import Definitions.hex_bf.hex_36.Def_AT260939824_FixedSlotInterpolation
import Definitions.hex_c6.hex_fc.Def_AT260939824_IntervalCarriers
import Definitions.hex_50.hex_ba.Def_AT260939824_JointCarrierRows
import Definitions.hex_6a.hex_1a.Def_AT260939824_LowerCarrierCollapse
import Definitions.hex_16.hex_9f.Def_AT260939824_OneHeightDeformation
import Definitions.hex_06.hex_f6.Def_AT260939824_ParallelCollapse
import Definitions.hex_c6.hex_59.Def_AT260939824_Probability
import Definitions.hex_d1.hex_3c.Def_AT260939824_ProbabilityMap
import Definitions.hex_3b.hex_3d.Def_AT260939824_ProbabilityPushDirac
import Definitions.hex_62.hex_9d.Def_AT260939824_RealizedBottomCombing
import Definitions.hex_41.hex_a3.Def_AT260939824_RectangleHalfGluing
import Definitions.hex_ad.hex_fe.Def_AT260939824_RelativePathContraction
import Definitions.hex_de.hex_4e.Def_AT260939824_Rounding
import Definitions.hex_68.hex_3d.Def_AT260939824_SimplicialSupport
import Definitions.hex_fc.hex_de.Def_AT260939824_SupportGeometry
import Definitions.hex_fa.hex_cc.Def_AT260939824_SupportModel
import Definitions.hex_6a.hex_18.Def_AT260939824_TriangleCollapse
import Definitions.hex_58.hex_bd.Def_AT260939824_UpperCarrierCollapse
import Definitions.hex_a7.hex_ec.Def_AT260939824_VariableRowFamilies
import Definitions.hex_92.hex_3a.Def_AT260939824_VerticalCarrierCollapse
import Definitions.hex_53.hex_93.Def_AT260939824_WordPathHelpers
import Init
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Path
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UnitInterval

set_option autoImplicit false

set_option backward.isDefEq.respectTransparency false

namespace AbelianTargets.ControlledContraction
open scoped NNReal
noncomputable section

def weaken {Z : Type*} [MetricSpace Z] {p : Z} {D J : ℝ≥0}
    (H : ControlledContraction p D J) (D' J' : ℝ≥0) (hD : D ≤ D') (hJ : J ≤ J') :
    ControlledContraction p D' J' where
  map := H.map
  continuous := H.continuous
  at_zero := H.at_zero
  at_one := H.at_one
  fixes := H.fixes
  track z := (H.track z).weaken hD
  joint := H.joint.weaken hJ

end
end AbelianTargets.ControlledContraction

namespace AbelianTargets.IntervalCarriers
open scoped NNReal BigOperators
noncomputable section

def uniformCarrierSpeed (m T : ℕ) : ℝ≥0 := (2*((3*m+8)*(T+1)) : ℕ)







end
end AbelianTargets.IntervalCarriers


