-- Prove2me | Theorems.hex_43.hex_39.Thm_AbelianTargets_Probability_minimumCoordinate_push
-- name    : AbelianTargets.Probability.minimumCoordinate_push
-- status  : Proved
-- author  : @username
-- created : 2026-10-19T03:37:43.775342+00:00
-- url     : https://prove2.me/theorems/4339fe90-3e7d-46c7-924c-14a56143009c
-- title:
--   Minimum support coordinates commute with pushforward
-- statement:
--   Let $V,W$ be finite sets, $f:V\to W$, $c:W\to\mathbb Z$, and let $p$ be a probability distribution on $V$. For an integer coordinate function, write $\mu_c(p)$ for its minimum on the positive support of $p$. Then
--   $$\mu_c(f_*p)=\mu_{c\circ f}(p).$$
--   The assertion includes noninjective maps $f$: pushforward combines the masses on every fiber.
-- source:
--   Ruijun Wang, Continuous graph homomorphisms of higher dimensional abelian group actions, arXiv:2609.39824v1 (2026), Sections 3–6 and Proposition 7.1; https://arxiv.org/html/2609.39824v1. This helper is formalization-specific infrastructure, not a separately numbered assertion of the paper. Original Lean proof: AbelianTargets/SupportChartNaturality.lean, lines 40–52; raw UTF-8 source SHA-256 9b07eeb4faaa5e016de3c47ce1afbf496e48bd8dc4f27ec01a8dce8d0409d56a. No public source repository commit was available.

import Definitions.hex_1e.hex_c6.Def_AT260939824_Actions
import Definitions.hex_ec.hex_c1.Def_AT260939824_BottomEdgeSplice
import Definitions.hex_ea.hex_d7.Def_AT260939824_CarrierCellRealization
import Definitions.hex_d8.hex_8c.Def_AT260939824_CarrierFanMoves
import Definitions.hex_67.hex_58.Def_AT260939824_CarrierGeometry
import Definitions.hex_d6.hex_87.Def_AT260939824_CompressedWords
import Definitions.hex_27.hex_47.Def_AT260939824_DigitPathRealization
import Definitions.hex_64.hex_4b.Def_AT260939824_DoubleCoverLifts
import Definitions.hex_07.hex_19.Def_AT260939824_EndpointCorrection
import Definitions.hex_bf.hex_36.Def_AT260939824_FixedSlotInterpolation
import Definitions.hex_c6.hex_fc.Def_AT260939824_IntervalCarriers
import Definitions.hex_c6.hex_59.Def_AT260939824_Probability
import Definitions.hex_d1.hex_3c.Def_AT260939824_ProbabilityMap
import Definitions.hex_0a.hex_70.Def_AT260939824_ProbabilityParameters
import Definitions.hex_41.hex_a3.Def_AT260939824_RectangleHalfGluing
import Definitions.hex_6b.hex_76.Def_AT260939824_ReducedWalks
import Definitions.hex_ad.hex_fe.Def_AT260939824_RelativePathContraction
import Definitions.hex_de.hex_4e.Def_AT260939824_Rounding
import Definitions.hex_98.hex_22.Def_AT260939824_SegmentedOddPath
import Definitions.hex_68.hex_3d.Def_AT260939824_SimplicialSupport
import Definitions.hex_fc.hex_de.Def_AT260939824_SupportGeometry
import Definitions.hex_fa.hex_cc.Def_AT260939824_SupportModel
import Definitions.hex_8f.hex_0d.Def_AT260939824_SupportPathClasses
import Definitions.hex_69.hex_7f.Def_AT260939824_SupportSkeletonMap
import Definitions.hex_4b.hex_a8.Def_AT260939824_SupportWitness
import Definitions.hex_c6.hex_39.Def_AT260939824_TopologicalWalks
import Definitions.hex_a7.hex_ec.Def_AT260939824_VariableRowFamilies
import Definitions.hex_53.hex_93.Def_AT260939824_WordPathHelpers
import Init
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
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
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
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
namespace AbelianTargets
end AbelianTargets
open AbelianTargets
open scoped BigOperators unitInterval
attribute [local instance] Classical.propDecidable
namespace AbelianTargets.Probability
end AbelianTargets.Probability
open AbelianTargets
open AbelianTargets.Probability
variable {V W : Type*} [Fintype V] [Fintype W]

theorem AbelianTargets.Probability.minimumCoordinate_push (f : V → W) (c : W → ℤ) (p : Probability V) :
    minimumCoordinate c (push f p)=minimumCoordinate (c ∘ f) p := by sorry
