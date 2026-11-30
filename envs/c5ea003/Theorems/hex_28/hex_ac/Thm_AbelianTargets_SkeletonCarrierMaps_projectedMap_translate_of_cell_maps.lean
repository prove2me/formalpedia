-- Prove2me | Theorems.hex_28.hex_ac.Thm_AbelianTargets_SkeletonCarrierMaps_projectedMap_translate_of_cell_maps
-- name    : AbelianTargets.SkeletonCarrierMaps.projectedMap_translate_of_cell_maps
-- status  : Proved
-- author  : @username
-- created : 2026-10-19T03:39:33.629429+00:00
-- url     : https://prove2.me/theorems/28ac457f-2af3-4bcd-8e45-33e1f0a89ea1
-- title:
--   Translation-equivariant cell maps give the parity covariance of their projection
-- statement:
--   Let $T,U$ be bounded integer rectangular tilings in dimension $d$. Let $D$ be support torsion data for a finite graph $H$ with exponent $k>0$, put $m=2k+1$, and fix $K\in\mathbb N$ and a coordinate $i$. Let $F,G$ be compatible continuous maps on all cells of $T,U$ into their height-$K$ interval carriers in coordinate $i$. For $a\in\mathbb Z^d$, assume every translated cell $R+a$ of $T$ is a cell of $U$ and
--   $$G_{R+a}(z+a)=T_{a_i}(F_R(z))\qquad(R\in\operatorname{Cells}(T),\ z\in R).$$
--   Then the glued projected maps satisfy
--   $$P_G(z+a)=\tau^{\,a_i\bmod2}P_F(z)\qquad(z\in\mathbb R^d),$$
--   where $T_{a_i}$ is horizontal carrier translation and $\tau$ is support-shore swap.
-- source:
--   Ruijun Wang, Continuous graph homomorphisms of higher dimensional abelian group actions, arXiv:2609.39824v1 (30 September 2026), Sections 2–7, supporting construction for Theorem 1.4 and Proposition 7.1; https://arxiv.org/html/2609.39824v1. Formalization-specific helper: AbelianTargets/ProjectedAtlasCovariance.lean, lines 24–47; SHA256 8b0db698dad2d15c438cf060cd4366325c3a3dd928378d61b4514c78871b2b1c.

import Definitions.hex_1e.hex_c6.Def_AT260939824_Actions
import Definitions.hex_0a.hex_81.Def_AT260939824_AnisotropicMarkers
import Definitions.hex_da.hex_d9.Def_AT260939824_AtlasBoundaryCarrierMaps
import Definitions.hex_ef.hex_6b.Def_AT260939824_AtlasBoxes
import Definitions.hex_4b.hex_65.Def_AT260939824_AtlasRankRecursion
import Definitions.hex_ec.hex_c1.Def_AT260939824_BottomEdgeSplice
import Definitions.hex_ea.hex_d7.Def_AT260939824_CarrierCellRealization
import Definitions.hex_d8.hex_8c.Def_AT260939824_CarrierFanMoves
import Definitions.hex_67.hex_58.Def_AT260939824_CarrierGeometry
import Definitions.hex_07.hex_7d.Def_AT260939824_CarrierIntervalInclusion
import Definitions.hex_4d.hex_6d.Def_AT260939824_CarrierProjectionGluing
import Definitions.hex_b3.hex_4e.Def_AT260939824_CarrierProjectionNaturality
import Definitions.hex_93.hex_4b.Def_AT260939824_CarrierTranslationGeometry
import Definitions.hex_45.hex_2a.Def_AT260939824_ClopenMarkers
import Definitions.hex_d6.hex_87.Def_AT260939824_CompressedWords
import Definitions.hex_b9.hex_85.Def_AT260939824_ContinuousAtlasPatterns
import Definitions.hex_5c.hex_32.Def_AT260939824_ContinuousMarkerBoxes
import Definitions.hex_c3.hex_5d.Def_AT260939824_ControlledCone
import Definitions.hex_6c.hex_2e.Def_AT260939824_CovariantCuts
import Definitions.hex_27.hex_47.Def_AT260939824_DigitPathRealization
import Definitions.hex_ad.hex_43.Def_AT260939824_Dimension
import Definitions.hex_64.hex_4b.Def_AT260939824_DoubleCoverLifts
import Definitions.hex_07.hex_19.Def_AT260939824_EndpointCorrection
import Definitions.hex_bf.hex_36.Def_AT260939824_FixedSlotInterpolation
import Definitions.hex_a8.hex_71.Def_AT260939824_IntegerGridIntervals
import Definitions.hex_60.hex_dd.Def_AT260939824_IntegerPrismChart
import Definitions.hex_64.hex_5d.Def_AT260939824_IntegerPrismTranslation
import Definitions.hex_c6.hex_fc.Def_AT260939824_IntervalCarriers
import Definitions.hex_61.hex_65.Def_AT260939824_MarkerExistence
import Definitions.hex_ad.hex_94.Def_AT260939824_MarkerMap
import Definitions.hex_2f.hex_51.Def_AT260939824_MarkerPriorities
import Definitions.hex_bf.hex_e7.Def_AT260939824_MarkerWindows
import Definitions.hex_c1.hex_0d.Def_AT260939824_OrbitMarkerCuts
import Definitions.hex_1d.hex_e0.Def_AT260939824_ParityCoordinates
import Definitions.hex_9f.hex_90.Def_AT260939824_ParityFields
import Definitions.hex_63.hex_46.Def_AT260939824_ParitySwapGeometry
import Definitions.hex_e8.hex_d2.Def_AT260939824_PriorityCuts
import Definitions.hex_c6.hex_59.Def_AT260939824_Probability
import Definitions.hex_d1.hex_3c.Def_AT260939824_ProbabilityMap
import Definitions.hex_0a.hex_70.Def_AT260939824_ProbabilityParameters
import Definitions.hex_93.hex_7e.Def_AT260939824_ProjectedAtlasMaps
import Definitions.hex_41.hex_a3.Def_AT260939824_RectangleHalfGluing
import Definitions.hex_92.hex_35.Def_AT260939824_RectangularAtlasBoundary
import Definitions.hex_6b.hex_0c.Def_AT260939824_RectangularBoundaryStrata
import Definitions.hex_5c.hex_67.Def_AT260939824_RectangularCells
import Definitions.hex_fb.hex_0f.Def_AT260939824_RectangularCone
import Definitions.hex_f5.hex_43.Def_AT260939824_RectangularTranslation
import Definitions.hex_6b.hex_76.Def_AT260939824_ReducedWalks
import Definitions.hex_2a.hex_e0.Def_AT260939824_RegularAnisotropicAtlas
import Definitions.hex_ad.hex_fe.Def_AT260939824_RelativePathContraction
import Definitions.hex_de.hex_4e.Def_AT260939824_Rounding
import Definitions.hex_98.hex_22.Def_AT260939824_SegmentedOddPath
import Definitions.hex_5d.hex_25.Def_AT260939824_SimplicialChartGluing
import Definitions.hex_68.hex_3d.Def_AT260939824_SimplicialSupport
import Definitions.hex_fc.hex_de.Def_AT260939824_SupportGeometry
import Definitions.hex_fa.hex_cc.Def_AT260939824_SupportModel
import Definitions.hex_8f.hex_0d.Def_AT260939824_SupportPathClasses
import Definitions.hex_4b.hex_a8.Def_AT260939824_SupportWitness
import Definitions.hex_c6.hex_39.Def_AT260939824_TopologicalWalks
import Definitions.hex_a7.hex_ec.Def_AT260939824_VariableRowFamilies
import Definitions.hex_53.hex_93.Def_AT260939824_WordPathHelpers
import Init
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.Transitive
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Clopen
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Homotopy.Path
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.LocallyFinite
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

/-! Literal covariance of the global projected map follows from cell-map covariance. -/
namespace AbelianTargets
end AbelianTargets
open AbelianTargets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace AbelianTargets.SkeletonCarrierMaps
end AbelianTargets.SkeletonCarrierMaps
open AbelianTargets
open AbelianTargets.SkeletonCarrierMaps
variable {d:ℕ} {K₀ K₁:Fin d→ℕ}
variable {T:IntegerRectangularTiling d K₀} {U:IntegerRectangularTiling d K₁}
variable {W:Type*} [Fintype W] {H:SimpleGraph W} (D:SupportTorsionData H)
variable {K:ℕ} {i:Fin d}
variable (F:SkeletonCarrierMaps T (2*D.power+1) K i (d+1))

theorem AbelianTargets.SkeletonCarrierMaps.projectedMap_translate_of_cell_maps
    (G:SkeletonCarrierMaps U (2*D.power+1) K i (d+1)) (a:Fin d→ℤ)
    (hcell:∀R:RectangularCell d,R∈T.cells→R.translate a∈U.cells)
    (hmap:∀(R:RectangularCell d)(hR:R∈T.cells)(z:CellClosedDomain R),
      G.map (R.translate a) (hcell R hR) (R.translate a).rank_lt_succ_dimension
        (R.translateClosedPoint a z)=
          IntervalCarriers.realizationTranslation (a i)
            (F.map R hR R.rank_lt_succ_dimension z)) (z:RealCoordinates d) :
    G.projectedMap D (translateCoordinates a z)=
      SupportPair.paritySwap H (a i) (F.projectedMap D z) := by sorry
