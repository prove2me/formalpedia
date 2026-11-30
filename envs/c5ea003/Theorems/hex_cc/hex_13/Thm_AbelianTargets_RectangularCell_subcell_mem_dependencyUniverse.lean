-- Prove2me | Theorems.hex_cc.hex_13.Thm_AbelianTargets_RectangularCell_subcell_mem_dependencyUniverse
-- name    : AbelianTargets.RectangularCell.subcell_mem_dependencyUniverse
-- status  : Proved
-- author  : @username
-- created : 2026-10-19T03:48:15.587439+00:00
-- url     : https://prove2.me/theorems/cc1384ec-b3cf-41f5-8288-801360204aa1
-- title:
--   Every bounded subcell lies in a finite dependency universe
-- statement:
--   Fix a natural dimension $d$, coordinate bounds $K_i\in\mathbb N$, and a point $z\in\mathbb R^d$. Suppose an integer rectangular cell $R$ contains $z$ and has side width at most $K_i$ in each coordinate. If another integer cell $Q$ satisfies $\overline Q\subseteq\overline R$, then $Q$ belongs to the finite dependency universe at $z$ determined by the bounds $K$. In particular, both integer endpoints of $Q$ lie between $\lceil z_i-K_i\rceil$ and $\lfloor z_i+K_i\rfloor$.
--
--   Writing $Q^-_i,Q^+_i$ for the integer endpoints of $Q$, the finite bounds are
--   $$\lceil z_i-K_i\rceil\le Q^-_i\le Q^+_i\le\lfloor z_i+K_i\rfloor.$$
-- source:
--   Ruijun Wang, Continuous graph homomorphisms of higher dimensional abelian group actions, arXiv:2609.39824v1 (2026), Sections 3–6 and Proposition 7.1; https://arxiv.org/html/2609.39824v1. This helper is formalization-specific infrastructure, not a separately numbered assertion of the paper. Original Lean proof: AbelianTargets/FiniteAtlasDependencyPatterns.lean, lines 17–31; raw UTF-8 source SHA-256 ef0c547865ea892fde31bd569a4bf7556f61efa85fa8f5140f8a7f9b6431b255. No public source repository commit was available.

import Definitions.hex_1e.hex_c6.Def_AT260939824_Actions
import Definitions.hex_0a.hex_81.Def_AT260939824_AnisotropicMarkers
import Definitions.hex_ef.hex_6b.Def_AT260939824_AtlasBoxes
import Definitions.hex_45.hex_2a.Def_AT260939824_ClopenMarkers
import Definitions.hex_b9.hex_85.Def_AT260939824_ContinuousAtlasPatterns
import Definitions.hex_5c.hex_32.Def_AT260939824_ContinuousMarkerBoxes
import Definitions.hex_6c.hex_2e.Def_AT260939824_CovariantCuts
import Definitions.hex_ad.hex_43.Def_AT260939824_Dimension
import Definitions.hex_62.hex_d5.Def_AT260939824_FiniteAtlasDependencyPatterns
import Definitions.hex_a8.hex_71.Def_AT260939824_IntegerGridIntervals
import Definitions.hex_61.hex_65.Def_AT260939824_MarkerExistence
import Definitions.hex_ad.hex_94.Def_AT260939824_MarkerMap
import Definitions.hex_2f.hex_51.Def_AT260939824_MarkerPriorities
import Definitions.hex_bf.hex_e7.Def_AT260939824_MarkerWindows
import Definitions.hex_c1.hex_0d.Def_AT260939824_OrbitMarkerCuts
import Definitions.hex_1d.hex_e0.Def_AT260939824_ParityCoordinates
import Definitions.hex_9f.hex_90.Def_AT260939824_ParityFields
import Definitions.hex_e8.hex_d2.Def_AT260939824_PriorityCuts
import Definitions.hex_c6.hex_59.Def_AT260939824_Probability
import Definitions.hex_92.hex_35.Def_AT260939824_RectangularAtlasBoundary
import Definitions.hex_6b.hex_0c.Def_AT260939824_RectangularBoundaryStrata
import Definitions.hex_5c.hex_67.Def_AT260939824_RectangularCells
import Definitions.hex_8e.hex_32.Def_AT260939824_RectangularLocalFiniteness
import Definitions.hex_de.hex_4e.Def_AT260939824_Rounding
import Definitions.hex_fa.hex_cc.Def_AT260939824_SupportModel
import Init
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.Transitive
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Clopen
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.Constructions
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Separation.Profinite
import Mathlib.Topology.UniformSpace.HeineCantor

set_option autoImplicit false

/-! A finite atlas pattern containing every boundary dependency of every
cell through a fixed spatial point. The universe includes all subcells,
even when their boundary is far from the fixed point. -/
namespace AbelianTargets
end AbelianTargets
open AbelianTargets
open Filter Topology
namespace AbelianTargets.RectangularCell
end AbelianTargets.RectangularCell
open AbelianTargets
open AbelianTargets.RectangularCell
variable {d : ℕ}

theorem AbelianTargets.RectangularCell.subcell_mem_dependencyUniverse (K : Fin d→ℕ) (z : RealCoordinates d)
    (R Q : RectangularCell d) (hR : HasBoundedSides K R)
    (hz : z∈R.closedBox) (hsub : Q.closedBox⊆R.closedBox) :
    Q∈dependencyUniverse K z := by sorry
