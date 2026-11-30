-- Prove2me | Definitions.hex_c8.hex_a7.Def_AT260939824_AtlasControlledCellExtension
-- name    : AT260939824_AtlasControlledCellExtension
-- status  : Definition
-- author  : @username
-- created : 2026-10-19T03:07:45.946435+00:00
-- url     : https://prove2.me/theorems/c8a714a2-e746-48d2-98ab-0cdff0b07a1f
-- title:
--   A controlled extension interface for one atlas cell
-- statement:
--   Let compatible lower-cell maps satisfy coordinate inequalities with constants $C_j$. Suppose the distinguished side of the parent cell has positive length and its carrier has a controlled contraction based at the left endpoint. The module assembles normalized prism boundary data and the actual endpoint-preserving cell extension.
--
--   The coordinate-bound predicate retains every physical-coordinate estimate explicitly, so it can be propagated in the quantitative rank construction.
-- source:
--   Ruijun Wang, Continuous graph homomorphisms of higher dimensional abelian group actions, arXiv:2609.39824v1 (2026), Section(s) 5; https://arxiv.org/abs/2609.39824v1. This item is auxiliary infrastructure of the accompanying formalization, not a claim that each implementation definition is separately numbered in the paper. Original Lean module AbelianTargets/AtlasControlledCellExtension.lean, selected declaration lines 13-18, 24-28, 32-36; SHA-256 3c3be16ae7aec5977cf5f387d43a3205e810755c37b2db7ed8c444f127d50f86. Selected spans are from the final generated manifest. The original source snapshot is local; no public repository URL or commit was available.

import Definitions.hex_1e.hex_c6.Def_AT260939824_Actions
import Definitions.hex_0a.hex_81.Def_AT260939824_AnisotropicMarkers
import Definitions.hex_da.hex_d9.Def_AT260939824_AtlasBoundaryCarrierMaps
import Definitions.hex_06.hex_6c.Def_AT260939824_AtlasBoundaryPathBounds
import Definitions.hex_33.hex_70.Def_AT260939824_AtlasBoundaryTransverseBounds
import Definitions.hex_ef.hex_6b.Def_AT260939824_AtlasBoxes
import Definitions.hex_b1.hex_17.Def_AT260939824_AtlasCarrierEndpoints
import Definitions.hex_4b.hex_65.Def_AT260939824_AtlasRankRecursion
import Definitions.hex_b1.hex_29.Def_AT260939824_AtlasRelativeCellExtension
import Definitions.hex_ea.hex_d7.Def_AT260939824_CarrierCellRealization
import Definitions.hex_67.hex_58.Def_AT260939824_CarrierGeometry
import Definitions.hex_07.hex_7d.Def_AT260939824_CarrierIntervalInclusion
import Definitions.hex_45.hex_2a.Def_AT260939824_ClopenMarkers
import Definitions.hex_d6.hex_87.Def_AT260939824_CompressedWords
import Definitions.hex_b9.hex_85.Def_AT260939824_ContinuousAtlasPatterns
import Definitions.hex_5c.hex_32.Def_AT260939824_ContinuousMarkerBoxes
import Definitions.hex_c3.hex_5d.Def_AT260939824_ControlledCone
import Definitions.hex_6c.hex_2e.Def_AT260939824_CovariantCuts
import Definitions.hex_27.hex_47.Def_AT260939824_DigitPathRealization
import Definitions.hex_ad.hex_43.Def_AT260939824_Dimension
import Definitions.hex_bf.hex_36.Def_AT260939824_FixedSlotInterpolation
import Definitions.hex_a8.hex_71.Def_AT260939824_IntegerGridIntervals
import Definitions.hex_60.hex_dd.Def_AT260939824_IntegerPrismChart
import Definitions.hex_36.hex_79.Def_AT260939824_IntegerPrismFilling
import Definitions.hex_c6.hex_fc.Def_AT260939824_IntervalCarriers
import Definitions.hex_61.hex_65.Def_AT260939824_MarkerExistence
import Definitions.hex_ad.hex_94.Def_AT260939824_MarkerMap
import Definitions.hex_2f.hex_51.Def_AT260939824_MarkerPriorities
import Definitions.hex_bf.hex_e7.Def_AT260939824_MarkerWindows
import Definitions.hex_c1.hex_0d.Def_AT260939824_OrbitMarkerCuts
import Definitions.hex_1d.hex_e0.Def_AT260939824_ParityCoordinates
import Definitions.hex_9f.hex_90.Def_AT260939824_ParityFields
import Definitions.hex_e8.hex_d2.Def_AT260939824_PriorityCuts
import Definitions.hex_c6.hex_59.Def_AT260939824_Probability
import Definitions.hex_d1.hex_3c.Def_AT260939824_ProbabilityMap
import Definitions.hex_3b.hex_3d.Def_AT260939824_ProbabilityPushDirac
import Definitions.hex_92.hex_35.Def_AT260939824_RectangularAtlasBoundary
import Definitions.hex_6b.hex_0c.Def_AT260939824_RectangularBoundaryStrata
import Definitions.hex_5c.hex_67.Def_AT260939824_RectangularCells
import Definitions.hex_fb.hex_0f.Def_AT260939824_RectangularCone
import Definitions.hex_f5.hex_43.Def_AT260939824_RectangularTranslation
import Definitions.hex_2a.hex_e0.Def_AT260939824_RegularAnisotropicAtlas
import Definitions.hex_ad.hex_fe.Def_AT260939824_RelativePathContraction
import Definitions.hex_de.hex_4e.Def_AT260939824_Rounding
import Definitions.hex_fc.hex_de.Def_AT260939824_SupportGeometry
import Definitions.hex_fa.hex_cc.Def_AT260939824_SupportModel
import Init
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.Group.Conj
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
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
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Dynamics.Transitive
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

namespace AbelianTargets
noncomputable section
open scoped NNReal unitInterval
variable {d : ℕ} {K₀ : Fin d→ℕ} {T : IntegerRectangularTiling d K₀}
variable {m K : ℕ} {i : Fin d} {R : RectangularCell d}

namespace LowerCellCarrierMaps

def CoordinateBounds (F : LowerCellCarrierMaps T m K i R) (C : Fin d→ℝ≥0) : Prop :=
  ∀ (k : Fin d) (Q : RectangularCell d) (hQ : Q∈T.cells) (hrQ : Q.rank<R.rank)
    (z : RealCoordinates d) (x y : ℝ)
    (hx : Function.update z k x∈Q.closedBox) (hy : Function.update z k y∈Q.closedBox),
    dist (F.map Q hQ hrQ ⟨Function.update z k x,hx⟩)
      (F.map Q hQ hrQ ⟨Function.update z k y,hy⟩)≤C k*|x-y|

variable (F : LowerCellCarrierMaps T m K i R) (hR : R∈T.cells) (hF : F.EndpointValues)
variable (C : Fin d→ℝ≥0) (hC : F.CoordinateBounds C)
variable (hi : R.lower i<R.upper i)

def controlledPrismData :
    PrismBoundaryData R i (cellLeftPoint m K i R) (cellRightPoint m K i R)
      (C i*(R.transverseWidth i).toNNReal) (prismTransverseBound R i C) :=
  F.prismBoundaryData hR hF _ _ (F.prism_path_lipschitz hR hi (C i) (hC i))
    (F.prism_transverse_lipschitz hR C hC)

variable {D J : ℝ≥0} (H : ControlledContraction (cellLeftPoint m K i R) D J)

/-- The local controlled extension uses the actual finite lower-cell
boundary and the actual carrier contraction. No extension existence is assumed. -/
def controlledCellExtension : EndpointCellCarrierExtension F hR :=
  F.relativeCellExtension hR hF hi H
    (F.prism_path_lipschitz hR hi (C i) (hC i)) (F.prism_transverse_lipschitz hR C hC)





end LowerCellCarrierMaps
end
end AbelianTargets


