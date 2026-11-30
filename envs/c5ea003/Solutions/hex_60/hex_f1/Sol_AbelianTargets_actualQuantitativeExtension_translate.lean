-- Prove2me | solution 1 for AbelianTargets.actualQuantitativeExtension_translate
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-10-19T04:01:36.565695+00:00
-- url     : https://prove2.me/submissions/9881e586-c5ec-4e3f-8f66-804a68cf14ca

import Definitions.hex_1e.hex_c6.Def_AT260939824_Actions
import Definitions.hex_0a.hex_81.Def_AT260939824_AnisotropicMarkers
import Definitions.hex_da.hex_d9.Def_AT260939824_AtlasBoundaryCarrierMaps
import Definitions.hex_0d.hex_44.Def_AT260939824_AtlasBoundaryTranslation
import Definitions.hex_33.hex_70.Def_AT260939824_AtlasBoundaryTransverseBounds
import Definitions.hex_ef.hex_6b.Def_AT260939824_AtlasBoxes
import Definitions.hex_b1.hex_17.Def_AT260939824_AtlasCarrierEndpoints
import Definitions.hex_c8.hex_a7.Def_AT260939824_AtlasControlledCellExtension
import Definitions.hex_32.hex_b6.Def_AT260939824_AtlasEndpointRecursion
import Definitions.hex_11.hex_02.Def_AT260939824_AtlasQuantitativeRecursion
import Definitions.hex_d0.hex_8d.Def_AT260939824_AtlasRankCovariance
import Definitions.hex_4b.hex_65.Def_AT260939824_AtlasRankRecursion
import Definitions.hex_b1.hex_29.Def_AT260939824_AtlasRelativeCellExtension
import Definitions.hex_ec.hex_c1.Def_AT260939824_BottomEdgeSplice
import Definitions.hex_ea.hex_d7.Def_AT260939824_CarrierCellRealization
import Definitions.hex_d8.hex_8c.Def_AT260939824_CarrierFanMoves
import Definitions.hex_67.hex_58.Def_AT260939824_CarrierGeometry
import Definitions.hex_07.hex_7d.Def_AT260939824_CarrierIntervalInclusion
import Definitions.hex_4d.hex_6d.Def_AT260939824_CarrierProjectionGluing
import Definitions.hex_b3.hex_4e.Def_AT260939824_CarrierProjectionNaturality
import Definitions.hex_41.hex_eb.Def_AT260939824_CarrierTranslationEquiv
import Definitions.hex_93.hex_4b.Def_AT260939824_CarrierTranslationGeometry
import Definitions.hex_45.hex_2a.Def_AT260939824_ClopenMarkers
import Definitions.hex_d6.hex_87.Def_AT260939824_CompressedWords
import Definitions.hex_fc.hex_b7.Def_AT260939824_ConeDomainNaturality
import Definitions.hex_b9.hex_85.Def_AT260939824_ContinuousAtlasPatterns
import Definitions.hex_5c.hex_32.Def_AT260939824_ContinuousMarkerBoxes
import Definitions.hex_c3.hex_5d.Def_AT260939824_ControlledCone
import Definitions.hex_6c.hex_2e.Def_AT260939824_CovariantCuts
import Definitions.hex_99.hex_c5.Def_AT260939824_DeterministicQuantitativeAtlas
import Definitions.hex_27.hex_47.Def_AT260939824_DigitPathRealization
import Definitions.hex_ad.hex_43.Def_AT260939824_Dimension
import Definitions.hex_64.hex_4b.Def_AT260939824_DoubleCoverLifts
import Definitions.hex_07.hex_19.Def_AT260939824_EndpointCorrection
import Definitions.hex_bf.hex_36.Def_AT260939824_FixedSlotInterpolation
import Definitions.hex_a8.hex_71.Def_AT260939824_IntegerGridIntervals
import Definitions.hex_60.hex_dd.Def_AT260939824_IntegerPrismChart
import Definitions.hex_36.hex_79.Def_AT260939824_IntegerPrismFilling
import Definitions.hex_64.hex_5d.Def_AT260939824_IntegerPrismTranslation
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
import Definitions.hex_0a.hex_70.Def_AT260939824_ProbabilityParameters
import Definitions.hex_3b.hex_3d.Def_AT260939824_ProbabilityPushDirac
import Definitions.hex_41.hex_a3.Def_AT260939824_RectangleHalfGluing
import Definitions.hex_92.hex_35.Def_AT260939824_RectangularAtlasBoundary
import Definitions.hex_6b.hex_0c.Def_AT260939824_RectangularBoundaryStrata
import Definitions.hex_5c.hex_67.Def_AT260939824_RectangularCells
import Definitions.hex_fb.hex_0f.Def_AT260939824_RectangularCone
import Definitions.hex_f5.hex_43.Def_AT260939824_RectangularTranslation
import Definitions.hex_6b.hex_76.Def_AT260939824_ReducedWalks
import Definitions.hex_2a.hex_e0.Def_AT260939824_RegularAnisotropicAtlas
import Definitions.hex_5f.hex_9b.Def_AT260939824_RelativeContractionNaturality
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
import Mathlib.Analysis.Normed.Operator.LinearIsometry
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
import Mathlib.Tactic.GCongr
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
import Theorems.hex_b0.hex_29.Thm_AbelianTargets_LowerCellCarrierMaps_boundaryValue_translate
import Theorems.hex_d9.hex_00.Thm_AbelianTargets_PrismBoundaryData_fill_translate_of_maps

set_option autoImplicit false

-- Preserved source skeleton: AbelianTargets.AtlasBoundaryTranslation
section
namespace AbelianTargets
noncomputable section
variable {d : ℕ} {m K : ℕ} {i : Fin d}









theorem cellLeftPoint_translate (i : Fin d) (a : Fin d→ℤ) (R : RectangularCell d) :
    cellIntervalTranslate i a R (cellLeftPoint m K i R)=cellLeftPoint m K i (R.translate a) := by
  apply Subtype.ext
  change Probability.push _ (Probability.dirac _)=Probability.dirac _
  rw [Probability.push_dirac]
  rfl

theorem cellRightPoint_translate (i : Fin d) (a : Fin d→ℤ) (R : RectangularCell d) :
    cellIntervalTranslate i a R (cellRightPoint m K i R)=cellRightPoint m K i (R.translate a) := by
  apply Subtype.ext
  change Probability.push _ (Probability.dirac _)=Probability.dirac _
  rw [Probability.push_dirac]
  rfl

namespace IntegerRectangularTiling
variable {K₀ : Fin d→ℕ} (T : IntegerRectangularTiling d K₀)



end IntegerRectangularTiling

namespace LowerCellCarrierMaps
variable {K₀ : Fin d→ℕ} {T : IntegerRectangularTiling d K₀} {R : RectangularCell d}



end LowerCellCarrierMaps
end
end AbelianTargets

end

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace AbelianTargets
end AbelianTargets
open AbelianTargets
open scoped NNReal unitInterval
variable {d : ℕ} {K₀ : Fin d→ℕ} {T : IntegerRectangularTiling d K₀}
variable {m K n : ℕ} {i : Fin d} {C C' : Fin d→ℝ≥0} {D J : ℝ≥0}

theorem solution
    (F : QuantitativeEndpointSkeletonCarrierMaps T m K i n C) (a : Fin d→ℤ)
    (G : QuantitativeEndpointSkeletonCarrierMaps (T.translate a) m K i n C')
    (H : ∀R,R∈T.cells → R.lower i<R.upper i → ControlledContraction (cellLeftPoint m K i R) D J)
    (H' : ∀R,R∈(T.translate a).cells → R.lower i<R.upper i → ControlledContraction (cellLeftPoint m K i R) D J)
    (hold : SkeletonCarrierMaps.TranslationCovariant F.toSkeletonCarrierMaps G.toSkeletonCarrierMaps a
      (fun R hR=>T.cell_translate hR a))
    (hH : ∀ (R : RectangularCell d) (hR : R∈T.cells) (hi : R.lower i<R.upper i)
      (p : CellIntervalCarrier m K i R) (t : I),
      (H' (R.translate a) (T.cell_translate hR a) (by simpa [RectangularCell.translate] using hi)).map
        (cellIntervalTranslate i a R p,t)=cellIntervalTranslate i a R ((H R hR hi).map (p,t)))
    (R : RectangularCell d) (hR : R∈T.cells) (he : R.rank=n) (z : CellClosedDomain R) :
    (actualQuantitativeExtension G H' (R.translate a) (T.cell_translate hR a)
      (by simpa only [RectangularCell.rank_translate] using he)).map (R.translateClosedPoint a z)=
      cellIntervalTranslate i a R ((actualQuantitativeExtension F H R hR he).map z) := by
  have he' : (R.translate a).rank=n := by simpa only [RectangularCell.rank_translate] using he
  by_cases hi : R.lower i<R.upper i
  · have hi' : (R.translate a).lower i<(R.translate a).upper i := by simpa [RectangularCell.translate] using hi
    simp only [actualQuantitativeExtension,dif_pos hi,dif_pos hi']
    let LF := F.toSkeletonCarrierMaps.lowerFamily R he
    let LG := G.toSkeletonCarrierMaps.lowerFamily (R.translate a) he'
    let PF := LF.controlledPrismData hR (F.toEndpointSkeletonCarrierMaps.lowerFamily_endpoints R he)
      C (F.lowerFamily_update_bounds R he) hi
    let PG := LG.controlledPrismData (T.cell_translate hR a)
      (G.toEndpointSkeletonCarrierMaps.lowerFamily_endpoints (R.translate a) he')
      C' (G.lowerFamily_update_bounds (R.translate a) he') hi'
    exact PF.fill_translate_of_maps (H R hR hi) a
      (IntervalCarriers.realizationTranslationEquiv (a i)) PG
      (H' (R.translate a) (T.cell_translate hR a) hi')
      (cellLeftPoint_translate i a R) (cellRightPoint_translate i a R)
      (hH R hR hi)
      (LF.boundaryValue_translate hR a LG (by
        intro Q hQ hrQ zQ
        exact hold Q hQ (by omega) zQ)) hi z
  · have hi' : ¬(R.translate a).lower i<(R.translate a).upper i := by simpa [RectangularCell.translate] using hi
    simp only [actualQuantitativeExtension,dif_neg hi,dif_neg hi']
    exact (cellLeftPoint_translate i a R).symm
