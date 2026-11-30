-- Prove2me | solution 1 for AbelianTargets.SkeletonCarrierMaps.projectedMap_translate_of_cell_maps
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-10-19T04:01:38.745967+00:00
-- url     : https://prove2.me/submissions/43cd7341-0148-418a-9e59-766337a0fd0b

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
import Definitions.hex_e5.hex_48.Def_AT260939824_CarrierSupportProjection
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
import Definitions.hex_8d.hex_89.Def_AT260939824_FiniteRectangleIntersections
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
import Theorems.hex_8a.hex_a4.Thm_AbelianTargets_SupportTorsionData_carrierProjection_push_same
import Theorems.hex_00.hex_a0.Thm_AbelianTargets_SupportTorsionData_carrierProjection_translate

set_option autoImplicit false

-- Preserved source skeleton: AbelianTargets.CarrierProjectionNaturality
section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace AbelianTargets
noncomputable section
attribute [local instance] Classical.propDecidable

namespace IntervalCarriers













end IntervalCarriers

namespace SupportTorsionData
open IntervalCarriers
variable {W : Type*} [Fintype W] {H : SimpleGraph W} (D : SupportTorsionData H)





theorem carrierProjection_intervalInclusion {K : ℕ} {A B C E : ℤ}
    (hAC : A ≤ C) (hEB : E ≤ B) (p : Realization (2*D.power+1) K C E) :
    D.carrierProjection K A B (intervalInclusion hAC hEB p)=D.carrierProjection K C E p :=
  D.carrierProjection_push_same (intervalVertexInclusion hAC hEB) (fun _ => rfl)
    (carrierCells_mono hAC hEB) (intervalInclusion hAC hEB) (fun _ => rfl) p





end SupportTorsionData
end
end AbelianTargets

end

-- Preserved source skeleton: AbelianTargets.ProjectedAtlasMaps
section
/-! Actual global support maps from compatible carrier maps on a rectangular atlas. -/
namespace AbelianTargets
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace RectangularCell

end RectangularCell

namespace SkeletonCarrierMaps
variable {d:ℕ} {K₀:Fin d→ℕ} {T:IntegerRectangularTiling d K₀}
variable {W:Type*} [Fintype W] {H:SimpleGraph W} (D:SupportTorsionData H)
variable {K:ℕ} {i:Fin d} (F:SkeletonCarrierMaps T (2*D.power+1) K i (d+1))



theorem cellProjection_include {P Q:RectangularCell d} (hsub:P.closedBox⊆Q.closedBox)
    (p:CellIntervalCarrier (2*D.power+1) K i P) :
    D.carrierProjection K (Q.lower i) (Q.upper i) (cellIntervalInclude i hsub p)=
      D.carrierProjection K (P.lower i) (P.upper i) p :=
  D.carrierProjection_intervalInclusion
    ((RectangularCell.closedBox_subset_iff P Q).mp hsub i).1
    ((RectangularCell.closedBox_subset_iff P Q).mp hsub i).2 p

theorem projectedMap_eq_cell (R:RectangularCell d) (hR:R∈T.cells)
    (z:RealCoordinates d) (hz:z∈R.closedBox) :
    F.projectedMap D z=D.carrierProjection K (R.lower i) (R.upper i)
      (F.map R hR R.rank_lt_succ_dimension ⟨z,hz⟩) := by
  let P := T.pointCell z
  have hP : P∈T.cells := ⟨z,rfl⟩
  have hsub : P.closedBox⊆R.closedBox := T.pointCell_subset_cell hR hz
  let zP : CellClosedDomain P :=
    ⟨z,P.relativeInterior_subset (T.mem_relativeInterior_pointCell z)⟩
  change D.carrierProjection K (P.lower i) (P.upper i)
    (F.map P hP P.rank_lt_succ_dimension zP)=_
  rw [←cellProjection_include D hsub (F.map P hP P.rank_lt_succ_dimension zP),
    F.compatible P R hP hR P.rank_lt_succ_dimension R.rank_lt_succ_dimension hsub zP]









end SkeletonCarrierMaps
end
end AbelianTargets

end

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

theorem solution
    (G:SkeletonCarrierMaps U (2*D.power+1) K i (d+1)) (a:Fin d→ℤ)
    (hcell:∀R:RectangularCell d,R∈T.cells→R.translate a∈U.cells)
    (hmap:∀(R:RectangularCell d)(hR:R∈T.cells)(z:CellClosedDomain R),
      G.map (R.translate a) (hcell R hR) (R.translate a).rank_lt_succ_dimension
        (R.translateClosedPoint a z)=
          IntervalCarriers.realizationTranslation (a i)
            (F.map R hR R.rank_lt_succ_dimension z)) (z:RealCoordinates d) :
    G.projectedMap D (translateCoordinates a z)=
      SupportPair.paritySwap H (a i) (F.projectedMap D z) := by
  let R := T.pointCell z
  have hR : R∈T.cells := ⟨z,rfl⟩
  have hz : z∈R.closedBox := R.relativeInterior_subset (T.mem_relativeInterior_pointCell z)
  have hza : translateCoordinates a z∈(R.translate a).closedBox :=
    (R.mem_closedBox_translateCoordinates a z).mpr hz
  rw [G.projectedMap_eq_cell D (R.translate a) (hcell R hR) _ hza]
  have htrans := hmap R hR ⟨z,hz⟩
  change G.map (R.translate a) (hcell R hR) (R.translate a).rank_lt_succ_dimension
    ⟨translateCoordinates a z,hza⟩=IntervalCarriers.realizationTranslation (a i)
      (F.map R hR R.rank_lt_succ_dimension ⟨z,hz⟩) at htrans
  rw [htrans]
  change D.carrierProjection K (R.lower i+a i) (R.upper i+a i)
      (IntervalCarriers.realizationTranslation (a i) (F.map R hR R.rank_lt_succ_dimension ⟨z,hz⟩))=_
  rw [D.carrierProjection_translate,←F.projectedMap_eq_cell D R hR z hz]
