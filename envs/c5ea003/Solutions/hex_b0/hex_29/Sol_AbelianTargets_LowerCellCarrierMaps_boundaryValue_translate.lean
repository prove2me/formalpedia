-- Prove2me | solution 1 for AbelianTargets.LowerCellCarrierMaps.boundaryValue_translate
-- status  : ACCEPTED   (prove)
-- author  : @username
-- created : 2026-10-19T03:54:26.355824+00:00
-- url     : https://prove2.me/submissions/ddd5cd31-6fec-4511-a895-2963c70f7d58

import Definitions.hex_1e.hex_c6.Def_AT260939824_Actions
import Definitions.hex_0a.hex_81.Def_AT260939824_AnisotropicMarkers
import Definitions.hex_da.hex_d9.Def_AT260939824_AtlasBoundaryCarrierMaps
import Definitions.hex_0d.hex_44.Def_AT260939824_AtlasBoundaryTranslation
import Definitions.hex_ef.hex_6b.Def_AT260939824_AtlasBoxes
import Definitions.hex_4b.hex_65.Def_AT260939824_AtlasRankRecursion
import Definitions.hex_ea.hex_d7.Def_AT260939824_CarrierCellRealization
import Definitions.hex_67.hex_58.Def_AT260939824_CarrierGeometry
import Definitions.hex_07.hex_7d.Def_AT260939824_CarrierIntervalInclusion
import Definitions.hex_93.hex_4b.Def_AT260939824_CarrierTranslationGeometry
import Definitions.hex_45.hex_2a.Def_AT260939824_ClopenMarkers
import Definitions.hex_d6.hex_87.Def_AT260939824_CompressedWords
import Definitions.hex_fc.hex_b7.Def_AT260939824_ConeDomainNaturality
import Definitions.hex_b9.hex_85.Def_AT260939824_ContinuousAtlasPatterns
import Definitions.hex_5c.hex_32.Def_AT260939824_ContinuousMarkerBoxes
import Definitions.hex_c3.hex_5d.Def_AT260939824_ControlledCone
import Definitions.hex_6c.hex_2e.Def_AT260939824_CovariantCuts
import Definitions.hex_27.hex_47.Def_AT260939824_DigitPathRealization
import Definitions.hex_ad.hex_43.Def_AT260939824_Dimension
import Definitions.hex_8d.hex_89.Def_AT260939824_FiniteRectangleIntersections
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
import Definitions.hex_3b.hex_3d.Def_AT260939824_ProbabilityPushDirac
import Definitions.hex_33.hex_98.Def_AT260939824_ProbabilityPushGeometry
import Definitions.hex_92.hex_35.Def_AT260939824_RectangularAtlasBoundary
import Definitions.hex_6b.hex_0c.Def_AT260939824_RectangularBoundaryStrata
import Definitions.hex_5c.hex_67.Def_AT260939824_RectangularCells
import Definitions.hex_fb.hex_0f.Def_AT260939824_RectangularCone
import Definitions.hex_f5.hex_43.Def_AT260939824_RectangularTranslation
import Definitions.hex_2a.hex_e0.Def_AT260939824_RegularAnisotropicAtlas
import Definitions.hex_5f.hex_9b.Def_AT260939824_RelativeContractionNaturality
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
import Mathlib.Analysis.Normed.Operator.LinearIsometry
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

-- Preserved source skeleton: AbelianTargets.AtlasBoundaryTranslation
section
namespace AbelianTargets
noncomputable section
variable {d : ℕ} {m K : ℕ} {i : Fin d}





theorem closedBox_subset_translate {Q R : RectangularCell d} (a : Fin d→ℤ)
    (hQR : Q.closedBox⊆R.closedBox) : (Q.translate a).closedBox⊆(R.translate a).closedBox := by
  intro z hz
  have hQ := (Q.mem_closedBox_translateCoordinates a (translateCoordinates (-a) z)).mp
    (by simpa using hz)
  have hR := (R.mem_closedBox_translateCoordinates a (translateCoordinates (-a) z)).mpr (hQR hQ)
  simpa using hR

theorem cellIntervalInclude_translate {Q R : RectangularCell d} (a : Fin d→ℤ)
    (hQR : Q.closedBox⊆R.closedBox) (p : CellIntervalCarrier m K i Q) :
    cellIntervalTranslate i a R (cellIntervalInclude i hQR p)=
      cellIntervalInclude i (closedBox_subset_translate a hQR) (cellIntervalTranslate i a Q p) := by
  apply Subtype.ext
  change Probability.push _ (Probability.push _ p.val)=Probability.push _ (Probability.push _ p.val)
  rw [Probability.push_comp,Probability.push_comp]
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

namespace AbelianTargets
end AbelianTargets
open AbelianTargets
variable {d : ℕ} {m K : ℕ} {i : Fin d}
namespace AbelianTargets.LowerCellCarrierMaps
end AbelianTargets.LowerCellCarrierMaps
open AbelianTargets
open AbelianTargets.LowerCellCarrierMaps
variable {K₀ : Fin d→ℕ} {T : IntegerRectangularTiling d K₀} {R : RectangularCell d}

theorem solution (F : LowerCellCarrierMaps T m K i R) (hR : R∈T.cells)
    (a : Fin d→ℤ) (G : LowerCellCarrierMaps (T.translate a) m K i (R.translate a))
    (hmap : ∀ (Q : RectangularCell d) (hQ : Q∈T.cells) (hr : Q.rank<R.rank)
      (z : CellClosedDomain Q),
      G.map (Q.translate a) (T.cell_translate hQ a)
        (by simpa only [RectangularCell.rank_translate] using hr) (Q.translateClosedPoint a z)=
        cellIntervalTranslate i a Q (F.map Q hQ hr z))
    (z : CellBoundaryDomain R) :
    G.boundaryValue (T.cell_translate hR a) (R.translateBoundaryPoint a z)=
      cellIntervalTranslate i a R (F.boundaryValue hR z) := by
  let Q := T.pointCell z.val
  have hQ : Q∈T.cells := ⟨z.val,rfl⟩
  have hr : Q.rank<R.rank := T.pointCell_rank_lt_cell_boundary hR z.property
  have hQR := T.pointCell_subset_cell hR z.property.1
  have hzQ : z.val∈Q.closedBox := Q.relativeInterior_subset (T.mem_relativeInterior_pointCell z.val)
  have hQ' := T.cell_translate hQ a
  have hr' : (Q.translate a).rank<(R.translate a).rank := by
    simpa only [RectangularCell.rank_translate] using hr
  have hQR' := closedBox_subset_translate a hQR
  have hzQ' : (R.translateBoundaryPoint a z).val∈(Q.translate a).closedBox :=
    (Q.mem_closedBox_translateCoordinates a z.val).mpr hzQ
  rw [G.boundaryValue_eq (T.cell_translate hR a) hQ' hr' hQR' _ hzQ']
  rw [F.boundaryValue_eq hR hQ hr hQR z hzQ]
  rw [cellIntervalInclude_translate]
  congr 1
  exact hmap Q hQ hr ⟨z.val,hzQ⟩
