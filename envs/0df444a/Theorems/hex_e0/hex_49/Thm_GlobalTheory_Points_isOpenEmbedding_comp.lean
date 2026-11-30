-- Prove2me | Theorems.hex_e0.hex_49.Thm_GlobalTheory_Points_isOpenEmbedding_comp
-- name    : GlobalTheory.Points.isOpenEmbedding_comp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:08:53.358617+00:00
-- url     : https://prove2.me/theorems/e0492bc8-9eb9-51cf-9487-483f09f793ae
-- title:
--   Points: is Open Embedding comp
-- statement:
--   The Points construction uses the is Open Embedding comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L320-L339
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/ThetaMetrics/MemRangeCompIffOfIsClosedImmersion.lean#L320-L339

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_6e.hex_2d.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_LiftChartIdeal
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {C : Type} [CommRing C] {X Y Z : Scheme.{0}}
variable [TopologicalSpace C]

theorem GlobalTheory.Points.isOpenEmbedding_comp (j : X ⟶ Y) [IsOpenImmersion j] :
    IsOpenEmbedding fun x : Sp C ⟶ X => x ≫ j := by sorry
