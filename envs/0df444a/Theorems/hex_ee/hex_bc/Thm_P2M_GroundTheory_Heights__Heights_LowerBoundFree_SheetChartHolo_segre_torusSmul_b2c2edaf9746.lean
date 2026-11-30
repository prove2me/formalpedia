-- Prove2me | Theorems.hex_ee.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_segre_torusSmul_b2c2edaf9746
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_segre_torusSmul_b2c2edaf9746
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:51:29.552221+00:00
-- url     : https://prove2.me/theorems/eebc6071-c3a8-5ce4-aca3-c4c293225594
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo segre torus Smul b2c2edaf9746: P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo segre torus Smul b2c2edaf9746
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo segre torus Smul b2c2edaf9746 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Sheet Chart Holo segre torus Smul b2c2edaf9746 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PSheetChartHolo.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PSheetChartHolo.lean#L20-L23

import Mathlib
import Definitions.hex_ab.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsSheetChartHolo
import Definitions.hex_24.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PSheetChartHolo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.Regular (RegChartData)
open ReciprocityTheory.AnForm.A (coordDiv)
open ReciprocityTheory.AnForm.M (IsCompatChart)
open GroundTheory.Heights₂.Heights.LowerBoundFree.SheetChartHolo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
omit [∀ k, Fintype (ι k)]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_segre_torusSmul_b2c2edaf9746 (c : K → ℂ) (z : (Σ k, ι k) → ℂ) :
    segre (torusSmul c z) = (∏ k, c k) • segre z := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«SheetChartHolo».«segre_torusSmul» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_SheetChartHolo_segre_torusSmul_b2c2edaf9746
