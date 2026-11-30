-- Prove2me | Theorems.hex_e5.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_SheetFormComparison_hessC_congr_95d21ed4b111
-- name    : P2M_GroundTheory_Heights__Heights_SheetFormComparison_hessC_congr_95d21ed4b111
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T15:19:53.718357+00:00
-- url     : https://prove2.me/theorems/e5f5acc1-4bd9-43cb-9bd1-53aac9105311
-- title:
--   P2 M Ground Theory Heights  Heights Sheet Form Comparison hess C congr 95d21ed4b111: P2 M Ground Theory Heights  Heights Sheet Form Comparison hess C congr 95d21ed4b111
-- statement:
--   The P2 M Ground Theory Heights  Heights Sheet Form Comparison hess C congr 95d21ed4b111 construction uses the P2 M Ground Theory Heights  Heights Sheet Form Comparison hess C congr 95d21ed4b111 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetFormCompare.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetFormCompare.lean#L17-L20

import Mathlib
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_12.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeFormCompare
import Definitions.hex_3d.hex_72.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PlaneIdealTwoOne
import Definitions.hex_5e.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_BergmanProjective
import Definitions.hex_ee.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetFormCompare
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix Filter Topology ReciprocityTheory.AnForm ComplexSets
open scoped ContDiff ComplexOrder
noncomputable section
open GroundTheory.Heights₂.Heights.SheetFormComparison

theorem P2M_GroundTheory_Heights__Heights_SheetFormComparison_hessC_congr_95d21ed4b111 {D : ℕ} {f g : (Fin D → ℂ) → ℝ} {y : Fin D → ℂ} (h : f =ᶠ[𝓝 y] g) :
    hessC f y = hessC g y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SheetFormComparison».«hessC_congr» := P2M_GroundTheory_Heights__Heights_SheetFormComparison_hessC_congr_95d21ed4b111
