-- Prove2me | Theorems.hex_e8.hex_56.Thm_P2M_GroundTheory_Heights__Heights_SheetFormComparison_contDiff_mulVec_insertNth_104872a8d935
-- name    : P2M_GroundTheory_Heights__Heights_SheetFormComparison_contDiff_mulVec_insertNth_104872a8d935
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:35:23.041129+00:00
-- url     : https://prove2.me/theorems/e856049d-152d-54f4-b7ab-f4700f5de3c5
-- title:
--   P2 M Ground Theory Heights  Heights Sheet Form Comparison cont Diff mul Vec insert Nth 104872a8d935: P2 M Ground Theory Heights  Heights Sheet Form Comparison cont Diff mul Vec insert Nth 104872a8d935
-- statement:
--   The P2 M Ground Theory Heights  Heights Sheet Form Comparison cont Diff mul Vec insert Nth 104872a8d935 construction uses the P2 M Ground Theory Heights  Heights Sheet Form Comparison cont Diff mul Vec insert Nth 104872a8d935 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetFormCompare.lean#L92-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ComplexAnalyticSets/PSheetFormCompare.lean#L92-L103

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

theorem P2M_GroundTheory_Heights__Heights_SheetFormComparison_contDiff_mulVec_insertNth_104872a8d935 {N : ℕ} (T : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ) (i : Fin (N + 1)) :
    ContDiff ℝ ∞ (fun z : Fin N → ℂ => T *ᵥ (Fin.insertNth i (1 : ℂ) z : Fin (N + 1) → ℂ)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SheetFormComparison».«contDiff_mulVec_insertNth» := P2M_GroundTheory_Heights__Heights_SheetFormComparison_contDiff_mulVec_insertNth_104872a8d935
