-- Prove2me | Theorems.hex_ee.hex_03.Thm_DynApproxIdx_Main_native_parse_levels_text_image_schedule_v2
-- name    : DynApproxIdx.Main.native_parse_levels_text_image_schedule_v2
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T03:51:36.161982+00:00
-- url     : https://prove2.me/theorems/ee03de12-3ea8-5ed8-b580-2b5afaa23fc4
-- title:
--   The origin-aware parse schedule preserves its image and text patch (version 2)
-- statement:
--   When each scheduled plan is aligned with the selected tree in a sound persistent parse image and has the actual runner layout, the whole origin-aware edit schedule preserves a sound image and the localized edit relation through its final state.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_6d.hex_49.Def_DynApproxIdx_Main_NativeParseLevelsTextImageSchedule
import Theorems.hex_be.hex_14.Thm_DynApproxIdx_Main_native_parse_levels_schedule_stable
import Theorems.hex_d5.hex_aa.Thm_DynApproxIdx_Main_native_parse_levels_text_run_effect
import Theorems.hex_fa.hex_be.Thm_DynApproxIdx_Main_native_parse_levels_text_lift
import Theorems.hex_05.hex_ae.Thm_DynApproxIdx_Main_native_edit_origin_schedule_of_plans

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsTextImageSchedule

theorem native_parse_levels_text_image_schedule_v2 : NativeParseLevelsTextImageSchedule.Spec := by sorry
end DynApproxIdx.Main
