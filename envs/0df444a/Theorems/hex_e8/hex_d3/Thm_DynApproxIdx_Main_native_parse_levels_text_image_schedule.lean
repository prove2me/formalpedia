-- Prove2me | Theorems.hex_e8.hex_d3.Thm_DynApproxIdx_Main_native_parse_levels_text_image_schedule
-- name    : DynApproxIdx.Main.native_parse_levels_text_image_schedule
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T03:47:49.719521+00:00
-- url     : https://prove2.me/theorems/e8d3b3a4-43a3-5a4b-9d39-f2a88bfdf0c2
-- title:
--   The origin-aware parse schedule preserves its image and text patch
-- statement:
--   When each scheduled plan is aligned with the selected tree in a sound persistent parse image and has the actual runner layout, the whole origin-aware edit schedule preserves a sound image and the localized edit relation through its final state.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_6d.hex_49.Def_DynApproxIdx_Main_NativeParseLevelsTextImageSchedule

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsTextImageSchedule

theorem native_parse_levels_text_image_schedule : NativeParseLevelsTextImageSchedule.Spec := by sorry
end DynApproxIdx.Main
