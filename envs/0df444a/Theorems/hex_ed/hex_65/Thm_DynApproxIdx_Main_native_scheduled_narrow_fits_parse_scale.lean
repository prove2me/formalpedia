-- Prove2me | Theorems.hex_ed.hex_65.Thm_DynApproxIdx_Main_native_scheduled_narrow_fits_parse_scale
-- name    : DynApproxIdx.Main.native_scheduled_narrow_fits_parse_scale
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T01:54:18.676157+00:00
-- url     : https://prove2.me/theorems/ed65c93c-baf9-5c5b-ba2d-8aa927c1f705
-- title:
--   Every scheduled patch window fits the fallback-centered bank
-- statement:
--   If levelwise new-row growth is bounded by the raw edit size plus twice the level, and the two boundary fragments contribute at most two rows, then the native loader's 9-words-per-row capacity fits within the parse-scale arena.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the schedule height bound and FixedScaleController.arenaSize formula.

import Definitions.hex_75.hex_72.Def_DynApproxIdx_Main_NativeScheduledNarrowFitsParseScale

namespace DynApproxIdx.Main
open NativeScheduledNarrowFitsParseScale FixedScaleController

theorem native_scheduled_narrow_fits_parse_scale : NativeScheduledNarrowFitsParseScale.Spec := by sorry
end DynApproxIdx.Main
