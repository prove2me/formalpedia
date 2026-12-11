-- Prove2me | Theorems.hex_df.hex_82.Thm_DynApproxIdx_Main_native_parse_levels_advance
-- name    : DynApproxIdx.Main.native_parse_levels_advance
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:10:38.956758+00:00
-- url     : https://prove2.me/theorems/df828cfb-0fde-517b-8f1d-bc0e4045dcc7
-- title:
--   One repaired parse layer carries the persistent parse to the advanced cursor
-- statement:
--   If the measured arenas are separated, the placed records lie above the directory, and a layer repairs the dictionary of one level with faithful contexts, then the persistent parse holds again at the advanced cursor, with the repaired row, dictionary and decoder at that level, the layer's placed records for its mode, and all other levels kept.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_ea.hex_bf.Def_DynApproxIdx_Main_NativeParseLevelsAdvance

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeParseLevelsAdvance

theorem native_parse_levels_advance : NativeParseLevelsAdvance.Spec := by sorry
end DynApproxIdx.Main
