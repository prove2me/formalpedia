-- Prove2me | Theorems.hex_e2.hex_a7.Thm_DynApproxIdx_Main_native_paired_window_charge_envelope
-- name    : DynApproxIdx.Main.native_paired_window_charge_envelope
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-12T23:14:47.95809+00:00
-- url     : https://prove2.me/theorems/e2a73288-d44f-5f11-b965-401dcc28758b
-- title:
--   Both per-level patch charges fit a hierarchy-wide envelope
-- statement:
--   If the original table count plus both patch-window sizes is bounded uniformly by M, and each scheduled side grows by at most two tokens per level, then the total old-side and post-publication new-side name charge over H levels is at most the batch charge at M times H times the combined initial edit length and four H plus four.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Combines the accepted old-publication count and charge lemmas, the ready-window size lemma, and the per-level patch schedule bounds.

import Definitions.hex_4d.hex_ce.Def_DynApproxIdx_Main_NativePairedWindowChargeEnvelope
import Theorems.hex_42.hex_64.Thm_DynApproxIdx_Main_native_published_old_charge
import Theorems.hex_ce.hex_ee.Thm_DynApproxIdx_Main_native_ready_window_size

namespace DynApproxIdx.Main
open OrderedNameTable NumericParsePass NativeExecutePatchPair NativeRunBoundaries NativeNumericBatch NativePublishedOldCharge NativeReadyWindowSize NativePairedWindowChargeEnvelope

theorem native_paired_window_charge_envelope : NativePairedWindowChargeEnvelope.Spec := by sorry
end DynApproxIdx.Main
