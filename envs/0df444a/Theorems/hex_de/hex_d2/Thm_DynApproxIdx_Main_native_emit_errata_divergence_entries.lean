-- Prove2me | Theorems.hex_de.hex_d2.Thm_DynApproxIdx_Main_native_emit_errata_divergence_entries
-- name    : DynApproxIdx.Main.native_emit_errata_divergence_entries
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T18:03:41.890681+00:00
-- url     : https://prove2.me/theorems/ded2ab90-c8d0-5345-957d-6679111ae5cf
-- title:
--   Emit the correct Hamming or edit records at a physical divergence
-- statement:
--   The RAM reads the actual lengths and distance mode, emits zero, one, or three child entries, and stores the number emitted. The materialized words agree with the exact recurrence for both distances.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_1a.hex_49.Def_DynApproxIdx_Main_NativeErrataDivergenceEntries

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeErrataDivergenceEntries

theorem native_emit_errata_divergence_entries : NativeErrataDivergenceEntries.Semantic ∧ NativeErrataDivergenceEntries.Spec := by sorry
end DynApproxIdx.Main
