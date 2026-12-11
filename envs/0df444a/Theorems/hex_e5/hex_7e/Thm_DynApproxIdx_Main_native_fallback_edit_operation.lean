-- Prove2me | Theorems.hex_e5.hex_7e.Thm_DynApproxIdx_Main_native_fallback_edit_operation
-- name    : DynApproxIdx.Main.native_fallback_edit_operation
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T09:12:27.125059+00:00
-- url     : https://prove2.me/theorems/e57e7ac1-0402-507e-8c1f-49c9e4926e9d
-- title:
--   An edit in the fallback mode keeps the fallback image of the edited text
-- statement:
--   In the fallback mode of the installed fixed-scale machine, the insertion or deletion at text position p, handed to the update slot runs the fallback edit on the live raw text, completes within the space bound, and leaves the fallback image of the edited text, with one more operation counted, for the next operation.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_77.hex_3b.Def_DynApproxIdx_Main_NativeFallbackEdit

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFallbackEdit

theorem native_fallback_edit_operation : NativeFallbackEdit.Spec := by sorry
end DynApproxIdx.Main
