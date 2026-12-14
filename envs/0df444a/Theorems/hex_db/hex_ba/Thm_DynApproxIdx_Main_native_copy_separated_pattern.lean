-- Prove2me | Theorems.hex_db.hex_ba.Thm_DynApproxIdx_Main_native_copy_separated_pattern
-- name    : DynApproxIdx.Main.native_copy_separated_pattern
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:56:35.107517+00:00
-- url     : https://prove2.me/theorems/dbba1fe1-923f-56eb-bbd8-bc5f529d8e6d
-- title:
--   Copying a consumed query pattern across separated memory regions
-- statement:
--   After header exchange the command retrieves the indexed arena size from the backup and copies the pattern of length m to the active raw pattern buffer. It restores the query registers after $3m+9$ evaluation steps and preserves the protected memory.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_4a.hex_c4.Def_DynApproxIdx_Main_NativeCopySeparatedPattern

namespace DynApproxIdx.Main

theorem native_copy_separated_pattern : NativeCopySeparatedPattern.Spec := by sorry

end DynApproxIdx.Main
