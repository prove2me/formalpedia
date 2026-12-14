-- Prove2me | Theorems.hex_ea.hex_3e.Thm_DynApproxIdx_Main_native_first_raw_edit_run
-- name    : DynApproxIdx.Main.native_first_raw_edit_run
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-14T14:47:58.624672+00:00
-- url     : https://prove2.me/theorems/ea3eefe0-87d4-5271-8685-35897920e014
-- title:
--   Execution of the first insertion in the bounded raw arena
-- statement:
--   For a valid first insertion into an initialized empty raw image, the fixed program establishes a live raw tree for the singleton text, a vocabulary of length one and a positive dictionary root. Its allocation and execution costs obey the stated per-edit bounds. Input, output and every heap cell outside the setup and edit footprints are preserved.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale word-RAM construction for Sections 3 and 9 and Appendix B.

import Definitions.hex_63.hex_4d.Def_DynApproxIdx_Main_NativeFirstRawEditRun

namespace DynApproxIdx.Main

theorem native_first_raw_edit_run : NativeFirstRawEdit.RunSpec := by sorry

end DynApproxIdx.Main
