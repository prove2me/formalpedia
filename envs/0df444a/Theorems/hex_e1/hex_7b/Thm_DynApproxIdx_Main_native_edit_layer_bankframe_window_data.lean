-- Prove2me | Theorems.hex_e1.hex_7b.Thm_DynApproxIdx_Main_native_edit_layer_bankframe_window_data
-- name    : DynApproxIdx.Main.native_edit_layer_bankframe_window_data
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T18:54:07.772661+00:00
-- url     : https://prove2.me/theorems/e17ba05c-d604-5afa-933f-502a8919fde8
-- title:
--   Patch-bank selection preserves the edit window controls
-- statement:
--   The bank-selection stage changes only the two patch-window limits and preserves the remaining memory outside the low scratch region. When the directory begins at the permanent region, all cells encoding the current edit windows and the five-word pass row are preserved. Thus the controller window-data predicate transfers across bank selection.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, fixed-scale approximate indexing; memory framing of the edit-layer bank selector.

import Definitions.hex_9b.hex_d9.Def_DynApproxIdx_Main_NativeEditLayerBankFrameWindowData

theorem DynApproxIdx.Main.native_edit_layer_bankframe_window_data : DynApproxIdx.Main.NativeEditLayerBankFrameWindowData.Spec := by sorry
