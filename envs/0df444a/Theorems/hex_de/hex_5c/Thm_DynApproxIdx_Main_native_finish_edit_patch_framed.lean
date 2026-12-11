-- Prove2me | Theorems.hex_de.hex_5c.Thm_DynApproxIdx_Main_native_finish_edit_patch_framed
-- name    : DynApproxIdx.Main.native_finish_edit_patch_framed
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-11T11:23:42.53454+00:00
-- url     : https://prove2.me/theorems/de5c010f-9254-5acb-a181-5ed9456d4a6e
-- title:
--   Finishing an edit patch, with the frame of the state before the row commit
-- statement:
--   The finishing step of an edit layer as in the accepted result, where additionally the state on which the row commit runs is related to the input: it agrees with an intermediate state on all cells outside the relay registers, destination buffers and new width cells, and that intermediate state agrees with the input on all protected cells of the side sampling.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_ec.hex_cb.Def_DynApproxIdx_Main_NativeFinishEditPatchFramed

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFinishEditPatchFramed

theorem native_finish_edit_patch_framed : NativeFinishEditPatchFramed.Spec := by sorry
end DynApproxIdx.Main
