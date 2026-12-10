-- Prove2me | Theorems.hex_ed.hex_d4.Thm_DynApproxIdx_Main_native_decode_measured_edit_tree
-- name    : DynApproxIdx.Main.native_decode_measured_edit_tree
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T18:38:03.753588+00:00
-- url     : https://prove2.me/theorems/edd4665f-0c35-5c9b-b40b-3ad66b72894c
-- title:
--   Identify the measured edit tree with its decoded token sequence
-- statement:
--   Relabelling an ordered measured tree by canonical signatures agrees with the token order obtained by decoding its RAM tree representation and establishes alignment of the one-layer edit.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_2c.hex_f3.Def_DynApproxIdx_Main_NativeDecodeEditTree

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeDecodeEditTree

theorem native_decode_measured_edit_tree : NativeDecodeEditTree.Spec := by sorry
end DynApproxIdx.Main
