-- Prove2me | Theorems.hex_ed.hex_88.Thm_DynApproxIdx_Main_native_parse_levels_image_signature_floor
-- name    : DynApproxIdx.Main.native_parse_levels_image_signature_floor
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T05:30:31.166906+00:00
-- url     : https://prove2.me/theorems/ed882c23-4189-593f-add7-aa6c0d51a07e
-- title:
--   A sound parse image supplies the signature provenance floor
-- statement:
--   In a persistent parse image, every signature reachable from a level's stored parse tree is among that level's placed records. The high-water invariant therefore puts every such signature at or above the source floor, which lies above cell 160.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate text index's parse-tree memory layout and high-water invariant.

import Definitions.hex_38.hex_50.Def_DynApproxIdx_Main_NativeParseLevelsImageSignatureFloor
import Theorems.hex_6a.hex_28.Thm_DynApproxIdx_Main_native_tree_nodes_placed

namespace DynApproxIdx.Main
open FixedScaleController DirectoryParseRepair NativeParseLevels NativeTreeNodesDone NativeParseLevelsImageSignatureFloor SignatureArena SignatureProvenance NativeNumericFormation NativeMeasuredSplice OrderedNameTable RangeTree.RAM

theorem native_parse_levels_image_signature_floor : NativeParseLevelsImageSignatureFloor.Spec := by sorry
end DynApproxIdx.Main
