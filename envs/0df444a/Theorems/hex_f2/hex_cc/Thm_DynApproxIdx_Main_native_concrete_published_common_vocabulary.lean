-- Prove2me | Theorems.hex_f2.hex_cc.Thm_DynApproxIdx_Main_native_concrete_published_common_vocabulary
-- name    : DynApproxIdx.Main.native_concrete_published_common_vocabulary
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T03:00:09.354097+00:00
-- url     : https://prove2.me/theorems/f2cc7a64-0329-59e3-9bb9-b36ee37f2bd9
-- title:
--   Both published replacement row lists decode in the final vocabulary
-- statement:
--   Paired patch publication extends the middle vocabulary by a suffix when constructing the new vocabulary. Therefore every old-side packed identifier keeps its spelling in the final vocabulary, and both concrete physical row lists decode to their intended old and new patch words there.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing paired patch publication and vocabulary extension invariants.

import Definitions.hex_c2.hex_46.Def_DynApproxIdx_Main_NativeConcretePublishedCommonVocabulary
import Theorems.hex_44.hex_21.Thm_DynApproxIdx_Main_native_concrete_published_plan_rows
import Theorems.hex_28.hex_1f.Thm_DynApproxIdx_Main_native_concrete_rows_decode_spelling

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeConcretePublishedCommonVocabulary DynApproxIdx.Main.NativeConcretePublishedPlanRows DynApproxIdx.Main.NativeConcretePlanPatchRows DynApproxIdx.Main.NativeConcreteRowsDecodeSpelling DynApproxIdx.Main.NativeExecuteEditLayer DynApproxIdx.Main.NativeFinishEditPatch DynApproxIdx.Main.NativeReplacementTree DynApproxIdx.Main.NativeFaithfulExtend DynBrooks DynApproxIdx.Main.NumericParsePass

theorem native_concrete_published_common_vocabulary : NativeConcretePublishedCommonVocabulary.Spec := by sorry
end DynApproxIdx.Main
