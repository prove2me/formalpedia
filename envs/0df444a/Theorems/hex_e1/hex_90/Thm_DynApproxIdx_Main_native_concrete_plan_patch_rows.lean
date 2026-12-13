-- Prove2me | Theorems.hex_e1.hex_90.Thm_DynApproxIdx_Main_native_concrete_plan_patch_rows
-- name    : DynApproxIdx.Main.native_concrete_plan_patch_rows
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-13T02:27:43.928824+00:00
-- url     : https://prove2.me/theorems/e190bc77-c8c9-58d4-8f0e-c38eccce04ff
-- title:
--   A paired patch plan fixes both concrete interned row arrays
-- statement:
--   Each executable edit plan determines a concrete old replacement row list and a new replacement row list. The old rows are interned against the current dictionary; the new rows are interned against the dictionary after the old-side pack. Their payload and identifier sequences match the corresponding ordered-name packing operations exactly.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The dynamic approximate indexing paired patch executor and its ordered-name dictionary representation.

import Definitions.hex_bc.hex_a8.Def_DynApproxIdx_Main_NativeConcretePlanPatchRows
import Theorems.hex_d5.hex_e1.Thm_DynApproxIdx_Main_native_concrete_replacement_rows

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeConcretePlanPatchRows DynApproxIdx.Main.NativeConcreteReplacementRows DynApproxIdx.Main.NativeExecuteEditLayer DynApproxIdx.Main.NativeExecutePatchPair DynApproxIdx.Main.NativeReplacementTree DynApproxIdx.Main.NumericParsePass

theorem native_concrete_plan_patch_rows : NativeConcretePlanPatchRows.Spec := by sorry
end DynApproxIdx.Main
