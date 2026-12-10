-- Prove2me | Theorems.hex_f9.hex_80.Thm_DynApproxIdx_Main_native_transport_fringe_invocation
-- name    : DynApproxIdx.Main.native_transport_fringe_invocation
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:53:54.374923+00:00
-- url     : https://prove2.me/theorems/f9800e2c-72a7-5a9b-a073-f7091aa047bd
-- title:
--   Transport a fringe invocation through its exact read footprint
-- statement:
--   The serialized job remains ready if both operand registers, its dictionary heap, job records, input descriptor ranges and width plane are preserved, and all required side words match the planned bits.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Composition of physically sampled substring fringes.

import Definitions.hex_78.hex_6c.Def_DynApproxIdx_Main_NativeFringeInvocationFrame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeFringeInvocationFrame

theorem native_transport_fringe_invocation : NativeFringeInvocationFrame.Spec := by sorry
end DynApproxIdx.Main
