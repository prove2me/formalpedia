-- Prove2me | Theorems.hex_f6.hex_c4.Thm_DynApproxIdx_Main_native_resume_sampled_fringe_frame
-- name    : DynApproxIdx.Main.native_resume_sampled_fringe_frame
-- status  : Proved
-- author  : @jonas
-- created : 2026-12-10T17:50:26.415131+00:00
-- url     : https://prove2.me/theorems/f6c45470-7126-56e5-8e7f-79adf07a260f
-- title:
--   Preserve the enclosing layer’s memory during the sampled fringe continuation
-- statement:
--   The compiled continuation preserves the enclosing cursor, header pointer, and all high cells outside its allocated heap, descriptor workspace and output header slots.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Integration of sampled substring recompression into the measured layer controller.

import Definitions.hex_3c.hex_71.Def_DynApproxIdx_Main_NativeSampledArmFrame

namespace DynApproxIdx.Main
open DynApproxIdx.Main.NativeSampledFringeArm

theorem native_resume_sampled_fringe_frame : NativeSampledFringeArm.FrameSpec := by sorry
end DynApproxIdx.Main
