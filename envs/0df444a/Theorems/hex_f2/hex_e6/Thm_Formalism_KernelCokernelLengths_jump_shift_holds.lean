-- Prove2me | Theorems.hex_f2.hex_e6.Thm_Formalism_KernelCokernelLengths_jump_shift_holds
-- name    : Formalism.KernelCokernelLengths.jump_shift_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:29:46.480838+00:00
-- url     : https://prove2.me/theorems/f2e64ca3-9861-47b2-bd5d-d6d21e4a61f7
-- title:
--   Kernel Cokernel Lengths: jump shift holds
-- statement:
--   The Kernel Cokernel Lengths construction uses the jump shift holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/JumpShift.lean#L5-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/JumpShift.lean#L5-L9

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_7d.hex_a5.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_JumpShift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.KernelCokernelLengths

theorem Formalism.KernelCokernelLengths.jump_shift_holds : JumpShift := by sorry
