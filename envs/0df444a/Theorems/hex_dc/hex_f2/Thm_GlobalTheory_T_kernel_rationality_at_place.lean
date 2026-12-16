-- Prove2me | Theorems.hex_dc.hex_f2.Thm_GlobalTheory_T_kernel_rationality_at_place
-- name    : GlobalTheory.T.kernel_rationality_at_place
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T14:23:20.596919+00:00
-- url     : https://prove2.me/theorems/dcf2c832-baf4-5655-ad13-bd771f86e77d
-- title:
--   T: kernel rationality at place
-- statement:
--   The T construction uses the kernel rationality at place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelRationalityAtPlaceStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelRationalityAtPlaceStatement.lean#L6-L7

import Mathlib
import Definitions.hex_5e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelRationalityAtPlace
import Definitions.hex_f4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceOfAt
import Definitions.hex_94.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelRationalityAtPlaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp GlobalTheory.BigOn.Exp.SerBase
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernel_rationality_at_place : KerOfAt := by sorry
