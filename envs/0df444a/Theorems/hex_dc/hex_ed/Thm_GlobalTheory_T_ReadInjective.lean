-- Prove2me | Theorems.hex_dc.hex_ed.Thm_GlobalTheory_T_ReadInjective
-- name    : GlobalTheory.T.ReadInjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T11:27:14.90722+00:00
-- url     : https://prove2.me/theorems/dcedfaff-14ed-552f-a3ca-ceb25e76c6c6
-- title:
--   T: Read Injective
-- statement:
--   The T construction uses the Read Injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReadInjectiveStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ReadInjectiveStatement.lean#L9-L10

import Mathlib
import Definitions.hex_fc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadInjective
import Definitions.hex_ab.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvOfRoot
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_ea.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadInjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.BigOn.Exp
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ReadInjective : GlobalTheory.BigOn.Exp.ReadInj := by sorry
