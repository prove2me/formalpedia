-- Prove2me | Theorems.hex_ef.hex_c1.Thm_GlobalTheory_T_period_existence_cm
-- name    : GlobalTheory.T.period_existence_cm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:09:45.772725+00:00
-- url     : https://prove2.me/theorems/efc15014-5c1e-5c81-b75a-fa061f6a9797
-- title:
--   T: period existence cm
-- statement:
--   The T construction uses the period existence cm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodExistenceCmStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodExistenceCmStatement.lean#L7-L8

import Mathlib
import Definitions.hex_88.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodExistenceCm
import Definitions.hex_6f.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsTransport
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Definitions.hex_ba.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodExistenceCmStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CMVal GlobalTheory.LatVal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.period_existence_cm : GlobalTheory.Published.EllipticMainTheoremCM → PeriodEx := by sorry
