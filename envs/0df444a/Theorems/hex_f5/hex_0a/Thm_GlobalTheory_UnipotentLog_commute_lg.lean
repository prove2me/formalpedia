-- Prove2me | Theorems.hex_f5.hex_0a.Thm_GlobalTheory_UnipotentLog_commute_lg
-- name    : GlobalTheory.UnipotentLog.commute_lg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:50:49.074936+00:00
-- url     : https://prove2.me/theorems/f50ab2f6-499e-40a2-ba5a-c7708574fa66
-- title:
--   Unipotent Log: commute lg
-- statement:
--   The Unipotent Log construction uses the commute lg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentPolynomialInLog.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentPolynomialInLog.lean#L11-L15

import Mathlib
import Definitions.hex_22.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpInjectiveCommutingStatement
import Definitions.hex_bc.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentExpLogSeriesStatement
import Definitions.hex_ce.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilpotentMatrixPowDimEqZeroStatement
import Definitions.hex_d0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentPolynomialInLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.UnipotentLog

theorem GlobalTheory.UnipotentLog.commute_lg {d : ℕ} {X Y : Matrix (Fin d) (Fin d) ℂ} (h : Commute X Y) :
    Commute (lg d X) (lg d Y) := by sorry
