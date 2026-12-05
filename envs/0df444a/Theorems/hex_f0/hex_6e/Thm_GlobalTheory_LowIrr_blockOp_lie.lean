-- Prove2me | Theorems.hex_f0.hex_6e.Thm_GlobalTheory_LowIrr_blockOp_lie
-- name    : GlobalTheory.LowIrr.blockOp_lie
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T04:45:01.733222+00:00
-- url     : https://prove2.me/theorems/f06eed9c-0dc3-5c81-85aa-c6e4c3da60ff
-- title:
--   Low Irr: block Op lie
-- statement:
--   The Low Irr construction uses the block Op lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L59-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsJointHighest.lean#L59-L72

import Mathlib
import Definitions.hex_b9.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EabIsKCInr
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
import Definitions.hex_84.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsJointHighest
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Formalism.BasicNotions.TH
open GlobalTheory GlobalTheory.LowIrr

theorem GlobalTheory.LowIrr.blockOp_lie (P Q R S : ℕ) (i k l : Fin (R + S)) :
    blockOp P Q R S i i * blockOp P Q R S k l - blockOp P Q R S k l * blockOp P Q R S i i =
      ((if i = k then 1 else 0) - (if i = l then 1 else 0) : ℂ) • blockOp P Q R S k l := by sorry
