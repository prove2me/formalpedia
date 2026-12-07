-- Prove2me | Theorems.hex_e0.hex_d0.Thm_GlobalTheory_ColIns_dropCols_insB
-- name    : GlobalTheory.ColIns.dropCols_insB
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:45.552089+00:00
-- url     : https://prove2.me/theorems/e0d0d25a-1d95-57b3-bd59-b9bbaaef709f
-- title:
--   Col Ins: drop Cols ins B
-- statement:
--   The Col Ins construction uses the drop Cols ins B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DropColsInsB.lean#L30-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DropColsInsB.lean#L30-L39

import Mathlib
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_8f.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DropColsInsB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColIns
open GlobalTheory.StdPairLoc
variable {R : Type} {a b : ℕ}
variable [Zero R]

theorem GlobalTheory.ColIns.dropCols_insB (Y : Matrix (Fin a) (Fin (a + b)) R) (t : Fin a → R) : dropCols (insB Y t) = Y := by sorry
