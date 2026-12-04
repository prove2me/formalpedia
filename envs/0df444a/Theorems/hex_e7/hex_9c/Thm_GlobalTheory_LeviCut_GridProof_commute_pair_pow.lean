-- Prove2me | Theorems.hex_e7.hex_9c.Thm_GlobalTheory_LeviCut_GridProof_commute_pair_pow
-- name    : GlobalTheory.LeviCut.GridProof.commute_pair_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:22:22.088483+00:00
-- url     : https://prove2.me/theorems/e79cc853-2fae-5971-a7e7-4ff93f944bcc
-- title:
--   Grid Proof: commute pair pow
-- statement:
--   The Grid Proof construction uses the commute pair pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L57-L66

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_ef.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommutatorPowOfCommutatorEqSmul
import Definitions.hex_6c.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridInvarianceOfRankOneTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LeviCut
noncomputable section
open GlobalTheory GlobalTheory.LeviCut GlobalTheory.LeviCut.GridProof
variable {W : Type} [AddCommGroup W] [Module ℚ W]

theorem GlobalTheory.LeviCut.GridProof.commute_pair_pow {A : Type} [Ring A] [Algebra ℚ A] {H X Y : A} {s : ℚ} (hX : H * X - X * H = s • X)
    (hY : H * Y - Y * H = (-s) • Y) (k : ℕ) : Commute H (Y ^ k * X ^ k) := by sorry
