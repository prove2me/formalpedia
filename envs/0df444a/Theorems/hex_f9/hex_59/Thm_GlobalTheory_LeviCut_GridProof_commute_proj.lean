-- Prove2me | Theorems.hex_f9.hex_59.Thm_GlobalTheory_LeviCut_GridProof_commute_proj
-- name    : GlobalTheory.LeviCut.GridProof.commute_proj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:03:40.721901+00:00
-- url     : https://prove2.me/theorems/f95986b5-f60d-56bb-ba88-5818d167cef2
-- title:
--   Grid Proof: commute proj
-- statement:
--   The Grid Proof construction uses the commute proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GridInvarianceOfRankOneTwo.lean#L32-L34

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

theorem GlobalTheory.LeviCut.GridProof.commute_proj {A : Type} [Ring A] [Algebra ℚ A] {f X Y : A} (hX : Commute f X) (hY : Commute f Y) (K j : ℕ) :
    Commute f (proj K j X Y) := by sorry
