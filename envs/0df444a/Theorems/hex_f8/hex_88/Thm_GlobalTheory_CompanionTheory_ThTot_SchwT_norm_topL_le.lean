-- Prove2me | Theorems.hex_f8.hex_88.Thm_GlobalTheory_CompanionTheory_ThTot_SchwT_norm_topL_le
-- name    : GlobalTheory.CompanionTheory.ThTot.SchwT.norm_topL_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T16:19:39.826452+00:00
-- url     : https://prove2.me/theorems/f888c423-d96a-5f38-ac54-e0fcef8ed336
-- title:
--   Schw T: norm top L le
-- statement:
--   The Schw T construction uses the norm top L le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzTensorDensity.lean#L113-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SchwartzTensorDensity.lean#L113-L116

import Mathlib
import Definitions.hex_c7.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FockTranslateSchwartzMajorant
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzTensorDensity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.CompanionTheory.ThTot
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThTot GlobalTheory.CompanionTheory.ThTot.SchwT
variable {T : Type*} [Fintype T] {r s p : ℕ}

theorem GlobalTheory.CompanionTheory.ThTot.SchwT.norm_topL_le : ‖topL T r s p‖ ≤ 1 := by sorry
