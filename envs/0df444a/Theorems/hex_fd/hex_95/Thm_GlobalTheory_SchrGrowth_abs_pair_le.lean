-- Prove2me | Theorems.hex_fd.hex_95.Thm_GlobalTheory_SchrGrowth_abs_pair_le
-- name    : GlobalTheory.SchrGrowth.abs_pair_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:58:15.918244+00:00
-- url     : https://prove2.me/theorems/fd956794-a498-566f-8477-9710d5f0f4a2
-- title:
--   Schr Growth: abs pair le
-- statement:
--   The Schr Growth construction uses the abs pair le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerTranslationSeminormBound.lean#L50-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerTranslationSeminormBound.lean#L50-L53

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerTranslationSeminormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SchrGrowth
open GlobalTheory.ArchUniq
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V]

theorem GlobalTheory.SchrGrowth.abs_pair_le {P : V → V → ℝ} (h : IsPairing P) (x y : V) :
    |P x y| ≤ ‖pairCLM h‖ * ‖x‖ * ‖y‖ := by sorry
