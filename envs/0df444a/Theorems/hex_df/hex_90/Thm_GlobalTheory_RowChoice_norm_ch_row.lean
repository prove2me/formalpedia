-- Prove2me | Theorems.hex_df.hex_90.Thm_GlobalTheory_RowChoice_norm_ch_row
-- name    : GlobalTheory.RowChoice.norm_ch_row
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T10:59:15.809008+00:00
-- url     : https://prove2.me/theorems/df9030e4-8fe7-434f-8374-79e8c3b144df
-- title:
--   Row Choice: norm ch row
-- statement:
--   The Row Choice construction uses the norm ch row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodCharacterUniformlyAwayFromOne.lean#L15-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodCharacterUniformlyAwayFromOne.lean#L15-L20

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_20.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChSingle
import Definitions.hex_47.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodCharacterUniformlyAwayFromOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.FamilyFourier
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RowChoice

theorem GlobalTheory.RowChoice.norm_ch_row {g : ℕ} (n : Fin g → ℤ) (τ : Matrix (Fin g) (Fin g) ℂ) (k : Fin g) :
    ‖ch n (fun j => τ k j)‖ = Real.exp (-(2 * π * ∑ j, (τ k j).im * (n j : ℝ))) := by sorry
