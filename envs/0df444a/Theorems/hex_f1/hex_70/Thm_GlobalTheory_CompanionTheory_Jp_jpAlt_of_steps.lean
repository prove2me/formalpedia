-- Prove2me | Theorems.hex_f1.hex_70.Thm_GlobalTheory_CompanionTheory_Jp_jpAlt_of_steps
-- name    : GlobalTheory.CompanionTheory.Jp.jpAlt_of_steps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T14:54:05.873503+00:00
-- url     : https://prove2.me/theorems/f1705b0f-72c9-594f-bcce-ac11f9731fd5
-- title:
--   Jp: jp Alt of steps
-- statement:
--   The Jp construction uses the jp Alt of steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L328-L369
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlternativeLocalComputationOfComponents.lean#L328-L369

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e8.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlternativeLocalComputationOfComponents
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp
open AltPf

theorem GlobalTheory.CompanionTheory.Jp.jpAlt_of_steps : JpIw → JpHgt → JpUnif → JpCmp → JpPos → JpCondition := by sorry
