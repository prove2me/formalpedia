-- Prove2me | Theorems.hex_fd.hex_64.Thm_GlobalTheory_nuD_card_eq_sum_nuRow
-- name    : GlobalTheory.nuD_card_eq_sum_nuRow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:20:20.218775+00:00
-- url     : https://prove2.me/theorems/fd64c94c-2992-5de6-9ba6-a0d60ba22e8a
-- title:
--   Global Theory: nu D card eq sum nu Row
-- statement:
--   The Global Theory construction uses the nu D card eq sum nu Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/YoungDiagramCardEqSumRowLenRange.lean#L23-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/YoungDiagramCardEqSumRowLenRange.lean#L23-L27

import Mathlib
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_09.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_YoungDiagramCardEqSumRowLenRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions Formalism.BasicNotions Formalism.MainNotions.G Classical
open GlobalTheory

theorem GlobalTheory.nuD_card_eq_sum_nuRow : ∀ (D : D7), NuRowOK D → ∀ (u : D.what₂.Word), ∀ j < D.R.m, ∀ (z : Bool × HH D), (((nuD D u j z).card : ℕ) : ℝ) = ∑ r ∈ Finset.range (D.R.N j), DV.nuRow D u (j + 1) (tauPl D z) r := by sorry
