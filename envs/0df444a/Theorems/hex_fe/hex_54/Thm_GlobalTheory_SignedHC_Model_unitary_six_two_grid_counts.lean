-- Prove2me | Theorems.hex_fe.hex_54.Thm_GlobalTheory_SignedHC_Model_unitary_six_two_grid_counts
-- name    : GlobalTheory.SignedHC.Model.unitary_six_two_grid_counts
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:58:34.510138+00:00
-- url     : https://prove2.me/theorems/fe540ed7-2922-5096-9d85-143e24996069
-- title:
--   Model: unitary six two grid counts
-- statement:
--   The Model construction uses the unitary six two grid counts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/UnitarySixTwoHarishChandraParameter.lean#L22-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/UnitarySixTwoHarishChandraParameter.lean#L22-L27

import Mathlib
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Foundations_UnitarySixTwoHarishChandraParameter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC GlobalTheory.SignedHC.Model

theorem GlobalTheory.SignedHC.Model.unitary_six_two_grid_counts : grid4.NearMid ∧
    (∀ i ∈ range 5, ∀ j ∈ range 5, IsRegular (grid4.parD i j) ∧ (grid4.parD i j).card = grid4.rankD i j ∧
      nMinus (grid4.parD i j) = (4 - j) / 2) ∧
    (∀ i ∈ range 5, IsRegular (grid4.parPi i) ∧ (grid4.parPi i).card = grid4.rankP i ∧
      nMinus (grid4.parPi i) = (4 - i + 1) / 2) ∧
    (∀ j ∈ range 5, (grid4.weightX j).card = grid4.rankX j) := by sorry
