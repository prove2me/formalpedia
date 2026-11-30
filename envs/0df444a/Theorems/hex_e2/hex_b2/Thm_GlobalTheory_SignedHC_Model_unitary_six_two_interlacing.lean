-- Prove2me | Theorems.hex_e2.hex_b2.Thm_GlobalTheory_SignedHC_Model_unitary_six_two_interlacing
-- name    : GlobalTheory.SignedHC.Model.unitary_six_two_interlacing
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T07:58:51.811254+00:00
-- url     : https://prove2.me/theorems/e2b23fab-a836-528d-aa2d-c62d7df9b286
-- title:
--   Model: unitary six two interlacing
-- statement:
--   The Model construction uses the unitary six two interlacing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/UnitarySixTwoHarishChandraParameter.lean#L38-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/UnitarySixTwoHarishChandraParameter.lean#L38-L42

import Mathlib
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
import Definitions.hex_54.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Foundations_UnitarySixTwoHarishChandraParameter
import Theorems.hex_bf.hex_94.Thm_GlobalTheory_SignedHC_HeInterlace_flip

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

theorem GlobalTheory.SignedHC.Model.unitary_six_two_interlacing : ncGap grid4.lam = ((9 : ℚ) : WithTop ℚ) ∧ signature grid4.lam = (6, 2) ∧
    signature grid4.parD0 = (5, 2) ∧ HeInterlace grid4.lam grid4.parD0 ∧ ¬ HeInterlace grid4.lam (flip grid4.parD0) ∧
    ¬ HeInterlace grid4.lam (grid4.parD 0 1) ∧ ncGap (grid4.parD 2 3) = ⊤ ∧
    StrictInterlace (grid4.weightX 4) (entries (grid4.parD 4 4)) ∧
    ¬ StrictInterlace (entries (grid4.parD 4 4)) (grid4.weightX 4) := by sorry
