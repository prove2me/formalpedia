-- Prove2me | Theorems.hex_ef.hex_48.Thm_GlobalTheory_SignedHC_exGrid_word
-- name    : GlobalTheory.SignedHC.exGrid_word
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:58:24.904129+00:00
-- url     : https://prove2.me/theorems/ef48b0ab-d34a-50f1-8961-bdaf9375504b
-- title:
--   Signed HC: ex Grid word
-- statement:
--   The Signed HC construction uses the ex Grid word property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L1043-L1047
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/StrictInterlaceIffDescEnum.lean#L1043-L1047

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_66.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StrictInterlaceIffDescEnum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Finset
open GlobalTheory GlobalTheory.SignedHC

theorem GlobalTheory.SignedHC.exGrid_word : word exGrid.lam exGrid.parD0 =
    [.plus, .minus, .plus, .circPlus, .plus, .circPlus, .plus, .circPlus, .plus, .circPlus, .circMinus] := by sorry
