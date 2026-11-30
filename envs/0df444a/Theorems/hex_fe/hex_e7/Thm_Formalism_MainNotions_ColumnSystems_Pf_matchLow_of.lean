-- Prove2me | Theorems.hex_fe.hex_e7.Thm_Formalism_MainNotions_ColumnSystems_Pf_matchLow_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.matchLow_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:07:05.572627+00:00
-- url     : https://prove2.me/theorems/fee73536-8d89-5533-9de1-9e85784a0495
-- title:
--   Pf: match Low of
-- statement:
--   The Pf construction uses the match Low of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountLow.lean#L696-L711
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/CountLow.lean#L696-L711

import Definitions.hex_24.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountDefs
import Definitions.hex_3d.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FirstCoefficientFacts
import Definitions.hex_29.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_LeAndHalfLeProdOneSubExpNegOfBounds
import Definitions.hex_ca.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountUp
import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.ColumnSystems.Pf.matchLow_of {C0 CYb Cde Ck CD Cb CE1 CE2 Cc : ℝ} (h : KeptBlockAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc) :
    MatchLowAt C0 CYb Cde Ck CD Cb CE1 CE2 Cc := by sorry
