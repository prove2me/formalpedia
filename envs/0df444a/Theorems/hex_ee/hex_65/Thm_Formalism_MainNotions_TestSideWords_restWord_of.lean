-- Prove2me | Theorems.hex_ee.hex_65.Thm_Formalism_MainNotions_TestSideWords_restWord_of
-- name    : Formalism.MainNotions.TestSideWords.restWord_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:06:16.476713+00:00
-- url     : https://prove2.me/theorems/ee656278-04d0-5f71-bd61-0a6245846c16
-- title:
--   Test Side Words: rest Word of
-- statement:
--   The Test Side Words construction uses the rest Word of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/WordLossNonneg.lean#L118-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TwistedSubstitution/WordLossNonneg.lean#L118-L124

import Definitions.hex_55.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_MemAtDZeroIff
import Definitions.hex_0d.hex_7e.Def_Formalism_SharpRestriction_GrowthBounds_TwistedSubstitution_WordLossNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting

theorem Formalism.MainNotions.TestSideWords.restWord_of (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (hLe : RestLeOfG) (h1 : RestOneOp D CLa Ck Crk Cdeg)
    (hB : RestWordBound D CLa Ck Crk Cdeg) : RestWord D CLa Ck Crk Cdeg := by sorry
