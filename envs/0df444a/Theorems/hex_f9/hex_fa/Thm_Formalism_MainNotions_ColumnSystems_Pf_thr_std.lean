-- Prove2me | Theorems.hex_f9.hex_fa.Thm_Formalism_MainNotions_ColumnSystems_Pf_thr_std
-- name    : Formalism.MainNotions.ColumnSystems.Pf.thr_std
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T08:55:01.766339+00:00
-- url     : https://prove2.me/theorems/f9fa674f-8a63-4580-a708-25c98b2bbdc8
-- title:
--   Pf: thr std
-- statement:
--   The Pf construction uses the thr std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ExtendedStatementOfParts.lean#L165-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ExtendedStatementOfParts.lean#L165-L169

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_31.hex_02.Def_Formalism_PolynomialDimension_MultinomialKLog
import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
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
open Formalism.MainNotions.G

theorem Formalism.MainNotions.ColumnSystems.Pf.thr_std : TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc => 0 ≤ Cm ∧
    ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 1 X := by sorry
