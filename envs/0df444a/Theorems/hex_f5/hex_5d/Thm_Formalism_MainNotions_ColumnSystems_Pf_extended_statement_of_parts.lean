-- Prove2me | Theorems.hex_f5.hex_5d.Thm_Formalism_MainNotions_ColumnSystems_Pf_extended_statement_of_parts
-- name    : Formalism.MainNotions.ColumnSystems.Pf.extended_statement_of_parts
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:06:09.637132+00:00
-- url     : https://prove2.me/theorems/f55d9cca-dbdf-5083-97b3-510c0ae4e657
-- title:
--   Pf: extended statement of parts
-- statement:
--   The Pf construction uses the extended statement of parts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ExtendedStatementOfParts.lean#L93-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/ExtendedStatementOfParts.lean#L93-L151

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

theorem Formalism.MainNotions.ColumnSystems.Pf.extended_statement_of_parts {D : Formalism.BasicNotions.D7} {C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ckap Ct Cc H : ℝ} (hCm : 0 ≤ Cm) (hCk : 0 ≤ Ckap)
    (hstd : ∀ X : Loc, D1num X → HIext C0 CYb Cde Ck CD Cb X → CBound Cc X → Std C0 Cde CE1 CE2 H X)
    (hRk : RkAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc) (hL1 : PartnersToFactorsAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc)
    (hLift : LiftAt C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ct Cc)
    (hA2 : ExtendedModelRank D C0 CYb Cde Ck CD Cb CE1 CE2 Ckap Cc) :
    HerrExtensionClass D C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ckap Ct Cc := by sorry
