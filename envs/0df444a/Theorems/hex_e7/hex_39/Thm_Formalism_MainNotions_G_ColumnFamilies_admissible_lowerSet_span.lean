-- Prove2me | Theorems.hex_e7.hex_39.Thm_Formalism_MainNotions_G_ColumnFamilies_admissible_lowerSet_span
-- name    : Formalism.MainNotions.G.ColumnFamilies.admissible_lowerSet_span
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:13:26.174718+00:00
-- url     : https://prove2.me/theorems/e7398e31-11d2-52cc-a9f6-787bc606fc3a
-- title:
--   Column Families: admissible lower Set span
-- statement:
--   The Column Families construction uses the admissible lower Set span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/AdmissibleLowerSetSpan.lean#L6-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/AdmissibleLowerSetSpan.lean#L6-L6

import Definitions.hex_51.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SaturatedLowerSetSpanOfLowerSetTypesSpan
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_3b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleLowerSetSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies

theorem Formalism.MainNotions.G.ColumnFamilies.admissible_lowerSet_span (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.CovariantDegrees.SaturatedLowerSetSpan D := by sorry
