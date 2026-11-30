-- Prove2me | Theorems.hex_f9.hex_46.Thm_Formalism_MainNotions_G_ColumnFamilies_admissible_thm_B1
-- name    : Formalism.MainNotions.G.ColumnFamilies.admissible_thm_B1
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:29:08.119622+00:00
-- url     : https://prove2.me/theorems/f946237f-1c7b-5d62-9f9f-7c4b2195a62f
-- title:
--   Column Families: admissible thm B1
-- statement:
--   The Column Families construction uses the admissible thm B1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/AdmissibleThmB1.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/AdmissibleThmB1.lean#L12-L13

import Definitions.hex_ea.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_BrCore
import Definitions.hex_77.hex_60.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_WindowBoundOddCases
import Definitions.hex_98.hex_78.Def_Formalism_ThetaLogCoordinates_DualWeylCoordinates_DualWeylProofs_FiltrationGenericPointCriterion
import Definitions.hex_d2.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_AdmissibleThmB1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies

theorem Formalism.MainNotions.G.ColumnFamilies.admissible_thm_B1 (D : Formalism.BasicNotions.D7) : Formalism.MainNotions.CovariantDegrees.admB3 D := by sorry
