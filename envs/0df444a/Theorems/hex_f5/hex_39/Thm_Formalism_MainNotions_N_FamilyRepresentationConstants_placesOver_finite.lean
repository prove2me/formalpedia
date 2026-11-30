-- Prove2me | Theorems.hex_f5.hex_39.Thm_Formalism_MainNotions_N_FamilyRepresentationConstants_placesOver_finite
-- name    : Formalism.MainNotions.N.FamilyRepresentationConstants.placesOver_finite
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:57:30.714505+00:00
-- url     : https://prove2.me/theorems/f539dd0c-7c70-50ed-9c91-3b43b605fef6
-- title:
--   Family Representation Constants: places Over finite
-- statement:
--   The Family Representation Constants construction uses the places Over finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/RhoFam.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/JointConditionsZpowers/RhoFam.lean#L18-L28

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4a.hex_59.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_RhoFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.MainNotions.N.FamilyRepresentationConstants
variable {D : D7}

theorem Formalism.MainNotions.N.FamilyRepresentationConstants.placesOver_finite (E : Type) [Field E] [NumberField E] (p : ℕ) (hp : p ≠ 0) :
    (placesOver E p).Finite := by sorry
