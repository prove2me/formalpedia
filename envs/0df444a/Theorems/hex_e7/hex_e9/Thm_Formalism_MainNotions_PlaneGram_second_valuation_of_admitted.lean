-- Prove2me | Theorems.hex_e7.hex_e9.Thm_Formalism_MainNotions_PlaneGram_second_valuation_of_admitted
-- name    : Formalism.MainNotions.PlaneGram.second_valuation_of_admitted
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:33:34.404947+00:00
-- url     : https://prove2.me/theorems/e7e90155-2aec-5c91-a881-d1535572dede
-- title:
--   Plane Gram: second valuation of admitted
-- statement:
--   The Plane Gram construction uses the second valuation of admitted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L56-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/SecondValuationOfAdmitted.lean#L56-L101

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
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
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem Formalism.MainNotions.PlaneGram.second_valuation_of_admitted [CharZero (KK O)] (h : Formalism.MainNotions.PlaneGramData.ValuationStabilityAtRing O) : V2 (KK O) := by sorry
