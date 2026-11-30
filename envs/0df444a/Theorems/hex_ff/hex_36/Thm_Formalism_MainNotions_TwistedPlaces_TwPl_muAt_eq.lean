-- Prove2me | Theorems.hex_ff.hex_36.Thm_Formalism_MainNotions_TwistedPlaces_TwPl_muAt_eq
-- name    : Formalism.MainNotions.TwistedPlaces.TwPl.muAt_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:36:34.756127+00:00
-- url     : https://prove2.me/theorems/ff360a9a-99b6-484c-859a-bfc08816d478
-- title:
--   Tw Pl: mu At eq
-- statement:
--   The Tw Pl construction uses the mu At eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TwistedPlaces.lean#L79-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TwistedPlaces.lean#L79-L80

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_a0.hex_ad.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_CyclotomicTotient_NuInf
import Definitions.hex_ba.hex_50.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwistedPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.TwistedPlaces
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
variable {D : D7}

theorem Formalism.MainNotions.TwistedPlaces.TwPl.muAt_eq {D : D7} {w : D.what₂.places.Pl} (h : TwPl D w) : D.what₂.muAt w = D.what₂.muTw w := by sorry
