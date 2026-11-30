-- Prove2me | Theorems.hex_ee.hex_8d.Thm_Formalism_MainNotions_TwistedPlaces_liesOver_resChar
-- name    : Formalism.MainNotions.TwistedPlaces.liesOver_resChar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:36:12.691927+00:00
-- url     : https://prove2.me/theorems/ee8d4a97-614d-4dec-b7c1-8d4965f3d92e
-- title:
--   Twisted Places: lies Over res Char
-- statement:
--   The Twisted Places construction uses the lies Over res Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TwistedPlaces.lean#L245-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TwistedPlaces.lean#L245-L274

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

theorem Formalism.MainNotions.TwistedPlaces.liesOver_resChar (D : D7) (w : D.what₂.places.Pl) :
    (D.plEq w).asIdeal.LiesOver (Ideal.span {((D.what₂.places.resChar w : ℕ) : ℤ)}) := by sorry
