-- Prove2me | Theorems.hex_e7.hex_6a.Thm_GlobalTheory_T_rational_units_haar_character_one
-- name    : GlobalTheory.T.rational_units_haar_character_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:08:07.283387+00:00
-- url     : https://prove2.me/theorems/e76a3ad4-e859-576d-b738-289afcb2634d
-- title:
--   T: rational units haar character one
-- statement:
--   The T construction uses the rational units haar character one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaHeisenbergTranslatesSeparateStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MembershipProofs/ThetaHeisenbergTranslatesSeparateStatement.lean#L7-L8

import Mathlib
import Definitions.hex_00.hex_01.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparate
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_cb.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaHeisenbergTranslatesSeparateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField IsDedekindDomain GlobalTheory.WeilM MeasureTheory
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.rational_units_haar_character_one : ∀ (F : Type) [Field F] [NumberField F] [LocallyCompactSpace (AdeleRing (𝓞 F) F)] [Invertible (2 : AdeleRing (𝓞 F) F)] (a : Fˣ), distribHaarChar (AdeleRing (𝓞 F) F) (Units.map (algebraMap F (AdeleRing (𝓞 F) F) : F →* AdeleRing (𝓞 F) F) a) = 1 := by sorry
