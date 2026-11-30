-- Prove2me | Theorems.hex_e8.hex_71.Thm_GlobalTheory_fractionRing_away_etale_isArtinian_isReduced
-- name    : GlobalTheory.fractionRing_away_etale_isArtinian_isReduced
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:27:40.890817+00:00
-- url     : https://prove2.me/theorems/e8711a10-ae03-424f-bc5f-deac10bfe5c7
-- title:
--   Global Theory: fraction Ring away etale is Artinian is Reduced
-- statement:
--   The Global Theory construction uses the fraction Ring away etale is Artinian is Reduced property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FractionRingAwayEtaleDedekindArtinianReduced.lean#L57-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FractionRingAwayEtaleDedekindArtinianReduced.lean#L57-L64

import Mathlib
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_f1.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionRingAwayEtaleDedekindArtinianReduced
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.fractionRing_away_etale_isArtinian_isReduced : ∀ (B : Type) [CommRing B] [IsDedekindDomain B] (f : B) (A' : Type) [CommRing A'] [Algebra B A'] [Algebra.Etale B A'], IsArtinianRing (FractionRing (Localization.Away (algebraMap B A' f))) ∧ IsReduced (FractionRing (Localization.Away (algebraMap B A' f))) := by sorry
