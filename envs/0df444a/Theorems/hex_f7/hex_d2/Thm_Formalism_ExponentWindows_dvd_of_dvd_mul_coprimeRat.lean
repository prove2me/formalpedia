-- Prove2me | Theorems.hex_f7.hex_d2.Thm_Formalism_ExponentWindows_dvd_of_dvd_mul_coprimeRat
-- name    : Formalism.ExponentWindows.dvd_of_dvd_mul_coprimeRat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:30:26.022554+00:00
-- url     : https://prove2.me/theorems/f7d21de4-f898-4bb8-ac51-79cf4313490c
-- title:
--   Exponent Windows: dvd of dvd mul coprime Rat
-- statement:
--   The Exponent Windows construction uses the dvd of dvd mul coprime Rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L85-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LinExtEqZeroOfMemExt.lean#L85-L93

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O]

theorem Formalism.ExponentWindows.dvd_of_dvd_mul_coprimeRat (ϖ : O) (P Q x : PowerSeries O) (hs : IsSat ϖ P)
    (hc : CoprimeRat ϖ P Q) (N : ℕ) (h : P ∣ Q * (C (ϖ ^ N) * x)) : P ∣ x := by sorry
