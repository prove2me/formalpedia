-- Prove2me | Theorems.hex_f6.hex_dc.Thm_GlobalTheory_HTW_short_orbit_one_thick
-- name    : GlobalTheory.HTW.short_orbit_one_thick
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:13:43.27806+00:00
-- url     : https://prove2.me/theorems/f6dccb0f-51ad-403f-9726-d63fc912dbfe
-- title:
--   HTW: short orbit one thick
-- statement:
--   The HTW construction uses the short orbit one thick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtMostOneThickShortOrbit.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AtMostOneThickShortOrbit.lean#L10-L19

import Mathlib
import Definitions.hex_a8.hex_32.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Alternates
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_cc.hex_87.Def_Development_AutomorphicArithmetic_CyclotomicBounds_PlaceOfLetterInjective
import Definitions.hex_62.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AtMostOneThickShortOrbit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HTW Formalism.BasicNotions Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW

theorem GlobalTheory.HTW.short_orbit_one_thick : ∀ {R : Ranks} (H : Host R) (τ φ : R.GG),
    orderOf φ.2 ≤ 4 * H.Lw → ∀ a b : ZMod (orderOf φ), Thick H (letter τ φ a) →
      Thick H (letter τ φ b) → plc (letter τ φ a) = plc (letter τ φ b) := by sorry
