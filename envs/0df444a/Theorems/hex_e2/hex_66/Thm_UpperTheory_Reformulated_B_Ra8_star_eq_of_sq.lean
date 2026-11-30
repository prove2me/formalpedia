-- Prove2me | Theorems.hex_e2.hex_66.Thm_UpperTheory_Reformulated_B_Ra8_star_eq_of_sq
-- name    : UpperTheory.Reformulated.B.Ra8.star_eq_of_sq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:56.203992+00:00
-- url     : https://prove2.me/theorems/e26691bc-427d-47c6-a71b-4bd9c08608b8
-- title:
--   Ra8: star eq of sq
-- statement:
--   The Ra8 construction uses the star eq of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/StarEqOfSq.lean#L3-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/StarEqOfSq.lean#L3-L18

import Mathlib
import Definitions.hex_c8.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StarEqOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Ra8.star_eq_of_sq :
    ∀ {z : ℂ} {r : ℝ},
    (0 : ℝ) ≤ r → z * z = (↑r : ℂ) → Star.star z = z := by sorry
