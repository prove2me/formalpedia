-- Prove2me | Theorems.hex_e8.hex_77.Thm_UpperTheory_dvr_of_norm_integral
-- name    : UpperTheory.dvr_of_norm_integral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:30:59.050071+00:00
-- url     : https://prove2.me/theorems/e877f7a6-4c48-4df6-8fca-b117b87551cb
-- title:
--   Upper Theory: dvr of norm integral
-- statement:
--   The Upper Theory construction uses the dvr of norm integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DvrOfNormIntegral.lean#L3-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DvrOfNormIntegral.lean#L3-L33

import Mathlib
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DvrOfNormIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.dvr_of_norm_integral :
    ∀ {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ_[l] (PadicAlgCl l)) [FiniteDimensional ℚ_[l] K], (∀ x : PadicAlgCl l, ‖x‖ ≤ 1 → IsIntegral ℤ_[l] x) → IsDiscreteValuationRing (integralClosure ℤ_[l] K) := by sorry
