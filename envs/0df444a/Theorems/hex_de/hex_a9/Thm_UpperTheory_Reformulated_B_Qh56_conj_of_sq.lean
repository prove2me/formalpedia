-- Prove2me | Theorems.hex_de.hex_a9.Thm_UpperTheory_Reformulated_B_Qh56_conj_of_sq
-- name    : UpperTheory.Reformulated.B.Qh56.conj_of_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:25:40.112842+00:00
-- url     : https://prove2.me/theorems/dea9ba63-2527-47de-9366-cd30f2da9340
-- title:
--   Qh56: conj of sq
-- statement:
--   The Qh56 construction uses the conj of sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjOfSq.lean#L3-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ConjOfSq.lean#L3-L11

import Mathlib
import Definitions.hex_a6.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ConjOfSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qh56.conj_of_sq :
    ∀ {w : ℂ} {q : ℕ},
    (0 : ℕ) < q → w ^ (2 : ℕ) = (↑q : ℂ) → (starRingEnd ℂ : ℂ → ℂ) w = w := by sorry
