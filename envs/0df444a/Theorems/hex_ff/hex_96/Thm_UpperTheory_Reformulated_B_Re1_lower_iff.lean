-- Prove2me | Theorems.hex_ff.hex_96.Thm_UpperTheory_Reformulated_B_Re1_lower_iff
-- name    : UpperTheory.Reformulated.B.Re1.lower_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:49.931128+00:00
-- url     : https://prove2.me/theorems/ff9686af-5c6e-45f2-bfa9-bf2dcf82b9c7
-- title:
--   Re1: lower iff
-- statement:
--   The Re1 construction uses the lower iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LowerIff.lean#L3-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/LowerIff.lean#L3-L7

import Mathlib
import Definitions.hex_3d.hex_23.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_LowerIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Re1.lower_iff :
    ∀ {n : ℕ} (P : Fin n → Prop) [inst : DecidablePred P],
    (∀ (a b : Fin n), a ≤ b → P b → P a) → ∀ (b : Fin n), P b ↔ (↑b : ℕ) < (Finset.filter P Finset.univ).card := by sorry
