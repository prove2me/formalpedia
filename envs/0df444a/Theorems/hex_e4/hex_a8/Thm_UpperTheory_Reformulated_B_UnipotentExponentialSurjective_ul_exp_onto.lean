-- Prove2me | Theorems.hex_e4.hex_a8.Thm_UpperTheory_Reformulated_B_UnipotentExponentialSurjective_ul_exp_onto
-- name    : UpperTheory.Reformulated.B.UnipotentExponentialSurjective.ul_exp_onto
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:56.392845+00:00
-- url     : https://prove2.me/theorems/e4a8fbef-887a-59b7-9e0c-5bb948870fa1
-- title:
--   Unipotent Exponential Surjective: ul exp onto
-- statement:
--   The Unipotent Exponential Surjective construction uses the ul exp onto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/UnipotentExponentialSurjective.lean#L34-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/UnipotentExponentialSurjective.lean#L34-L40

import Mathlib
import Definitions.hex_f7.hex_b0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UnipotentExponentialSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.UnipotentExponentialSurjective.ul_exp_onto :
    ∀ {A : Type} [inst : CommRing A] [inst_1 : Algebra ℚ A] {n : A},
    IsNilpotent n → ∃ (x : A), IsNilpotent x ∧ IsNilpotent.exp x = (1 : A) + n := by sorry
