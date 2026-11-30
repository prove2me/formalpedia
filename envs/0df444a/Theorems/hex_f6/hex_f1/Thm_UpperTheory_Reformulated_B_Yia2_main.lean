-- Prove2me | Theorems.hex_f6.hex_f1.Thm_UpperTheory_Reformulated_B_Yia2_main
-- name    : UpperTheory.Reformulated.B.Yia2.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:25:57.198565+00:00
-- url     : https://prove2.me/theorems/f6f173c9-4121-5862-a2f1-c830fe8cab8d
-- title:
--   Yia2: main
-- statement:
--   The Yia2 construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DerivZeroOut.lean#L22-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/DerivZeroOut.lean#L22-L37

import Mathlib
import Definitions.hex_78.hex_17.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DerivZeroOut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Yia2.main :
    ∃ (K : ℝ),
      (0 : ℝ) ≤ K ∧
        (∀ (x : ℝ), |deriv Real.smoothTransition x| ≤ K) ∧
          ∀ x ∉ Set.Icc (0 : ℝ) (1 : ℝ), deriv Real.smoothTransition x = (0 : ℝ) := by sorry
