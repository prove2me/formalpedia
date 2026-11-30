-- Prove2me | Theorems.hex_f6.hex_ce.Thm_UpperTheory_two_pow_dvd_sub_one_or_add_one_of_pow_two_pow
-- name    : UpperTheory.two_pow_dvd_sub_one_or_add_one_of_pow_two_pow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:22:49.831663+00:00
-- url     : https://prove2.me/theorems/f6ce9ef3-d10f-5ade-9f95-4d4cf149bad0
-- title:
--   Upper Theory: two pow dvd sub one or add one of pow two pow
-- statement:
--   The Upper Theory construction uses the two pow dvd sub one or add one of pow two pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/TwoPowDvdSubOneOrAddOneOfPowTwoPow.lean#L3-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/TwoPowDvdSubOneOrAddOneOfPowTwoPow.lean#L3-L56

import Mathlib
import Definitions.hex_13.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_TwoPowDvdSubOneOrAddOneOfPowTwoPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.two_pow_dvd_sub_one_or_add_one_of_pow_two_pow :
    ∀ (k a : ℕ) (x : ℤ), (2 : ℤ) ^ (a + k) ∣ x ^ (2 ^ k) - 1 → (2 : ℤ) ^ a ∣ x - 1 ∨ (2 : ℤ) ^ a ∣ x + 1 := by sorry
