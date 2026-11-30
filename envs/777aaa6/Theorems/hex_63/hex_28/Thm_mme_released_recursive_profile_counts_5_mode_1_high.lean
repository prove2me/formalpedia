-- Prove2me | Theorems.hex_63.hex_28.Thm_mme_released_recursive_profile_counts_5_mode_1_high
-- name    : mme_released_recursive_profile_counts_5_mode_1_high
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-09-22T17:27:36.342984+00:00
-- url     : https://prove2.me/theorems/6328f053-cb8f-46ee-917d-7fc0d1dba0ca
-- title:
--   Exact owner-five second-mode reconstruction: high shape range
-- statement:
--   For owner five and hash mode one, the exact global joint marginal equals the primitive recursive mixture on the indicated range of parent shape indices. The low range has indices below 23 and the high range has indices at least 23. Together they cover all 45 shapes and every four-letter word.
-- source:
--   Exact-seed profile bridge for the six-region global interface in More Asymmetry Yields Faster Matrix Multiplication, https://arxiv.org/html/2404.16349v2. Uses the already published primitive rational seed and literal supported joint counts; the recursive numerical continuation remains a separate obligation.

import Definitions.hex_5c.hex_81.Def_mme_released_recursive_profile_mixture
open BigOperators MME MME.ReleasedGlobal MME.ReleasedMixture
set_option autoImplicit false

theorem mme_released_recursive_profile_counts_5_mode_1_high : ∀ (s : Fin 45), 23 ≤ s.val → ∀ (w : Word),
    ((jointRows 5 s).map (fun a ↦ if atom a.1 1 = w then a.2 else 0)).sum =
      parentCount (term 5 s) (roles 5 1) w := by sorry
