-- Prove2me | Theorems.hex_e8.hex_94.Thm_mme_released_recursive_profile_counts_1_mode_2
-- name    : mme_released_recursive_profile_counts_1_mode_2
-- status  : Proved
-- author  : @raresbuhai
-- created : 2026-09-22T16:57:28.678273+00:00
-- url     : https://prove2.me/theorems/e89409bc-e155-4b2c-8ad3-31807fcc61a0
-- title:
--   Exact recursive reconstruction for global owner 1, mode 2
-- statement:
--   For owner $o=1$ and hash mode $i=2$, for all 45 parent shapes and all 81 four-letter words, the published sparse joint marginal equals the physical recursive mixture from the primitive seed, with exact denominator $D^4$. This is one mode of the full owner reconstruction, separated to keep kernel verification within the server time limit.
-- source:
--   Exact-seed profile bridge for the six-region global interface in More Asymmetry Yields Faster Matrix Multiplication, https://arxiv.org/html/2404.16349v2. Uses the already published primitive rational seed and literal supported joint counts; the recursive numerical continuation remains a separate obligation.

import Definitions.hex_5c.hex_81.Def_mme_released_recursive_profile_mixture
open BigOperators MME MME.ReleasedGlobal MME.ReleasedMixture
set_option autoImplicit false

theorem mme_released_recursive_profile_counts_1_mode_2 : ∀ (s : Fin 45) (w : Word),
    ((jointRows 1 s).map (fun a ↦ if atom a.1 2 = w then a.2 else 0)).sum =
      parentCount (term 1 s) (roles 1 2) w := by sorry
