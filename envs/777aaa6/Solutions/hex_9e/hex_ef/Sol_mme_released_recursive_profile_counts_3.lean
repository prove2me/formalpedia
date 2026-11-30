-- Prove2me | solution 1 for mme_released_recursive_profile_counts_3
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-09-22T17:10:50.097023+00:00
-- url     : https://prove2.me/submissions/e4945fd4-eb0a-4d4e-9667-c92621368419

import Theorems.hex_2c.hex_e3.Thm_mme_released_recursive_profile_counts_3_mode_0
import Theorems.hex_b3.hex_15.Thm_mme_released_recursive_profile_counts_3_mode_1
import Theorems.hex_7f.hex_36.Thm_mme_released_recursive_profile_counts_3_mode_2
open BigOperators MME MME.ReleasedGlobal MME.ReleasedMixture
set_option autoImplicit false
attribute [local irreducible] jointRows atom parentCount term roles

theorem solution : ∀ (s : Fin 45) (i : Fin 3) (w : Word),
    ((jointRows 3 s).map (fun a ↦ if atom a.1 i = w then a.2 else 0)).sum =
      parentCount (term 3 s) (roles 3 i) w := by
  intro s i w
  fin_cases i
  · exact mme_released_recursive_profile_counts_3_mode_0 s w
  · exact mme_released_recursive_profile_counts_3_mode_1 s w
  · exact mme_released_recursive_profile_counts_3_mode_2 s w
