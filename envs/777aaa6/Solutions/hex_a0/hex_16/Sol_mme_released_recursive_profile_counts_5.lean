-- Prove2me | solution 1 for mme_released_recursive_profile_counts_5
-- status  : ACCEPTED   (prove)
-- author  : @raresbuhai
-- created : 2026-09-22T17:11:22.568969+00:00
-- url     : https://prove2.me/submissions/079158fb-64b0-4355-8fd3-4d6a65422cef

import Theorems.hex_6c.hex_fc.Thm_mme_released_recursive_profile_counts_5_mode_0
import Theorems.hex_b9.hex_21.Thm_mme_released_recursive_profile_counts_5_mode_1
import Theorems.hex_f4.hex_a1.Thm_mme_released_recursive_profile_counts_5_mode_2
open BigOperators MME MME.ReleasedGlobal MME.ReleasedMixture
set_option autoImplicit false
attribute [local irreducible] jointRows atom parentCount term roles

theorem solution : ∀ (s : Fin 45) (i : Fin 3) (w : Word),
    ((jointRows 5 s).map (fun a ↦ if atom a.1 i = w then a.2 else 0)).sum =
      parentCount (term 5 s) (roles 5 i) w := by
  intro s i w
  fin_cases i
  · exact mme_released_recursive_profile_counts_5_mode_0 s w
  · exact mme_released_recursive_profile_counts_5_mode_1 s w
  · exact mme_released_recursive_profile_counts_5_mode_2 s w
