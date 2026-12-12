-- Prove2me | Theorems.hex_e8.hex_fe.Thm_ImmanantMatching_tilde_w2_content_sum
-- name    : ImmanantMatching.tilde_w2_content_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:50:32.045183+00:00
-- url     : https://prove2.me/theorems/e8fe0520-edc4-5419-8cf3-6352aa7298ec
-- title:
--   Tilde w2 content sum: Exact content sum of tilde_λ_{s, 2}: C_1(tilde_λ_{s, 2}) = -(4s - 2)
-- statement:
--   Exact content sum of tilde_λ_{s, 2}: C_1(tilde_λ_{s, 2}) = -(4s - 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantMatching.tilde_w2_content_sum` from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L388-L391

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.tilde_w2_content_sum (s : Int) :
    (2 - s) + (-s) + (1 - s) + (-s - 1) = -(4 * s - 2) := by sorry
