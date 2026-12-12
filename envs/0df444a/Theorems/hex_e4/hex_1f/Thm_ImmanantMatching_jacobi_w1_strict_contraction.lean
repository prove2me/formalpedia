-- Prove2me | Theorems.hex_e4.hex_1f.Thm_ImmanantMatching_jacobi_w1_strict_contraction
-- name    : ImmanantMatching.jacobi_w1_strict_contraction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:52:26.934617+00:00
-- url     : https://prove2.me/theorems/e41f0691-f609-5ea8-98d7-cedc6612008c
-- title:
--   Jacobi w1 strict contraction: Strict spectral radius contraction at w = 1 for all s ≥ 4:
-- statement:
--   Strict spectral radius contraction at w = 1 for all s ≥ 4:
--       the unique nonzero root y_1(λ_{s,1}) = (2s + 1) / (2 b_2(s, 1)) satisfies 0 < 2s + 1 < 2 b_2(s, 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantMatching.jacobi_w1_strict_contraction` from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L162-L170

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.jacobi_w1_strict_contraction (s : Nat) (hs : s ≥ 4) :
    2 * s + 1 < twoB2 s 1 := by sorry
