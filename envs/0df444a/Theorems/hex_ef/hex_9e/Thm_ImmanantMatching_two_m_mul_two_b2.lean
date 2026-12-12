-- Prove2me | Theorems.hex_ef.hex_9e.Thm_ImmanantMatching_two_m_mul_two_b2
-- name    : ImmanantMatching.two_m_mul_two_b2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:49:46.048839+00:00
-- url     : https://prove2.me/theorems/ef9eef6d-befb-54e3-a135-3fb61755988d
-- title:
--   Two m mul two b2: Complement denominator product: 2 m * 2 b_2 = n * (n - 1) for every n ≥ 1
-- statement:
--   Complement denominator product: 2 m * 2 b_2 = n * (n - 1) for every n ≥ 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantMatching.two_m_mul_two_b2` from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L172-L185

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.two_m_mul_two_b2 (n : Nat) (hn : n ≥ 1) :
    (2 * (n / 2)) * (2 * n - 1 - 2 * (n / 2)) = n * (n - 1) := by sorry
