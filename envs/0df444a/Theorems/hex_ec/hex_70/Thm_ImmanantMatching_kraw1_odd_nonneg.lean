-- Prove2me | Theorems.hex_ec.hex_70.Thm_ImmanantMatching_kraw1_odd_nonneg
-- name    : ImmanantMatching.kraw1_odd_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:50:53.527683+00:00
-- url     : https://prove2.me/theorems/ec70b883-4dfe-567b-90b0-1dce553ff363
-- title:
--   Kraw1 odd nonneg (ARR-2026-53120VGD659Z9V4G)
-- statement:
--   Formalized theorem `ImmanantMatching.kraw1_odd_nonneg` from **Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials** (`ARR-2026-53120VGD659Z9V4G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L412-L413

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.kraw1_odd_nonneg (m k : Int) (hk : k ≤ m) : kraw1 (2 * m) k ≥ 0 := by sorry
