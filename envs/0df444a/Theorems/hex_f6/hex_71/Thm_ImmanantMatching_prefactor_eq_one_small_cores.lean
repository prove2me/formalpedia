-- Prove2me | Theorems.hex_f6.hex_71.Thm_ImmanantMatching_prefactor_eq_one_small_cores
-- name    : ImmanantMatching.prefactor_eq_one_small_cores
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:50:19.641876+00:00
-- url     : https://prove2.me/theorems/f6713eeb-b3e3-5d9e-bac9-1fefa977f243
-- title:
--   Prefactor eq one small cores: Exact prefactor equality (c+2)(c+1) = 2(2s+1)(⌊c/2⌋+1) for s ∈ {0, 1, 2, 3}
-- statement:
--   Exact prefactor equality (c+2)(c+1) = 2(2s+1)(⌊c/2⌋+1) for s ∈ {0, 1, 2, 3}.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantMatching.prefactor_eq_one_small_cores` from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L275-L278

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.prefactor_eq_one_small_cores (s : Nat) (hs : s ≤ 3) :
    (coreSize s + 2) * (coreSize s + 1) = 2 * (2 * s + 1) * (coreSize s / 2 + 1) := by sorry
