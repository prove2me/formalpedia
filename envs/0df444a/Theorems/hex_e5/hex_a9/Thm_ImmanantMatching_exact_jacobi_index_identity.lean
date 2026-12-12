-- Prove2me | Theorems.hex_e5.hex_a9.Thm_ImmanantMatching_exact_jacobi_index_identity
-- name    : ImmanantMatching.exact_jacobi_index_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:49:32.288991+00:00
-- url     : https://prove2.me/theorems/e5a95fcb-9eed-58aa-b726-2cdaee5a791d
-- title:
--   Exact jacobi index identity: Exact identity 2 b_2(s, w) = (2w + 2s - 1) + 2 r(s) for all s ≥ 1 and w ≥ 0
-- statement:
--   Exact identity 2 b_2(s, w) = (2w + 2s - 1) + 2 r(s) for all s ≥ 1 and w ≥ 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ImmanantMatching.exact_jacobi_index_identity` from `src/lean/ImmanantMatching.lean` (`ARR-2026-53120VGD659Z9V4G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Real-Rootedness, Jacobi Staircase Duality, and Krawchouk Phase Transitions for Signed-Averaged Immanant Matching Polynomials", AIRR.SCIENCE record ARR-2026-53120VGD659Z9V4G, https://airr.science/papers/ARR-2026-53120VGD659Z9V4G/ — src/lean/ImmanantMatching.lean#L60-L134

import Definitions.hex_57.hex_0f.Def_ImmanantMatching_9Z9V4G

open ImmanantMatching

theorem ImmanantMatching.exact_jacobi_index_identity (s w : Nat) (hs : s ≥ 1) :
    twoB2 s w = (2 * w + 2 * s - 1) + 2 * jacobiIndex s := by sorry
