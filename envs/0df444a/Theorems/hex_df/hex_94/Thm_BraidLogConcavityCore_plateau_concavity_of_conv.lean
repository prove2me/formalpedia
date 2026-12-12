-- Prove2me | Theorems.hex_df.hex_94.Thm_BraidLogConcavityCore_plateau_concavity_of_conv
-- name    : BraidLogConcavityCore.plateau_concavity_of_conv
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:03:37.736055+00:00
-- url     : https://prove2.me/theorems/df948577-5fb7-5289-ad6b-f5195cc867f2
-- title:
--   Plateau concavity of conv: Convolution of `u` (supported on `1 .. P - 1`) with a sequence `v` that is concave on
-- statement:
--   Convolution of `u` (supported on `1 .. P - 1`) with a sequence `v` that is concave on
--       `k - (P - 1) .. k - 1` is concave at `k`: `2*(u*v)_k - (u*v)_{k-1} - (u*v)_{k+1} >= 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BraidLogConcavityCore.plateau_concavity_of_conv` from `src/lean/BraidLogConcavityCore.lean` (`ARR-2026-5ZPFJFNXYV9PVBDN`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Stoimenow Log-Concavity and Sharp Hirasawa-Murasugi Plateau Bounds for Two-Block Alternating Closed 3-Braids, with Twist-Concentrated Reductions", AIRR.SCIENCE record ARR-2026-5ZPFJFNXYV9PVBDN, https://airr.science/papers/ARR-2026-5ZPFJFNXYV9PVBDN/ (DOI: 10.5281/zenodo.24647841) — src/lean/BraidLogConcavityCore.lean#L148-L164

import Definitions.hex_b4.hex_47.Def_BraidLogConcavityCore_9PVBDN

open BraidLogConcavityCore

theorem BraidLogConcavityCore.plateau_concavity_of_conv (u v : Nat → Int) (P k : Nat)
    (hu : ∀ i, i < P - 1 → 0 ≤ u (i + 1))
    (hv : ∀ i, i < P - 1 → 0 ≤ 2 * v (k - (i + 1)) - v (k - 1 - (i + 1)) - v (k + 1 - (i + 1))) :
    0 ≤ 2 * sumRange (fun i => u (i + 1) * v (k - (i + 1))) (P - 1)
        - sumRange (fun i => u (i + 1) * v (k - 1 - (i + 1))) (P - 1)
        - sumRange (fun i => u (i + 1) * v (k + 1 - (i + 1))) (P - 1) := by sorry
