-- Prove2me | Theorems.hex_ee.hex_dd.Thm_NonAbelianFourierCoxeterRicci_d4_f4_highest_root_curvatures
-- name    : NonAbelianFourierCoxeterRicci.d4_f4_highest_root_curvatures
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:54:31.873299+00:00
-- url     : https://prove2.me/theorems/eedd0d0f-31cf-5684-b21d-58caec726c66
-- title:
--   D4 f4 highest root curvatures: Theorem 13 (Exact Highest-Root Plane-Additivity Evaluation for `W(D_4)` and `W(F_4)`):
-- statement:
--   Theorem 13 (Exact Highest-Root Plane-Additivity Evaluation for `W(D_4)` and `W(F_4)`):
--       Evaluates the cleared-denominator rank-2 plane additivity formula `3 * kappa_alpha`
--       directly from `planeNum`: in `W(D_4)` (`4` `A_2`-planes -> `11/3`), and in `W(F_4)`
--       (`4` `A_2`-planes + `3` `B_2`-planes -> `20/3`, with `32 + 18 = 50` non-orthogonal planes).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianFourierCoxeterRicci.d4_f4_highest_root_curvatures` from `lean/NonAbelianFourierCoxeterRicci.lean` (`ARR-2026-0Q3GXEYZ2G8W0991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean#L156-L164

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem NonAbelianFourierCoxeterRicci.d4_f4_highest_root_curvatures :
    (3 + 4 * planeNum 3 2 = 11) ∧
    (3 * 4 + 4 * 4 * planeNum 3 2 + 3 * 3 * planeNum 4 2 = 20 * 4) ∧
    (32 + 18 = 50) := by sorry
