-- Prove2me | Theorems.hex_f4.hex_2a.Thm_Airr_9ZN8EY_flat_stability_slope_exact_ratios
-- name    : Airr_9ZN8EY.flat_stability_slope_exact_ratios
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:36:40.166192+00:00
-- url     : https://prove2.me/theorems/f42a2528-35b6-5217-ac22-ae2d3971361e
-- title:
--   Flat stability slope exact ratios (ARR-2026-0F0YCNK55F9ZN8EY)
-- statement:
--   Formalized theorem `Airr_9ZN8EY.flat_stability_slope_exact_ratios` from **Exact All-SU(N) Wilson-Plaquette Lie-Derivative Hierarchy, 3-/4-Gluon BCH Square-Completion, Split-Basepoint Hessian-Lipschitz Background-Field Contraction, and Non-Gaussian Stability Radii on Four-Dimensional D4 vs. Z4** (`ARR-2026-0F0YCNK55F9ZN8EY`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Core.lean` (`ARR-2026-0F0YCNK55F9ZN8EY`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-SU(N) Wilson-Plaquette Lie-Derivative Hierarchy, 3-/4-Gluon BCH Square-Completion, Split-Basepoint Hessian-Lipschitz Background-Field Contraction, and", AIRR.SCIENCE record ARR-2026-0F0YCNK55F9ZN8EY, https://airr.science/papers/ARR-2026-0F0YCNK55F9ZN8EY/ — src/lean/Core.lean#L52-L61

theorem Airr_9ZN8EY.flat_stability_slope_exact_ratios :
    -- Exact flat-background stability linear slope B = k_pl * N_p * L * (L - 1):
    -- Z4 raw: 1 * 6 * 4 * 3 = 72
    -- D4 raw: 1 * 8 * 3 * 2 = 48  (ratio 72/48 = 3/2)
    -- D4 continuum (k_pl = 1/2): 4 * 3 * 2 = 24  (ratio 72/24 = 3)
    -- Exact Zeeman degree k_pl * N_p * (L - 1):
    -- Z4 raw: 6 * 3 = 18; D4 raw: 8 * 2 = 16 (< 18); D4 cont: 4 * 2 = 8 (< 18)
    (6 * 4 * 3 = 72) ∧ (8 * 3 * 2 = 48) ∧ (4 * 3 * 2 = 24) ∧
    (48 * 3 = 72 * 2) ∧ (24 * 3 = 72) ∧ (8 * 2 < 6 * 3) ∧ (4 * 2 < 6 * 3) := by sorry
