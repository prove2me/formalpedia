-- Prove2me | Theorems.hex_f7.hex_f6.Thm_EigenvalueLocalizationRootGeometry_cauchy_geometric_radius_deficit_all_d
-- name    : EigenvalueLocalizationRootGeometry.cauchy_geometric_radius_deficit_all_d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:01:47.761214+00:00
-- url     : https://prove2.me/theorems/f7f6e641-8ae1-545f-a6ab-3aeeacf06393
-- title:
--   Cauchy geometric radius deficit all d: **Theorem 19** (`cauchy_geometric_radius_deficit_all_d`):
-- statement:
--   **Theorem 19** (`cauchy_geometric_radius_deficit_all_d`):
--       Exact all-degree `d : Nat` Cauchy (1829) root-radius geometric-series deficit identity:
--       for `M > 0`, `R_C = 1 + M`, and any coefficients `|a_k| ≤ M` (`0 ≤ k < d`),
--       (i) `M * sum0 (fun k => R_C ^ k) d = R_C ^ d - 1`, so `R_C ^ d - M * sum0 (R_C ^ k) = 1 > 0`
--           (and cleared by `M = R_C - 1`: `(R_C - 1)*R_C^d - M*(R_C^d - 1) = M > 0`);
--       (ii) `sum0 (fun k => |a k| * R_C ^ k) d < R_C ^ d`, proving every root satisfies `|z| < 1 + M`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EigenvalueLocalizationRootGeometry.cauchy_geometric_radius_deficit_all_d` from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L1182-L1212

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.cauchy_geometric_radius_deficit_all_d (a : Nat → Int) (M : Int) (d : Nat)
    (hM : 0 < M) (hb : ∀ k, k < d → absInt (a k) ≤ M) :
    let R := 1 + M;
    (R - 1) * R ^ d - M * (R ^ d - 1) = M ∧
    M * sum0 (fun k => R ^ k) d = R ^ d - 1 ∧
    sum0 (fun k => absInt (a k) * R ^ k) d < R ^ d := by sorry
