-- Prove2me | Theorems.hex_e3.hex_c8.Thm_EigenvalueLocalizationRootGeometry_companion_matrix_gershgorin_cauchy_bridge
-- name    : EigenvalueLocalizationRootGeometry.companion_matrix_gershgorin_cauchy_bridge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:03:10.723833+00:00
-- url     : https://prove2.me/theorems/e3c8c1a9-cfc4-588d-9e97-7b9aa753817e
-- title:
--   Companion matrix gershgorin cauchy bridge: **Theorem 22** (`companion_matrix_gershgorin_cauchy_bridge`):
-- statement:
--   **Theorem 22** (`companion_matrix_gershgorin_cauchy_bridge`):
--       Exact Frobenius companion-matrix ROW Geršgorin-to-Cauchy localization bridge for ALL degrees
--       `d ≥ 1` (including `d = 1`, where the sole entry is `-a_0` with deleted row radius `0`):
--       for every row `i ∈ {1,...,d}` of `C_P` (equivalently column `i` of `C_P^T`),
--       (i) exact outer row Geršgorin reach:
--           `|C_P(i,i)| + R_i(C_P) = (if i = 1 then |a_0| else 1 + |a_{i-1}|)`;
--       (ii) whenever `|a_k| ≤ M` (`0 ≤ k < d`), `|C_P(i,i)| + R_i(C_P) ≤ 1 + M`, with strict
--            unit slack `|C_P(1,1)| + R_1(C_P) + 1 ≤ 1 + M` on row `1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `EigenvalueLocalizationRootGeometry.companion_matrix_gershgorin_cauchy_bridge` from `src/lean/EigenvalueLocalizationRootGeometry.lean` (`ARR-2026-3M8AWFEGVQ8A08AW`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Eigenvalue Localization, Matrix Spread, and Polynomial Root Geometry: Sharp Laguerre-Samuelson-Wolkowicz-Styan Trace Deficits, Brauer-Cassini Ovals and Os", AIRR.SCIENCE record ARR-2026-3M8AWFEGVQ8A08AW, https://airr.science/papers/ARR-2026-3M8AWFEGVQ8A08AW/ — src/lean/EigenvalueLocalizationRootGeometry.lean#L1332-L1443

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry

theorem EigenvalueLocalizationRootGeometry.companion_matrix_gershgorin_cauchy_bridge (a : Nat → Int) (M : Int) (d i : Nat)
    (hi1 : 1 ≤ i) (hid : i ≤ d) (hb : ∀ k, k < d → absInt (a k) ≤ M) :
    let reach := absInt (companionMat a d i i) + deletedRowRadius (companionMat a d) d i;
    reach = (if i = 1 then absInt (a 0) else 1 + absInt (a (i - 1))) ∧
    reach ≤ 1 + M ∧
    (i = 1 → reach + 1 ≤ 1 + M) := by sorry
