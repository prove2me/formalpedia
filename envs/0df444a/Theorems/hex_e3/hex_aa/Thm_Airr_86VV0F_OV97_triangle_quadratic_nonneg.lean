-- Prove2me | Theorems.hex_e3.hex_aa.Thm_Airr_86VV0F_OV97_triangle_quadratic_nonneg
-- name    : Airr_86VV0F.OV97.triangle_quadratic_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:35:03.174225+00:00
-- url     : https://prove2.me/theorems/e3aaa853-e8e9-5c8c-9d27-4a2543c85063
-- title:
--   Triangle quadratic nonneg (ARR-2026-04C7MDBTPZ86VV0F)
-- statement:
--   Formalized theorem `Airr_86VV0F.OV97.triangle_quadratic_nonneg` from **Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrelated Hook-to-Permanent Bounds** (`ARR-2026-04C7MDBTPZ86VV0F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L762-L772

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.triangle_quadratic_nonneg (x y z : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hxy : z ≤ x + y) (hxz : y ≤ x + z) (hyz : x ≤ y + z) :
    0 ≤ 2 * (x * y) + 2 * (x * z) + 2 * (y * z) - x * x - y * y - z * z := by sorry
