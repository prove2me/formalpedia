-- Prove2me | Theorems.hex_f7.hex_65.Thm_Airr_86VV0F_OV97_plucker_projection_domination
-- name    : Airr_86VV0F.OV97.plucker_projection_domination
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:36:37.540486+00:00
-- url     : https://prove2.me/theorems/f765b641-ecda-5727-bec4-96da02a509ca
-- title:
--   Plucker projection domination (ARR-2026-04C7MDBTPZ86VV0F)
-- statement:
--   Formalized theorem `Airr_86VV0F.OV97.plucker_projection_domination` from **Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrelated Hook-to-Permanent Bounds** (`ARR-2026-04C7MDBTPZ86VV0F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L774-L796

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.plucker_projection_domination (U V W x y z : Int)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hU : 2 * x ≤ U) (hV : 2 * y ≤ V) (hW : 2 * z ≤ W)
    (hxy : z ≤ x + y) (hxz : y ≤ x + z) (hyz : x ≤ y + z) :
    8 * (x * x + y * y + z * z) ≤
      4 * (x * x + y * y + z * z) + 2 * (U * V + U * W + V * W) := by sorry
