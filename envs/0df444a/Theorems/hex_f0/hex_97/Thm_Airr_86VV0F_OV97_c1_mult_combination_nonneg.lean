-- Prove2me | Theorems.hex_f0.hex_97.Thm_Airr_86VV0F_OV97_c1_mult_combination_nonneg
-- name    : Airr_86VV0F.OV97.c1_mult_combination_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T16:34:09.977234+00:00
-- url     : https://prove2.me/theorems/f09758cc-4a1b-500a-a15e-09d2acfc114a
-- title:
--   C1 mult combination nonneg (ARR-2026-04C7MDBTPZ86VV0F)
-- statement:
--   Formalized theorem `Airr_86VV0F.OV97.c1_mult_combination_nonneg` from **Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrelated Hook-to-Permanent Bounds** (`ARR-2026-04C7MDBTPZ86VV0F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/OV97HermiteBiehlerPluckerAsymptotics.lean` (`ARR-2026-04C7MDBTPZ86VV0F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Boundary Hermite-Biehler Positivity, Even-Index lambda_1 >= 4m Obstructions, Repeated-Eigenvalue and Rank-<=2 Dominance for d_(2,2), and Exact All-n Equicorrela", AIRR.SCIENCE record ARR-2026-04C7MDBTPZ86VV0F, https://airr.science/papers/ARR-2026-04C7MDBTPZ86VV0F/ — lean/OV97HermiteBiehlerPluckerAsymptotics.lean#L542-L545

import Definitions.hex_29.hex_3a.Def_OV97HermiteBiehlerPluckerAsymptotics_86VV0F

open Airr_86VV0F.OV97 Airr_86VV0F.OV97.GInt Airr_86VV0F OV97 GInt

theorem Airr_86VV0F.OV97.c1_mult_combination_nonneg (m21 m3 tYD tD : Int)
    (hm21 : 0 ≤ m21) (hm3 : 0 ≤ m3) (hYD : 0 ≤ tYD) (hD : 0 ≤ tD) :
    0 ≤ m21 * tYD + 2 * m3 * tD := by sorry
