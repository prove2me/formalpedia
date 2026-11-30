-- Prove2me | Theorems.hex_dd.hex_96.Thm_mme_released_interior_owner0_cell20_region2_112_weight_rate_bound
-- name    : mme_released_interior_owner0_cell20_region2_112_weight_rate_bound
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T06:44:44.440333+00:00
-- url     : https://prove2.me/theorems/dd96cc43-6b8a-4d55-8a18-8689d21c9a3c
-- title:
--   Released owner 0 cell 20 region 2 has certified 112 child rates
-- statement:
--   The integer child parameter is checked against the actual released recipe for every admissible 112 split. Rational logarithm intervals certify the complete entropy and matrix-dimension rate at tau = 3952233 / 5000000. Physical aggregation, positive losses, and the main exponent theorem remain separate obligations.
-- source:
--   Released exact child parameters and the physical 112 extraction rate.

import Theorems.hex_51.hex_48.Thm_mme_rational_112_weight_rate_certificate
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed

theorem mme_released_interior_owner0_cell20_region2_112_weight_rate_bound
    (c : ReleasedInterior.Split 20) (z : Fin 3)
    (hshape : ∀ i : Fin 3, (c.val i).val = if i = z then 2 else 1) :
    let q : ℝ := ((((((ReleasedInterior.seed 0 20).children.find?
      (fun a => a.1 == 2 && a.2.1 == ReleasedInterior.sourceShape 0 c)).getD
        (0, [], 0)).2.2)) : ℝ) / denominator
    (((![36249056140586, 36249639249811, 36077370863541] : Fin 3 → ℕ) z : ℝ) / 1000000000000) ≤
      4 * (entropy ![q, q, 1 - 2 * q] + 2 * Real.log 2) +
        24 * (1 - q) * (3952233 / 5000000 : ℝ) * Real.log 5 := by sorry
