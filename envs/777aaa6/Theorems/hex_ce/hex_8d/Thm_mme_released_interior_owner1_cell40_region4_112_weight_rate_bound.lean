-- Prove2me | Theorems.hex_ce.hex_8d.Thm_mme_released_interior_owner1_cell40_region4_112_weight_rate_bound
-- name    : mme_released_interior_owner1_cell40_region4_112_weight_rate_bound
-- status  : Proved
-- author  : @Robertboy18
-- created : 2026-09-24T11:19:26.918989+00:00
-- url     : https://prove2.me/theorems/ce8db4b9-b4ae-4a98-8b90-a9f952e4524f
-- title:
--   Released owner 1 cell 40 region 4 has certified 112 child rates
-- statement:
--   The integer child parameter is checked against the actual released recipe for every admissible 112 split. Rational logarithm intervals certify the complete entropy and matrix-dimension rate at tau = 3952233 / 5000000. Physical aggregation, positive losses, and the main exponent theorem remain separate obligations.
-- source:
--   Released exact child parameters and the physical 112 extraction rate.

import Theorems.hex_51.hex_48.Thm_mme_rational_112_weight_rate_certificate
import Theorems.hex_b4.hex_83.Thm_mme_rational_log_series_certificate
import Definitions.hex_ff.hex_7f.Def_mme_released_interior_integer_profiles
open scoped BigOperators
open MME MME.RegionRate MME.MoreAsymmetryExactSeed

theorem mme_released_interior_owner1_cell40_region4_112_weight_rate_bound
    (c : ReleasedInterior.Split 40) (z : Fin 3)
    (hshape : ∀ i : Fin 3, (c.val i).val = if i = z then 2 else 1) :
    let q : ℝ := ((((((ReleasedInterior.seed 1 40).children.find?
      (fun a => a.1 == 4 && a.2.1 == ReleasedInterior.sourceShape 1 c)).getD
        (0, [], 0)).2.2)) : ℝ) / denominator
    (((![36249640627000, 36077370863541, 36077370863541] : Fin 3 → ℕ) z : ℝ) / 1000000000000) ≤
      4 * (entropy ![q, q, 1 - 2 * q] + 2 * Real.log 2) +
        24 * (1 - q) * (3952233 / 5000000 : ℝ) * Real.log 5 := by sorry
