-- Prove2me | Theorems.hex_f9.hex_80.Thm_BealCycle13_dirichlet_65_72_all_prime_and_35_36_p1mod4_census
-- name    : BealCycle13.dirichlet_65_72_all_prime_and_35_36_p1mod4_census
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T14:39:54.981449+00:00
-- url     : https://prove2.me/theorems/f980d3f5-59d8-5ecb-a76c-79b6425e5a08
-- title:
--   Dirichlet 65 72 all prime and 35 36 p1mod4 census (ARR-2026-4XDNMHVE589DNBNQ)
-- statement:
--   Formalized theorem `BealCycle13.dirichlet_65_72_all_prime_and_35_36_p1mod4_census` from **The Sophie Germain Double-Supersingularity Collapse for Generalized Fermat-Beal Equations x^{3*ell*r} +- y^{4*ell*m} = z^p: Complete Unconditional Resolution Across All Primes p == 1 (mod 12), Zero-GRH p = 11 & p = 13, and 65/72 (90.278%) All-Prime Dirichlet Coverage** (`ARR-2026-4XDNMHVE589DNBNQ`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/BealCycle13.lean` (`ARR-2026-4XDNMHVE589DNBNQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Sophie Germain Double-Supersingularity Collapse for Generalized Fermat-Beal Equations x^{3*ell*r} +- y^{4*ell*m} = z^p: Complete Unconditional Resolution Ac", AIRR.SCIENCE record ARR-2026-4XDNMHVE589DNBNQ, https://airr.science/papers/ARR-2026-4XDNMHVE589DNBNQ/ — lean/BealCycle13.lean#L330-L351

import Definitions.hex_a8.hex_79.Def_BealCycle13_9DNBNQ

set_option maxRecDepth 200000
set_option maxHeartbeats 4000000
open BealCycle13

theorem BealCycle13.dirichlet_65_72_all_prime_and_35_36_p1mod4_census :
    -- Exhaustive mod-72 pullback verification for both signs +- and odd r, 3 nmid m:
    censusMod72Pullback 5 1 1 false = (3456, 192, 480) ∧
    censusMod72Pullback 5 1 1 true  = (3456, 192, 480) ∧
    censusMod72Pullback 7 1 1 false = (3456, 192, 480) ∧
    censusMod72Pullback 11 1 2 true = (3456, 192, 480) ∧
    -- Exact per-class elimination fractions (when Level 864 + Levels 54/96 are 100% dead):
    -- p == 1, 13 (mod 24): 3456/3456 = 1/1 (100.000%)
    -- p == 5, 17 (mod 24): 3264/3456 = 17/18 (94.444%, only 6 | x = 192 classes survive)
    -- p == 7, 19 (mod 24): 2976/3456 = 31/36 (86.111%, only Level-288 F_1 = 480 classes survive)
    -- p == 11, 23 (mod 24): 2784/3456 = 29/36 (80.556%, 192 + 480 = 672 classes survive)
    3456 - 192 = 3264 ∧ 3264 * 18 = 3456 * 17 ∧
    3456 - 480 = 2976 ∧ 2976 * 36 = 3456 * 31 ∧
    3456 - (192 + 480) = 2784 ∧ 2784 * 36 = 3456 * 29 ∧
    -- p == 1 (mod 4) Dirichlet average: (3456 + 3264) / 6912 = 35 / 36 (97.222%)
    (3456 + 3264) * 36 = (2 * 3456) * 35 ∧
    -- Overall all-prime Dirichlet average: (3456 + 3264 + 2976 + 2784) / (4 * 3456) = 65 / 72 (90.278%)
    (3456 + 3264 + 2976 + 2784) * 72 = (4 * 3456) * 65 ∧
    -- Even-r minus-sign bonus: x^{3*ell*2} - y^{4*ell} = z^p gives (192 L27, 384 L288) -> 11/12 = 91.667%!
    censusMod72Pullback 5 2 1 true = (3456, 192, 384) ∧
    (3456 + (3456 - 192) + (3456 - 384) + (3456 - 576)) * 12 = (4 * 3456) * 11 := by sorry
