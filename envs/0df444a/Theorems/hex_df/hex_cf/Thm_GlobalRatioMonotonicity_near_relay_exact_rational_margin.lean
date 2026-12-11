-- Prove2me | Theorems.hex_df.hex_cf.Thm_GlobalRatioMonotonicity_near_relay_exact_rational_margin
-- name    : GlobalRatioMonotonicity.near_relay_exact_rational_margin
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T19:26:23.349754+00:00
-- url     : https://prove2.me/theorems/dfcf032b-8535-56f5-a08a-f32a12d45c80
-- title:
--   Near relay exact rational margin: 22. Exact rational near-lane terminal margin (p >= 101/200)
-- statement:
--   22. Exact rational near-lane terminal margin (p >= 101/200).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GlobalRatioMonotonicity.near_relay_exact_rational_margin` from `lean/GlobalRatioMonotonicity.lean` (`ARR-2026-3CEWH763KG84B8TM`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Global Ratio Monotonicity for a Killed von Mises Bridge: Three-Block High-beta Relay, Certified Analytic Bounds, and Standalone Lean 4 Formalization", AIRR.SCIENCE record ARR-2026-3CEWH763KG84B8TM, https://airr.science/papers/ARR-2026-3CEWH763KG84B8TM/ — lean/GlobalRatioMonotonicity.lean#L276-L286

import Definitions.hex_ab.hex_10.Def_GlobalRatioMonotonicity_84B8TM

open GlobalRatioMonotonicity

theorem GlobalRatioMonotonicity.near_relay_exact_rational_margin :
    let qLo : Rat := 19 / 20
    let mainBudget : Rat := 1 / 20
    let rhoHi : Rat := 7 / 200
    let mirHi : Rat := 43 / 50
    let restHi : Rat := 1 / 100000
    let d1dHi : Rat := 1 + (1 : Rat) / 1000000000000000
    qLo - (d1dHi / (1 - rhoHi)) * mainBudget - d1dHi * mirHi - restHi =
      368403499999991201 / 9650000000000000000 := by sorry
