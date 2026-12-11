-- Prove2me | Theorems.hex_ee.hex_3a.Thm_Airr_9EWV0P_Width3TowardsThird_thm34_bernstein_pos_comb
-- name    : Airr_9EWV0P.Width3TowardsThird.thm34_bernstein_pos_comb
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T13:26:43.179398+00:00
-- url     : https://prove2.me/theorems/ee3aa388-ea15-51ea-8e2a-7f66075522f0
-- title:
--   Thm34 bernstein pos comb: Theorem 34: Strictly positive weighted sum over a non-empty Bernstein partition of unity is > 0
-- statement:
--   Theorem 34: Strictly positive weighted sum over a non-empty Bernstein partition of unity is > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9EWV0P.Width3TowardsThird.thm34_bernstein_pos_comb` from `lean/Width3TowardsThird.lean` (`ARR-2026-068GXSW5JW9EWV0P`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Proving Kislitsyn's Exact 1/3-2/3 Conjecture Across Eight of Eleven Width-3 Regimes and Breaking the 31/100 Barrier via the c_1-Blocking Dichotomy and Telescopi", AIRR.SCIENCE record ARR-2026-068GXSW5JW9EWV0P, https://airr.science/papers/ARR-2026-068GXSW5JW9EWV0P/ — lean/Width3TowardsThird.lean#L600-L636

import Definitions.hex_57.hex_63.Def_Width3TowardsThird_9EWV0P

open Airr_9EWV0P.Width3TowardsThird Airr_9EWV0P.Width3TowardsThird.Q Airr_9EWV0P Width3TowardsThird Q

theorem Airr_9EWV0P.Width3TowardsThird.thm34_bernstein_pos_comb : ∀ (ws cs : List Int),
    (∀ w ∈ ws, 0 ≤ w) →
    (∀ c ∈ cs, 0 < c) →
    (0 < ws.foldl (· + ·) 0) →
    ws.length = cs.length →
    0 < (List.zipWith (· * ·) ws cs).foldl (· + ·) 0 := by sorry
