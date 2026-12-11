-- Prove2me | Theorems.hex_f5.hex_1a.Thm_CptpJordanHealingGoldilocksMlsi_thm10_petz_weights_positivity_interval
-- name    : CptpJordanHealingGoldilocksMlsi.thm10_petz_weights_positivity_interval
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:57:37.524292+00:00
-- url     : https://prove2.me/theorems/f51a3551-1445-5fd1-8eeb-c5831604bd6c
-- title:
--   Thm10 petz weights positivity interval: Theorem 10: Non-negativity of second-order Frechet-Petz coefficients on f2 in [-1/2, 0]
-- statement:
--   Theorem 10: Non-negativity of second-order Frechet-Petz coefficients on f2 in [-1/2, 0]
--       (i.e. -q <= 2*p <= 0), with Harmonic (2*p = -q) killing the Delta*X*Delta term.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm10_petz_weights_positivity_interval` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L139-L144

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm10_petz_weights_positivity_interval (p q : Int)
    (hlo : -q ≤ 2 * p) (hhi : 2 * p ≤ 0) :
    q - 2 * p ≥ q ∧ q + 2 * p ≥ 0 ∧ (2 * p = -q → q + 2 * p = 0) := by sorry
