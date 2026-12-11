-- Prove2me | Theorems.hex_fb.hex_43.Thm_CptpJordanHealingGoldilocksMlsi_thm29_codimension2_detuning_anisotropy
-- name    : CptpJordanHealingGoldilocksMlsi.thm29_codimension2_detuning_anisotropy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T01:59:58.539431+00:00
-- url     : https://prove2.me/theorems/fb4391e9-9ee9-5203-a24e-ec0ea302a451
-- title:
--   Thm29 codimension2 detuning anisotropy: Theorem 29: Exact Codimension-2 Healing Stability Criterion in N >= 3:
-- statement:
--   Theorem 29: Exact Codimension-2 Healing Stability Criterion in N >= 3:
--       for detunings (dd2, dp2) around (wd2, wp2) = (1, 1) with g > 0, H_inf remains
--       isotropic iff dd2 = 0 AND dp2 = 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CptpJordanHealingGoldilocksMlsi.thm29_codimension2_detuning_anisotropy` from `lean/CptpJordanHealingGoldilocksMlsi.lean` (`ARR-2026-3DZBMDE76W9P1ADE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact CPTP Jordan-Anomaly Cancellation, Second-Order Frechet-Petz Affine Curvature with Rational Goldilocks Metric Inversion, and the Exact N=2/N=3/N>=4 Mixed-T", AIRR.SCIENCE record ARR-2026-3DZBMDE76W9P1ADE, https://airr.science/papers/ARR-2026-3DZBMDE76W9P1ADE/ — lean/CptpJordanHealingGoldilocksMlsi.lean#L336-L349

import Definitions.hex_64.hex_e3.Def_CptpJordanHealingGoldilocksMlsi_9P1ADE

open CptpJordanHealingGoldilocksMlsi

theorem CptpJordanHealingGoldilocksMlsi.thm29_codimension2_detuning_anisotropy (N g dd2 dp2 : Int)
    (hN : N ≥ 3) (hg : g > 0) :
    (hInfCross4 N g (1 + dd2) (1 + dp2) = hInfRad4 N g ∧
     hInfPerp4 N g (1 + dp2) = hInfRad4 N g) ↔ (dd2 = 0 ∧ dp2 = 0) := by sorry
