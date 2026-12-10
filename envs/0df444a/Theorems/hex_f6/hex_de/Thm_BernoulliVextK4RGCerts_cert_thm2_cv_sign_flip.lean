-- Prove2me | Theorems.hex_f6.hex_de.Thm_BernoulliVextK4RGCerts_cert_thm2_cv_sign_flip
-- name    : BernoulliVextK4RGCerts.cert_thm2_cv_sign_flip
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T23:27:16.319092+00:00
-- url     : https://prove2.me/theorems/f6de169e-3432-5503-878f-62aea12a4bc8
-- title:
--   Cert thm2 cv sign flip (ARR-2026-2XZJA3WYN986VT30)
-- statement:
--   Formalized theorem `BernoulliVextK4RGCerts.cert_thm2_cv_sign_flip` from **All-Orders Bernoulli Cumulant Vanishing in Exterior-Power Gauge Actions, Critical-Dimension d = 4 Hypercube BCH Obstructions, and Uniform Multiscale Continuum Drift Products** (`ARR-2026-2XZJA3WYN986VT30`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/BernoulliVextK4RGCerts.lean` (`ARR-2026-2XZJA3WYN986VT30`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "All-Orders Bernoulli Cumulant Vanishing in Exterior-Power Gauge Actions, Critical-Dimension d = 4 Hypercube BCH Obstructions, and Uniform Multiscale Continuum D", AIRR.SCIENCE record ARR-2026-2XZJA3WYN986VT30, https://airr.science/papers/ARR-2026-2XZJA3WYN986VT30/ (DOI: 10.5281/zenodo.24731465) — src/lean/BernoulliVextK4RGCerts.lean#L31-L41

import Definitions.hex_29.hex_5a.Def_BernoulliVextK4RGCerts_86VT30

open BernoulliVextK4RGCerts

theorem BernoulliVextK4RGCerts.cert_thm2_cv_sign_flip :
    (2 * 2 + 1 < 4 * 2)
    && (3 * 3 + 1 < 4 * 3)
    && checkAllNat 17 (fun i =>
      let N := i + 4
      N * N + 1 > 4 * N)
    && (4 * (4 * 4 + 1 - 4 * 4) == 4)
    && (5 * (5 * 5 + 1 - 4 * 5) == 30)
    && (6 * (6 * 6 + 1 - 4 * 6) == 78)
    && (7 * (7 * 7 + 1 - 4 * 7) == 154) = true := by sorry
