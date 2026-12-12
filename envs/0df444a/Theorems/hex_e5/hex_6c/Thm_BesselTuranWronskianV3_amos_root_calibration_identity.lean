-- Prove2me | Theorems.hex_e5.hex_6c.Thm_BesselTuranWronskianV3_amos_root_calibration_identity
-- name    : BesselTuranWronskianV3.amos_root_calibration_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:11:16.370864+00:00
-- url     : https://prove2.me/theorems/e56cbf01-627c-55a2-a144-92bfb9111b50
-- title:
--   Amos root calibration identity: (1.3) Exact Amos root calibration identity (unconditional over Int/R):
-- statement:
--   (1.3) Exact Amos root calibration identity (unconditional over Int/R):
--       For any a > 0, x > 0, s > 0 with s^2 = a^2 + x^2 (so U = x / (a + s)):
--         (i)   s > a (so U < x / (2a));
--         (ii)  Exact calibration 1/U - U = 2a / x  (cleared: (a + s)^2 - x^2 = 2*a*(a + s));
--         (iii) For any 0 < u < U (cleared: uN * (a + s) < x * uD),
--               strict calibration 1/u - u > 2a / x holds unconditionally!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselTuranWronskianV3.amos_root_calibration_identity` from `src/lean/BesselTuranWronskianV3.lean` (`ARR-2026-72G1SSCNNG8YDVC2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and Partial Global / Unconditional pi-Local", AIRR.SCIENCE record ARR-2026-72G1SSCNNG8YDVC2, https://airr.science/papers/ARR-2026-72G1SSCNNG8YDVC2/ (DOI: 10.5281/zenodo.24659578) — src/lean/BesselTuranWronskianV3.lean#L98-L137

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem BesselTuranWronskianV3.amos_root_calibration_identity (a x s uN uD : Int)
    (ha : 0 < a) (hx : 0 < x) (hs : 0 < s) (hsq : s * s = a * a + x * x)
    (huN : 0 < uN) (huD : 0 < uD) (hlt : uN * (a + s) < x * uD) :
    (a < s) ∧
    ((a + s) * (a + s) - x * x = 2 * a * (a + s)) ∧
    (2 * a * uN * uD < x * (uD * uD - uN * uN)) := by sorry
