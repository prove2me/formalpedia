-- Prove2me | Theorems.hex_dd.hex_fd.Thm_BesselTuranWronskianV3_weighted_turan_exact_factorization
-- name    : BesselTuranWronskianV3.weighted_turan_exact_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T23:10:52.750376+00:00
-- url     : https://prove2.me/theorems/ddfdfef1-2ece-5d7f-9e2e-eb5c4c89c1a1
-- title:
--   Weighted turan exact factorization: (1.1) Exact cleared-denominator weighted Turan algebraic factorization:
-- statement:
--   (1.1) Exact cleared-denominator weighted Turan algebraic factorization:
--       Let u = uN / uD > 0, x = xN / xD > 0 (c = 1/x = xD / xN), and real m = mN / mD >= 1.
--       Eliminating 1/rho_{m-1} = u + 2mc and rho_{m+1} = 1/u - 2(m+1)c, the cleared numerator
--       of m(m+1) * (phi_{m+1} - phi_m) is:
--         Delta_m = m^2/u^2 - (m^2 - 1)(u + 2mc)^2 + m(m+2)(1/u - 2(m+1)c)^2 - (m+1)^2 u^2.
--       Clearing common positive denominator (uN^2 * uD^2 * xN^2 * mD^4), this theorem proves
--       EXACTLY over Int (valid over R by dividing by positive denominators):
--         Delta_m = 2 * m * (m + 1) * [ (S - 3*c) * (P - (2m + 1)*c) + (2m + 1) * c^2 ],
--       where S = u + 1/u and P = 1/u - u.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `BesselTuranWronskianV3.weighted_turan_exact_factorization` from `src/lean/BesselTuranWronskianV3.lean` (`ARR-2026-72G1SSCNNG8YDVC2`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Weighted Turán Unit-Step Monotonicity, Exact Wronskian-Chebyshev Factorization, Positive Bessel Integral Identities, and Partial Global / Unconditional pi-Local", AIRR.SCIENCE record ARR-2026-72G1SSCNNG8YDVC2, https://airr.science/papers/ARR-2026-72G1SSCNNG8YDVC2/ (DOI: 10.5281/zenodo.24659578) — src/lean/BesselTuranWronskianV3.lean#L19-L50

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem BesselTuranWronskianV3.weighted_turan_exact_factorization (mN mD uN uD xN xD : Int) :
    let m2 := mN * mN
    let md2 := mD * mD
    let u2 := uN * uN
    let ud2 := uD * uD
    let x2 := xN * xN
    -- Cleared terms with common denominator (mD^2 * uN^2 * uD^2 * xN^2):
    -- Wait: clear m^2/u^2 -> mN^2 * uD^4 * xN^2 (scaled by uD^2 * uN^2 * xN^2 * mD^2)
    -- Use homogeneous cleared variables: U = uN * xN * mD, V = uD * xN * mD, C = uN * uD * xD * mD
    -- Better: express directly in cleared (a, b, r) with m = mN/mD, u = uN/uD, c = xD/xN:
    -- Multiply entire identity by (mD^4 * uN^2 * uD^2 * xN^2):
    let term1 := m2 * md2 * (ud2 * ud2) * x2
    let term2 := (m2 - md2) * u2 * (uN * mD * xN + 2 * mN * uD * xD) * (uN * mD * xN + 2 * mN * uD * xD)
    let term3 := mN * (mN + 2 * mD) * ud2 * (uD * mD * xN - 2 * (mN + mD) * uN * xD) *
                   (uD * mD * xN - 2 * (mN + mD) * uN * xD)
    let term4 := (mN + mD) * (mN + mD) * md2 * (u2 * u2) * x2
    let deltaCleared := term1 - term2 + term3 - term4
    let Sminus3c := (u2 + ud2) * xN - 3 * uN * uD * xD
    let Pminus2m1c := (ud2 - u2) * xN * mD - (2 * mN + mD) * uN * uD * xD
    let rhsCleared := 2 * mN * (mN + mD) * mD *
        (Sminus3c * Pminus2m1c + (2 * mN + mD) * (uN * uD * xD) * (uN * uD * xD))
    deltaCleared = rhsCleared := by sorry
