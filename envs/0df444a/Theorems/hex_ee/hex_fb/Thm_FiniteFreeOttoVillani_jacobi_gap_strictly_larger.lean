-- Prove2me | Theorems.hex_ee.hex_fb.Thm_FiniteFreeOttoVillani_jacobi_gap_strictly_larger
-- name    : FiniteFreeOttoVillani.jacobi_gap_strictly_larger
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:56:29.083696+00:00
-- url     : https://prove2.me/theorems/eefb25b3-d2e1-59d8-becc-248bbf53f647
-- title:
--   Jacobi gap strictly larger: (19) Strict positivity of the Jacobi gap excess for ALL d >= 2 and ALL real p, q > 0
-- statement:
--   (19) Strict positivity of the Jacobi gap excess for ALL d >= 2 and ALL real p, q > 0
--       (i.e. ALL a = p^2 - 1 > -1, b = q^2 - 1 > -1): 4 * lambda_min > 4 * kappa_Jac!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.jacobi_gap_strictly_larger` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L269-L275

theorem FiniteFreeOttoVillani.jacobi_gap_strictly_larger (d p q : Int) (hd : 2 ≤ d) :
    (p + q) * (p + q) + 2 * (d - 1) < 2 * (2 * d + (p * p - 1) + (q * q - 1)) := by sorry
