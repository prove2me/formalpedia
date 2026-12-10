-- Prove2me | Theorems.hex_fc.hex_35.Thm_FiniteFreeOttoVillani_jacobi_spectral_gap_gt_curvature
-- name    : FiniteFreeOttoVillani.jacobi_spectral_gap_gt_curvature
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T17:55:35.618231+00:00
-- url     : https://prove2.me/theorems/fc354cbc-8106-51c0-b0c9-0c22abbec68d
-- title:
--   Jacobi spectral gap gt curvature: (18) Jacobi local spectral gap (k = 1) minus global curvature kappa_Jac:
-- statement:
--   (18) Jacobi local spectral gap (k = 1) minus global curvature kappa_Jac:
--       4*lambda_min - 4*kappa_Jac = 2*d - 2 + (p - q)^2 + (p^2 + q^2 - 4)!
--       Check: 2*(2d + p^2 - 1 + q^2 - 1) - ((p+q)^2 + 2(d-1))
--            = 4d + 2p^2 + 2q^2 - 4 - (p^2 + 2pq + q^2) - 2d + 2
--            = 2d - 2 + (p - q)^2! Wait: 2p^2+2q^2 - (p^2+2pq+q^2) = (p-q)^2 EXACTLY!!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FiniteFreeOttoVillani.jacobi_spectral_gap_gt_curvature` from `lean/FiniteFreeOttoVillani.lean` (`ARR-2026-58NC385TXN8CDT3H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Finite Free Otto-Villani Theory: Exact Transport-Entropy, Log-Sobolev, HWI, and Vieta-Sturm-Liouville Spectral Curvature Inequalities Across Classical Weyl Cham", AIRR.SCIENCE record ARR-2026-58NC385TXN8CDT3H, https://airr.science/papers/ARR-2026-58NC385TXN8CDT3H/ — lean/FiniteFreeOttoVillani.lean#L256-L267

theorem FiniteFreeOttoVillani.jacobi_spectral_gap_gt_curvature (d p q : Int) :
    2 * (2 * d + (p * p - 1) + (q * q - 1)) - ((p + q) * (p + q) + 2 * (d - 1))
      = 2 * (d - 1) + (p - q) * (p - q) := by sorry
