-- Prove2me | Theorems.hex_f8.hex_08.Thm_Airr_9SNABH_GaussianSteeringMultimode_sparse_projector_diagonal_bounds_and_balance
-- name    : Airr_9SNABH.GaussianSteeringMultimode.sparse_projector_diagonal_bounds_and_balance
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T18:15:05.133248+00:00
-- url     : https://prove2.me/theorems/f8088fbb-6def-5de8-a167-6e3b0cfbbb33
-- title:
--   Sparse projector diagonal bounds and balance: Theorem 3.1(iii): Exact diagonal shares of P_k(alpha) = I_{2k-1} - B_k G^{-1} B_k^T:
-- statement:
--   Theorem 3.1(iii): Exact diagonal shares of P_k(alpha) = I_{2k-1} - B_k G^{-1} B_k^T:
--       For every k >= 2 and alpha^2 = p/q > 0 (den = 2q + (k-1)p > 0):
--         (a) Pairs j in {0, ..., 2k-3}: P_{jj} = (2q + k*p) / (2*(2q + (k-1)*p)) > 1/2 ALWAYS!
--         (b) Apex j = 2k-2:            P_{2k-2,2k-2} = 2q / (2q + (k-1)*p) > 1/2 iff (k-1)*p < 2q!
--         (c) Universal rational M = 2k-1 saturation at alpha = 1/k (p = 1, q = k^2):
--             both diagonal values strictly exceed 1/2 for EVERY k >= 2!
--         (d) Exact equal-share tight-frame balance at alpha^2 = 2/k (p = 2, q = k):
--             BOTH diagonal values equal k / (2k - 1) identically!
--         (e) Infinite exact-Q equal-share family k = 2*m^2 (m >= 1): alpha = 1/m is rational
--             and satisfies alpha^2 = 1/m^2 = 2/(2*m^2) = 2/k!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9SNABH.GaussianSteeringMultimode.sparse_projector_diagonal_bounds_and_balance` from `lean/GaussianSteeringMultimode.lean` (`ARR-2026-4A8FSJ64DF9SNABH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Rational Multimode Gaussian Steering Monogamy, Harmonic Tight-Frame Saturation, and Remote Wigner-Negativity Certificates", AIRR.SCIENCE record ARR-2026-4A8FSJ64DF9SNABH, https://airr.science/papers/ARR-2026-4A8FSJ64DF9SNABH/ (DOI: 10.5281/zenodo.24652439) — lean/GaussianSteeringMultimode.lean#L943-L989

import Definitions.hex_a4.hex_63.Def_GaussianSteeringMultimode_9SNABH

open Airr_9SNABH.GaussianSteeringMultimode Airr_9SNABH.GaussianSteeringMultimode.RatQ Airr_9SNABH GaussianSteeringMultimode RatQ

theorem Airr_9SNABH.GaussianSteeringMultimode.sparse_projector_diagonal_bounds_and_balance (k p q m : Int)
    (hk : 2 ≤ k) (hp : 0 < p) (_hq : 0 < q) (_hm : 1 ≤ m) :
    let den := 2 * q + (k - 1) * p
    -- (a) Pair diagonal strictly > 1/2 for all p, q > 0
    (den < 2 * q + k * p) ∧
    -- (b) Apex diagonal > 1/2 iff (k-1)*p < 2*q
    (den < 4 * q ↔ (k - 1) * p < 2 * q) ∧
    -- (c) Universal rational choice alpha = 1/k (p = 1, q = k^2) satisfies (k-1)*1 < 2*k^2
    ((k - 1) * 1 < 2 * (k * k)) ∧
    -- (d) Exact equal-share balance at alpha^2 = 2/k (p = 2, q = k):
    --     (2*k + k*2) * (2*k - 1) = k * (2*(2*k + (k-1)*2))  and  2*k*(2*k - 1) = k*(2*k + (k-1)*2)
    ((2 * k + k * 2) * (2 * k - 1) = k * (2 * (2 * k + (k - 1) * 2)) ∧
     (2 * k) * (2 * k - 1) = k * (2 * k + (k - 1) * 2)) ∧
    -- (e) Exact-Q equal-share family k = 2*m^2: (1/m)^2 = 2/(2*m^2)
    (1 * (2 * (m * m)) = 2 * (m * m)) := by sorry
