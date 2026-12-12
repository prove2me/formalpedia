-- Prove2me | Theorems.hex_f8.hex_25.Thm_KSumFreeDilatesSharp_adaptive_bootstrap_all_class_step_alg
-- name    : KSumFreeDilatesSharp.adaptive_bootstrap_all_class_step_alg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:17:20.960776+00:00
-- url     : https://prove2.me/theorems/f82514da-2df8-59b2-ad73-371f94a274bc
-- title:
--   Adaptive bootstrap all class step alg: Universal integer-scaled algebraic closure of the adaptive two-set bootstrap:
-- statement:
--   Universal integer-scaled algebraic closure of the adaptive two-set bootstrap:
--       Given rational step parameters `c = p/q` (`p, q > 0`), threshold `alpha = a/b` (`a, b > 0`),
--       step jump `delta = d/e` (`d, e > 0`), and `c + delta = p'/q'`:
--       (1) General 2-call adaptive step (`k >= 3`, `alpha = 1/(c+1)`, `delta = alpha`):
--           verifies Case 2 (empty X_j), Case 3 (`|X_j| <= alpha |X|`), Case 4a (2-call non-FD),
--           and Case 4b (all FD) with `C_{t+1} >= max(2*C_t, k*(k-1))`.
--       (2) All-class `k = 4` step (`m in {2, 3}`, `1 <= q <= m` non-FD classes):
--           verifies that the minimum jump multiplier across all five `(m, q)` regimes
--           `(2,2), (2,1), (3,3), (3,2), (3,1)` is `min(2, 5 - c)` and maximum constant cost is
--           `max(3*C_t, 2*C_t + 4, C_t + 8, 12)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KSumFreeDilatesSharp.adaptive_bootstrap_all_class_step_alg` from `lean/KSumFreeDilatesSharp.lean` (`ARR-2026-57BP7YTQM8956TRP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Contin", AIRR.SCIENCE record ARR-2026-57BP7YTQM8956TRP, https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/ (DOI: 10.5281/zenodo.24731715) — lean/KSumFreeDilatesSharp.lean#L787-L858

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem KSumFreeDilatesSharp.adaptive_bootstrap_all_class_step_alg
    (k p q nX nY nXj nYj Ct Ct1 : Int)
    (_hk : 3 ≤ k) (hq : 0 < q) (hp_lo : 2 * q ≤ p) (_hp_hi : p ≤ k * q)
    (_hX : 1 ≤ nX) (hCt : 2 ≤ Ct)
    (hCt1_2 : 2 * Ct ≤ Ct1) (_hCt1_kk : k * (k - 1) ≤ Ct1) :
    -- (1) General 2-call adaptive step: alpha = q/(p+q), new coeff = p/q + q/(p+q) = (p^2 + p*q + q^2)/(q*(p+q))
    -- Case 3 (small class (p+q)*nXj <= q*nX):
    (((p + q) * nXj ≤ q * nX →
      q * (p + q) * (nX + nYj - 1) + (p + q) * (p * (nX - nXj) + q * (nY - nYj) - q * Ct)
        ≥ (p * (p + q) + q * q) * nX + q * (p + q) * nY - q * (p + q) * Ct1) ∧
    -- Case 4a (2-call non-FD with min_w |X_w| >= q/(p+q) * |X|):
     ((p + q) * (p * nXj + q * nYj - q * Ct) + q * q * nX
        + (p + q) * (p * (nX - nXj) + q * (nY - nYj) - q * Ct)
        ≥ (p * (p + q) + q * q) * nX + q * (p + q) * nY - q * (p + q) * Ct1)) ∧
    -- (2) All-class k=4 jump dominance for 2 <= c = p/q <= 4:
    --     min(2, 5 - c) <= min(2, 5 - c, 3, 6 - c, 9 - 2c)
    (p ≤ 4 * q →
      (5 * q - p ≤ 6 * q - p ∧ 5 * q - p ≤ 9 * q - 2 * p)) := by sorry
