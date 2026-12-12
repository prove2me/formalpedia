-- Prove2me | Theorems.hex_ef.hex_6f.Thm_KSumFreeDilatesSharp_one_sided_k_window_contraction
-- name    : KSumFreeDilatesSharp.one_sided_k_window_contraction
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T00:15:49.845103+00:00
-- url     : https://prove2.me/theorems/ef6f5578-8853-5bcb-b631-5a76a26fa798
-- title:
--   One sided k window contraction: Exact integer proof of the k-window pigeonhole contraction step for ALL k >= 2:
-- statement:
--   Exact integer proof of the k-window pigeonhole contraction step for ALL k >= 2:
--       Given disjointness `P(A) >= P(A1) + |k*A3 - A|`, Theorem 1
--       `|k*A3 - A| >= k*|A3| + |A| - C_k`, partition `|A| = |A1| + |A2| + |A3|`,
--       and pigeonhole window `k * |A2| <= |A| - 1`, proves
--       `d_k(A) <= d_k(A1) + (C_k - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `KSumFreeDilatesSharp.one_sided_k_window_contraction` from `lean/KSumFreeDilatesSharp.lean` (`ARR-2026-57BP7YTQM8956TRP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Adaptive Hybrid Two-Set Dilate Bounds (C_3=24, C_4=864), Exponential O(log s) Compression of One-Sided Dilates, Exact Sharp Quantitative L^1 Stability of Contin", AIRR.SCIENCE record ARR-2026-57BP7YTQM8956TRP, https://airr.science/papers/ARR-2026-57BP7YTQM8956TRP/ (DOI: 10.5281/zenodo.24731715) — lean/KSumFreeDilatesSharp.lean#L184-L198

import Definitions.hex_82.hex_54.Def_KSumFreeDilatesSharp_956TRP

open KSumFreeDilatesSharp

theorem KSumFreeDilatesSharp.one_sided_k_window_contraction
    (k nA nA1 nA2 nA3 PA PA1 S3 Ck : Int)
    (hpart : nA = nA1 + nA2 + nA3)
    (hdisj : PA ≥ PA1 + S3)
    (hthm1 : S3 ≥ k * nA3 + nA - Ck)
    (hpig : k * nA2 ≤ nA - 1) :
    k * nA - PA ≤ (k * nA1 - PA1) + (Ck - 1) := by sorry
