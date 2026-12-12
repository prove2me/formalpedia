-- Prove2me | Theorems.hex_ef.hex_fa.Thm_HarmonicFrameUncertainty_all_r_nikolskii_ratio_two_sided
-- name    : HarmonicFrameUncertainty.all_r_nikolskii_ratio_two_sided
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:39:49.679641+00:00
-- url     : https://prove2.me/theorems/effa8690-3421-51d1-ac15-28620f06f19a
-- title:
--   All r nikolskii ratio two sided: **Theorem 12 (Universal All-r, All-M Two-Sided Nikolskii-vs-Bernstein Ratio Sandwich, Theorem 3.1(a)).**
-- statement:
--   **Theorem 12 (Universal All-r, All-M Two-Sided Nikolskii-vs-Bernstein Ratio Sandwich, Theorem 3.1(a)).**
--   For EVERY `r >= 1` and EVERY `M >= 0`, writing `B_{M,r}^2 / C_{M,r}^2 = M^(2r)*(2M+1) / (2*powSum r M)`,
--   both cleared-denominator inequalities hold simultaneously:
--     1. Lower bound: `(2r+1) * (2M)^(2r) * (2 * powSum r M) <= (2M+1)^(2r) * (M^(2r) * (2M+1))`
--        (i.e., `B_{M,r} / C_{M,r} >= sqrt(2r+1) * (M / (M + 1/2))^r`),
--     2. Upper bound: `(2M + 2r + 1) * (M^(2r) * (2M+1)) <= (2r+1) * (2M+1) * (2 * powSum r M)`
--        (i.e., `B_{M,r} / C_{M,r} <= sqrt(2r+1) * sqrt((2M+1)/(2M+2r+1)) < sqrt(2r+1)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HarmonicFrameUncertainty.all_r_nikolskii_ratio_two_sided` from `lean/HarmonicFrameUncertaintyCore.lean` (`ARR-2026-5J8Y4A595W95V8TT`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Asymptotic Harmonic Analysis and Frame Geometry: Quadratic-Defect Fourier Uncertainty, Quantitative Landau-Pollak Stability, All-r Derivative-Nikolskii Enve", AIRR.SCIENCE record ARR-2026-5J8Y4A595W95V8TT, https://airr.science/papers/ARR-2026-5J8Y4A595W95V8TT/ — lean/HarmonicFrameUncertaintyCore.lean#L904-L958

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT

open HarmonicFrameUncertainty

theorem HarmonicFrameUncertainty.all_r_nikolskii_ratio_two_sided (r M : Nat) (hr : 1 ≤ r) :
    (2 * r + 1) * (2 * M) ^ (2 * r) * (2 * powSum r M) ≤
      (2 * M + 1) ^ (2 * r) * (M ^ (2 * r) * (2 * M + 1)) ∧
    (2 * M + 2 * r + 1) * (M ^ (2 * r) * (2 * M + 1)) ≤
      (2 * r + 1) * (2 * M + 1) * (2 * powSum r M) := by sorry
