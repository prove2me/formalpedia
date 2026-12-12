-- Prove2me | Theorems.hex_f1.hex_e8.Thm_QuadraturePeanoGrussEuler_bernoulli_midpoint_kernels_positive_w
-- name    : QuadraturePeanoGrussEuler.bernoulli_midpoint_kernels_positive_w
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T17:17:28.94866+00:00
-- url     : https://prove2.me/theorems/f1e807db-fff0-5431-b5ef-099d64b546eb
-- title:
--   Bernoulli midpoint kernels positive w: **Theorem 20** (`bernoulli_midpoint_kernels_positive_w`):
-- statement:
--   **Theorem 20** (`bernoulli_midpoint_kernels_positive_w`):
--       Exact factored opposite-sign positivity certificates in `W = p*(q - p) ≥ 0` and
--       `D = (q - 2*p)^2 ≥ 0` (at the half-period shifted coordinate `u = {t + 1/2} = p/q ∈ [0, 1]`)
--       for the shifted Euler-Maclaurin midpoint Bernoulli kernels
--       `(-1)^{k-1} * (\bar{B}_{2k}(t - 1/2) - B_{2k}(1/2)) = (-1)^{k-1} * (B_{2k}(u) - B_{2k}(1/2))`
--       through order `2k = 8` (`k = 1, 2, 3, 4`), proving strict opposite sign to the trapezoid kernels
--       and exact two-sided `O(h^{2k})` brackets.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuadraturePeanoGrussEuler.bernoulli_midpoint_kernels_positive_w` from `src/lean/QuadraturePeanoGrussEuler.lean` (`ARR-2026-24GF4JK3S59Z99G8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Quadrature, Peano-Kernel, and Ostrowski-Gruss-Euler-Maclaurin Deficit Geometry: Six-Threshold Ostrowski-Bullen-Simpson Families, Bernstein-Certified Newto", AIRR.SCIENCE record ARR-2026-24GF4JK3S59Z99G8, https://airr.science/papers/ARR-2026-24GF4JK3S59Z99G8/ — src/lean/QuadraturePeanoGrussEuler.lean#L832-L876

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem QuadraturePeanoGrussEuler.bernoulli_midpoint_kernels_positive_w (p q : Int) (hp0 : 0 ≤ p) (hpq : p ≤ q) :
    let W := p * (q - p);
    let D := (q - 2 * p) ^ 2;
    4 * p ^ 2 - 4 * p * q + q ^ 2 = D ∧
    -(16 * p ^ 4 - 32 * p ^ 3 * q + 16 * p ^ 2 * q ^ 2 - q ^ 4) = D * (4 * W + q ^ 2) ∧
    64 * p ^ 6 - 192 * p ^ 5 * q + 160 * p ^ 4 * q ^ 2 - 32 * p ^ 2 * q ^ 4 + 3 * q ^ 6
      = D * (16 * W ^ 2 + 12 * W * q ^ 2 + 3 * q ^ 4) ∧
    -(768 * p ^ 8 - 3072 * p ^ 7 * q + 3584 * p ^ 6 * q ^ 2 - 1792 * p ^ 4 * q ^ 4
      + 512 * p ^ 2 * q ^ 6 - 51 * q ^ 8)
      = D * (192 * W ^ 3 + 304 * W ^ 2 * q ^ 2 + 204 * W * q ^ 4 + 51 * q ^ 6) ∧
    0 ≤ D * (4 * W + q ^ 2) ∧
    0 ≤ D * (16 * W ^ 2 + 12 * W * q ^ 2 + 3 * q ^ 4) ∧
    0 ≤ D * (192 * W ^ 3 + 304 * W ^ 2 * q ^ 2 + 204 * W * q ^ 4 + 51 * q ^ 6) := by sorry
