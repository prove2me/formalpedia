-- Prove2me | Theorems.hex_f9.hex_9b.Thm_NonAbelianFourierCoxeterRicci_coxeter_biconvex_triple_identity
-- name    : NonAbelianFourierCoxeterRicci.coxeter_biconvex_triple_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T00:52:56.367385+00:00
-- url     : https://prove2.me/theorems/f99b2644-3a1e-5bd4-804a-2e6dd7ce65f7
-- title:
--   Coxeter biconvex triple identity: Theorem 3 (Exhaustive Biconvex Triple Quadratic Identity on `{0, 1}^3`):
-- statement:
--   Theorem 3 (Exhaustive Biconvex Triple Quadratic Identity on `{0, 1}^3`):
--       For any `(xi, xk, xj) in {0, 1}^3` obeying Dyer-Bjorner biconvexity inside a rank-2 root plane
--       (neither `(0, 1, 0)` nor `(1, 0, 1)`), the elementary biconvex quadratic form
--       `B_{i,k,j}(x) = xi*xk + xk*xj - xi*xj` reproduces `xk` identically.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonAbelianFourierCoxeterRicci.coxeter_biconvex_triple_identity` from `lean/NonAbelianFourierCoxeterRicci.lean` (`ARR-2026-0Q3GXEYZ2G8W0991`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Entropic Ricci Curvature of Non-Abelian Fourier Multipliers: Amenable Bezout Cocycle Rigidity, Universal Coxeter Wall-Hypercube Curvature, Rank-2 Plane Ad", AIRR.SCIENCE record ARR-2026-0Q3GXEYZ2G8W0991, https://airr.science/papers/ARR-2026-0Q3GXEYZ2G8W0991/ — lean/NonAbelianFourierCoxeterRicci.lean#L43-L52

import Definitions.hex_d6.hex_b3.Def_NonAbelianFourierCoxeterRicci_8W0991

open NonAbelianFourierCoxeterRicci

theorem NonAbelianFourierCoxeterRicci.coxeter_biconvex_triple_identity (xi xk xj : Nat)
    (hi : xi = 0 ∨ xi = 1) (hk : xk = 0 ∨ xk = 1) (hj : xj = 0 ∨ xj = 1)
    (h_no010 : ¬(xi = 0 ∧ xk = 1 ∧ xj = 0))
    (h_no101 : ¬(xi = 1 ∧ xk = 0 ∧ xj = 1)) :
    xi * xk + xk * xj = xk + xi * xj := by sorry
