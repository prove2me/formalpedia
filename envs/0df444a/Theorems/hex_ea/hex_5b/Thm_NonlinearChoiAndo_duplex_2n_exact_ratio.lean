-- Prove2me | Theorems.hex_ea.hex_5b.Thm_NonlinearChoiAndo_duplex_2n_exact_ratio
-- name    : NonlinearChoiAndo.duplex_2n_exact_ratio
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:17:49.694376+00:00
-- url     : https://prove2.me/theorems/ea5b11a4-2541-50be-bbbf-08eabfd1f0ed
-- title:
--   Exact $2n$-Block Zero-Sum Duplex Ratio ($((n - 1) - \varepsilon^2)/(2 + \varepsilon^2) \to (n - 1)/2$)
-- statement:
--   For every dimension $n$ and perturbation parameter $e \in \mathbb{Z}$ (with $m = n - 1$), establishes the exact integer-cleared ratio identity of the $2n$-block zero-sum duplex construction, which approaches $(n - 1)/2$ as $e \to 0$ and strictly exceeds $c_2^+(n)$ for every $n \ge 2$.
--
--   In particular, at $n = 2$ and $\varepsilon = 1/2$ it produces ratio $1/3 > 1/4$, shattering Choi's $k = n$ positivity saturation barrier.
--
--   **Formalization Note** Exact polynomial identity over `Int` (`ARR-2026-368ERR3S9M8Q1R3W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity Staircases, and Shattering of Choi's k=n Barrier for U(n)-Covariant Quadratic Matrix Maps", AIRR.SCIENCE record ARR-2026-368ERR3S9M8Q1R3W (v1), https://airr.science/papers/ARR-2026-368ERR3S9M8Q1R3W/ — src/NonlinearChoiAndo.lean#L362-L392

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo

theorem NonlinearChoiAndo.duplex_2n_exact_ratio (n e : Int) :
    let m := n - 1
    let x := e * e
    (2 * m * m * x - 2 * m * (x * x)) * (2 + x) =
      (m - x) * (2 * m * (2 * x + x * x)) := by sorry
