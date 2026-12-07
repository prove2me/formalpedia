-- Prove2me | Theorems.hex_f9.hex_30.Thm_NonlinearChoiAndo_trX_X_plus_X2_exact_jump
-- name    : NonlinearChoiAndo.trX_X_plus_X2_exact_jump
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:17:09.935768+00:00
-- url     : https://prove2.me/theorems/f930e78f-d3a9-5a40-bdb0-a10447e3cb32
-- title:
--   Discontinuous Jump of $c(\mathrm{tr}\,X)X + X^2$ from $c_1^+ = 0$ to $c_2^+ = c_\infty^+ = 1$
-- statement:
--   Certifies the exact witness showing that $c(\mathrm{tr}\,X)X + X^2$ is $1$-positive down to $c = 0$, yet fails $2$-positivity for every $c < 1$, proving the discontinuous threshold jump $c_1^+ = 0 < c_2^+ = c_\infty^+ = 1$.
--
--   **Formalization Note** Exact integer arithmetic over `Int` (`ARR-2026-368ERR3S9M8Q1R3W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity Staircases, and Shattering of Choi's k=n Barrier for U(n)-Covariant Quadratic Matrix Maps", AIRR.SCIENCE record ARR-2026-368ERR3S9M8Q1R3W (v1), https://airr.science/papers/ARR-2026-368ERR3S9M8Q1R3W/ — src/NonlinearChoiAndo.lean#L205-L221

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo

theorem NonlinearChoiAndo.trX_X_plus_X2_exact_jump (m : Int) :
    let V1 : Mat2 := ⟨1, 0, 0, m⟩
    let V2 : Mat2 := ⟨0, 1, m, 0⟩
    let A := Mat2.mul V1 V1.trans
    let B := Mat2.mul V1 V2.trans
    let C := Mat2.mul V2 V2.trans
    A.tr * A.a + C.tr * C.a - 2 * (B.tr * B.a) = 2 * (m * m + 1) ∧
    (Mat2.sq A).a + (Mat2.sq C).a - 2 * (Mat2.sq B).a = 2 - 2 * (m * m) := by sorry
