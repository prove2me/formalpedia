-- Prove2me | Theorems.hex_ff.hex_41.Thm_NonlinearChoiAndo_mat2_cayley_hamilton
-- name    : NonlinearChoiAndo.mat2_cayley_hamilton
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:16:54.979575+00:00
-- url     : https://prove2.me/theorems/ff41586a-fbda-5fa2-b023-95acc309ff73
-- title:
--   Exact $2 \times 2$ Cayley–Hamilton Theorem for Integer Matrices
-- statement:
--   Every $2 \times 2$ integer matrix $X : \mathrm{Mat2}$ satisfies its characteristic polynomial:
--
--   $$X^2 \;=\; (\mathrm{tr}\,X)\,X - (\det X)\,I_2$$
--
--   entrywise, which accounts for the collapse of $V_{\mathrm{asym},0}$ at $n = 2$.
--
--   **Formalization Note** Entrywise ring verification on `Mat2` (`ARR-2026-368ERR3S9M8Q1R3W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity Staircases, and Shattering of Choi's k=n Barrier for U(n)-Covariant Quadratic Matrix Maps", AIRR.SCIENCE record ARR-2026-368ERR3S9M8Q1R3W (v1), https://airr.science/papers/ARR-2026-368ERR3S9M8Q1R3W/ — src/NonlinearChoiAndo.lean#L161-L173

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo

theorem NonlinearChoiAndo.mat2_cayley_hamilton (X : Mat2) :
    (Mat2.sq X).a = X.tr * X.a - X.det ∧
    (Mat2.sq X).b = X.tr * X.b ∧
    (Mat2.sq X).c = X.tr * X.c ∧
    (Mat2.sq X).d = X.tr * X.d - X.det := by sorry
