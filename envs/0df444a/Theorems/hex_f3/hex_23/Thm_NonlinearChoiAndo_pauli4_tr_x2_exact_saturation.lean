-- Prove2me | Theorems.hex_f3.hex_23.Thm_NonlinearChoiAndo_pauli4_tr_x2_exact_saturation
-- name    : NonlinearChoiAndo.pauli4_tr_x2_exact_saturation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:17:24.751906+00:00
-- url     : https://prove2.me/theorems/f3232207-d62a-5ed8-bde0-8306b9ee7676
-- title:
--   Exact 4-Pauli Zero-Epsilon Saturation ($c_4^{\mathrm{sc}}(n) = 1$)
-- statement:
--   On the four integer Pauli matrices `pI`, `pJ`, `pZ`, `pX`, the linear trace Gram matrix `pauliPairTr` and squared trace Gram matrix `pauliPairTrSq` saturate the scalar 4-positivity threshold $c_4^{\mathrm{sc}}(n) = 1$ with exact zero-epsilon integer equality.
--
--   **Formalization Note** Exact `decide` verification over all 4 Pauli blocks (`ARR-2026-368ERR3S9M8Q1R3W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity Staircases, and Shattering of Choi's k=n Barrier for U(n)-Covariant Quadratic Matrix Maps", AIRR.SCIENCE record ARR-2026-368ERR3S9M8Q1R3W (v1), https://airr.science/papers/ARR-2026-368ERR3S9M8Q1R3W/ — src/NonlinearChoiAndo.lean#L254-L266

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo

theorem NonlinearChoiAndo.pauli4_tr_x2_exact_saturation :
    (pauliPairTr pI pI = 2 ∧ pauliPairTr pI pJ = 0 ∧
     pauliPairTr pI pZ = 0 ∧ pauliPairTr pI pX = 0 ∧
     pauliPairTr pJ pZ = 0 ∧ pauliPairTr pJ pX = 0 ∧
     pauliPairTr pZ pX = 0) ∧
    (pauliPairTrSq pI pI + pauliPairTrSq pI pJ - pauliPairTrSq pI pZ - pauliPairTrSq pI pX = -4) ∧
    (pauliPairTrSq pJ pI + pauliPairTrSq pJ pJ - pauliPairTrSq pJ pZ - pauliPairTrSq pJ pX = -4) ∧
    (pauliPairTrSq pZ pI + pauliPairTrSq pZ pJ - pauliPairTrSq pZ pZ - pauliPairTrSq pZ pX = 4) ∧
    (pauliPairTrSq pX pI + pauliPairTrSq pX pJ - pauliPairTrSq pX pZ - pauliPairTrSq pX pX = 4) := by sorry
