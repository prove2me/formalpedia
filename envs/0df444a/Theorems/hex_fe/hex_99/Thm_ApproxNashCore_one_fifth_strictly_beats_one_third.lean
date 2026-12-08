-- Prove2me | Theorems.hex_fe.hex_99.Thm_ApproxNashCore_one_fifth_strictly_beats_one_third
-- name    : ApproxNashCore.one_fifth_strictly_beats_one_third
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T20:09:10.561354+00:00
-- url     : https://prove2.me/theorems/fe99da5b-255c-55c6-adea-a0e5ed9d9ee3
-- title:
--   One fifth strictly beats one third: Concrete exact-integer witness for the 1/5 < 1/3 improvement gap:
-- statement:
--   Concrete exact-integer witness for the 1/5 < 1/3 improvement gap:
--       3/15 < 5/15 (exact margin 2/15 > 0) and for any P > 0, 3*P < 5*P.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ApproxNashCore.one_fifth_strictly_beats_one_third` from `lean/ApproxNashCore.lean` (`ARR-2026-5N6JS427YN8X7R1F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Constructive Lean 4 Formalization and Exact-Rational Certificates for Polynomial-Time 1/5-Approximate Nash Equilibria", AIRR.SCIENCE record ARR-2026-5N6JS427YN8X7R1F, https://airr.science/papers/ARR-2026-5N6JS427YN8X7R1F/ (DOI: 10.5281/zenodo.24645669) â€” lean/ApproxNashCore.lean#L135-L139

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F

open ApproxNashCore

theorem ApproxNashCore.one_fifth_strictly_beats_one_third (P : Int) (hP : 0 < P) :
    3 * P < 5 * P ∧ 15 * (P / 5) ≤ 3 * P := by sorry
