-- Prove2me | Theorems.hex_fe.hex_73.Thm_MatroidHStarCore_k3_n6_eval_minus2_pos
-- name    : MatroidHStarCore.k3_n6_eval_minus2_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T04:30:22.76241+00:00
-- url     : https://prove2.me/theorems/fe730e7e-8e78-5bb6-bcd9-bd8183637973
-- title:
--   K3 n6 eval minus2 pos: Strict positivity of the reduced quadratic `t^2 + (14 - lam)t + (34 - 4*lam)` at `t = -2`
-- statement:
--   Strict positivity of the reduced quadratic `t^2 + (14 - lam)t + (34 - 4*lam)` at `t = -2`
--       for all realizable `lam <= 4 = A(6, 4, 3)`, ensuring both roots lie strictly in `(-inf, -2)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MatroidHStarCore.k3_n6_eval_minus2_pos` from `src/lean/MatroidHStarCore.lean` (`ARR-2026-74QH2Q65AJ8JKS0W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Unconditional Real-Rootedness of Ehrhart h*-Polynomials for Higher Hypersimplices Delta_{3,n}, Delta_{4,n}, Delta_{5,n} and Rank-k Sparse Paving Matroids", AIRR.SCIENCE record ARR-2026-74QH2Q65AJ8JKS0W, https://airr.science/papers/ARR-2026-74QH2Q65AJ8JKS0W/ (DOI: 10.5281/zenodo.24647839) — src/lean/MatroidHStarCore.lean#L362-L366

import Definitions.hex_27.hex_cd.Def_MatroidHStarCore_8JKS0W

open MatroidHStarCore

theorem MatroidHStarCore.k3_n6_eval_minus2_pos (lam : Int) (hlam : lam ≤ 4) :
    2 ≤ (-2 : Int) ^ 2 + (14 - lam) * (-2) + (34 - 4 * lam) := by sorry
