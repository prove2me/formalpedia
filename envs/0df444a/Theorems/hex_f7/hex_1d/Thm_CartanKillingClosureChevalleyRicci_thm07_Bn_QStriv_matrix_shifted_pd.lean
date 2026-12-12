-- Prove2me | Theorems.hex_f7.hex_1d.Thm_CartanKillingClosureChevalleyRicci_thm07_Bn_QStriv_matrix_shifted_pd
-- name    : CartanKillingClosureChevalleyRicci.thm07_Bn_QStriv_matrix_shifted_pd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:04:44.370182+00:00
-- url     : https://prove2.me/theorems/f71dc67d-8b94-5f62-8279-4b4e13fe461b
-- title:
--   Thm07 Bn QStriv matrix shifted pd: Theorem 7: B_n short-root trivial 2x2 matrix `Q_S^triv(B_n) - ((n-2)/2)*I` has strictly
-- statement:
--   Theorem 7: B_n short-root trivial 2x2 matrix `Q_S^triv(B_n) - ((n-2)/2)*I` has strictly
--       positive trace and determinant computed directly from its matrix entries for all n >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm07_Bn_QStriv_matrix_shifted_pd` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L219-L243

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm07_Bn_QStriv_matrix_shifted_pd (n : Int) (hn : 3 ≤ n) :
    let m := n - 3
    let P := 2 * n ^ 2 - 2 * n - 1
    let M := mat_Bn_QStriv_shifted n
    0 < P ∧
    M.tr = 2 * (((8 * m + 64) * m + 166) * m + 135) ∧
    M.det = n * P * (((22 * m + 176) * m + 475) * m + 399) ∧
    0 < M.tr ∧ 0 < M.det := by sorry
