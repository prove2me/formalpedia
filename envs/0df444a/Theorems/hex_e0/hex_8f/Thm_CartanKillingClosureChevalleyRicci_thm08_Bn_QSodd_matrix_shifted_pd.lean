-- Prove2me | Theorems.hex_e0.hex_8f.Thm_CartanKillingClosureChevalleyRicci_thm08_Bn_QSodd_matrix_shifted_pd
-- name    : CartanKillingClosureChevalleyRicci.thm08_Bn_QSodd_matrix_shifted_pd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:05:16.557639+00:00
-- url     : https://prove2.me/theorems/e08f50f4-aab3-58f4-9b3f-e3909747a3e1
-- title:
--   Thm08 Bn QSodd matrix shifted pd: Theorem 8: B_n short-root odd-sign 2x2 matrix `4 * (Q_S^odd(B_n) - ((n-2)/2)*I)`
-- statement:
--   Theorem 8: B_n short-root odd-sign 2x2 matrix `4 * (Q_S^odd(B_n) - ((n-2)/2)*I)`
--       has strictly positive trace and determinant computed from its entries for all n >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm08_Bn_QSodd_matrix_shifted_pd` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L245-L258

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm08_Bn_QSodd_matrix_shifted_pd (n : Int) (hn : 3 ≤ n) :
    let m := n - 3
    let M : Mat2 := ⟨6 * n - 7, -2 * n, -2 * n, 6 * n - 9⟩
    M.tr = 4 * (3 * n - 4) ∧
    M.det = (32 * m + 96) * m + 63 ∧
    0 < M.tr ∧ 0 < M.det := by sorry
