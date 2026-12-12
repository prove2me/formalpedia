-- Prove2me | Theorems.hex_fd.hex_1d.Thm_CartanKillingClosureChevalleyRicci_thm11_Cn_weighted_all_np
-- name    : CartanKillingClosureChevalleyRicci.thm11_Cn_weighted_all_np
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:10:27.170211+00:00
-- url     : https://prove2.me/theorems/fd1d1ef6-a811-52e8-a387-1a7bb9537c0b
-- title:
--   Thm11 Cn weighted all np: Theorem 11: Unified weighted C_n long-root eigenvalue lambda_0(C_n; p) is strictly negative
-- statement:
--   Theorem 11: Unified weighted C_n long-root eigenvalue lambda_0(C_n; p) is strictly negative
--       for every integer rank n >= 2 and every integer edge-weight ratio p >= 1 (and the identical
--       Horner sum-of-nonnegative-terms identity holds over all real p >= 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm11_Cn_weighted_all_np` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L285-L315

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm11_Cn_weighted_all_np (n p : Int) (hn : 2 ≤ n) (hp : 1 ≤ p) :
    let den := 4 * n * (n ^ 2 + p ^ 2 - 2)
    let neg_num := n ^ 3 * p + n * p ^ 3 - 2 * n * p - 4 * n - 2 * p ^ 2 + 6
    0 < den ∧ 0 < neg_num := by sorry
