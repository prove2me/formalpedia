-- Prove2me | Theorems.hex_e3.hex_dc.Thm_CartanKillingClosureChevalleyRicci_thm06_Bn_long_scalars_gt_bound
-- name    : CartanKillingClosureChevalleyRicci.thm06_Bn_long_scalars_gt_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:01:42.477625+00:00
-- url     : https://prove2.me/theorems/e3dcacc1-d118-5601-a1e2-a25d8addd147
-- title:
--   Thm06 Bn long scalars gt bound: Theorem 6: All four long-root scalar irreps of M^(e1+e2)(B_n) strictly exceed (n-2)/2
-- statement:
--   Theorem 6: All four long-root scalar irreps of M^(e1+e2)(B_n) strictly exceed (n-2)/2
--       for every n >= 3.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CartanKillingClosureChevalleyRicci.thm06_Bn_long_scalars_gt_bound` from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L205-L209

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.thm06_Bn_long_scalars_gt_bound (n : Int) (hn : 3 ≤ n) :
    3 * n - 7 > n - 2 ∧ 5 * n - 8 > n - 2 ∧ 3 * n - 1 > n - 2 ∧ 5 * n - 4 > n - 2 := by sorry
