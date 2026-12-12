-- Prove2me | Theorems.hex_f5.hex_f1.Thm_CartanKillingClosureChevalleyRicci_pow_nonneg_int
-- name    : CartanKillingClosureChevalleyRicci.pow_nonneg_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:01:13.153318+00:00
-- url     : https://prove2.me/theorems/f5f132b8-bc42-55c3-86e0-d882244e5b0f
-- title:
--   Pow nonneg int (ARR-2026-1YEPNQ1A288J6A8S)
-- statement:
--   Formalized theorem `CartanKillingClosureChevalleyRicci.pow_nonneg_int` from **Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Constant Collapse, and Self-Dual W(F_4) RG-Bridge Optimality** (`ARR-2026-1YEPNQ1A288J6A8S`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/CartanKillingClosureChevalleyRicci.lean` (`ARR-2026-1YEPNQ1A288J6A8S`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Closing the Cartan-Killing Quantum Ricci Classification and the Chevalley Sign Dichotomy: Unconditional All-Rank Global Equality for B_n and C_n, Structure-Cons", AIRR.SCIENCE record ARR-2026-1YEPNQ1A288J6A8S, https://airr.science/papers/ARR-2026-1YEPNQ1A288J6A8S/ — lean/CartanKillingClosureChevalleyRicci.lean#L60-L65

import Definitions.hex_be.hex_df.Def_CartanKillingClosureChevalleyRicci_8J6A8S

open CartanKillingClosureChevalleyRicci CartanKillingClosureChevalleyRicci.Mat2 CartanKillingClosureChevalleyRicci.Mat3

theorem CartanKillingClosureChevalleyRicci.pow_nonneg_int {a : Int} (ha : 0 ≤ a) : ∀ k : Nat, 0 ≤ a ^ k := by sorry
