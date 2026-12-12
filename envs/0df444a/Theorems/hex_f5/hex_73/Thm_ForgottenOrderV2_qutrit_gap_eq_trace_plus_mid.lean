-- Prove2me | Theorems.hex_f5.hex_73.Thm_ForgottenOrderV2_qutrit_gap_eq_trace_plus_mid
-- name    : ForgottenOrderV2.qutrit_gap_eq_trace_plus_mid
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:28:03.767612+00:00
-- url     : https://prove2.me/theorems/f5733536-fc99-5024-b8dd-00f2092f49be
-- title:
--   Qutrit gap eq trace plus mid: Theorem 3.1 (Algebraic identity, cleared of factor 2):
-- statement:
--   Theorem 3.1 (Algebraic identity, cleared of factor 2):
--   For any ordered traceless triple `l1 >= l2 >= l3` with `l1 + l2 + l3 = 0`,
--   `2 * max(l1 - l2, l2 - l3) = (|l1| + |l2| + |l3|) + 2 * |l2|`.
--   Scaling by any positive integer denominator transfers this identity to all of `Q^3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.qutrit_gap_eq_trace_plus_mid` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L49-L59

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.qutrit_gap_eq_trace_plus_mid (l1 l2 l3 : Int)
    (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (htr : l1 + l2 + l3 = 0) :
    2 * imax (l1 - l2) (l2 - l3) = (iabs l1 + iabs l2 + iabs l3) + 2 * iabs l2 := by sorry
