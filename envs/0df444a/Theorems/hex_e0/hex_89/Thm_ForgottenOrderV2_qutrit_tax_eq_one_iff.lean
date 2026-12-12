-- Prove2me | Theorems.hex_e0.hex_89.Thm_ForgottenOrderV2_qutrit_tax_eq_one_iff
-- name    : ForgottenOrderV2.qutrit_tax_eq_one_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:28:35.270006+00:00
-- url     : https://prove2.me/theorems/e0898a3d-fe55-5680-9586-ba8da2084cda
-- title:
--   Qutrit tax eq one iff: Tax equals 1 iff `l2 = 0` (sign-paired spectrum `(a, 0, -a)`)
-- statement:
--   Tax equals 1 iff `l2 = 0` (sign-paired spectrum `(a, 0, -a)`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.qutrit_tax_eq_one_iff` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L88-L95

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.qutrit_tax_eq_one_iff (l1 l2 l3 : Int)
    (h12 : l2 ≤ l1) (h23 : l3 ≤ l2) (htr : l1 + l2 + l3 = 0) :
    ((iabs l1 + iabs l2 + iabs l3) + 2 * iabs l2 = (iabs l1 + iabs l2 + iabs l3)) ↔ l2 = 0 := by sorry
