-- Prove2me | Theorems.hex_fe.hex_20.Thm_ForgottenOrderV2_cauchy_binet_2x2
-- name    : ForgottenOrderV2.cauchy_binet_2x2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T02:29:11.526575+00:00
-- url     : https://prove2.me/theorems/fe2074f5-6520-5e5c-bf1f-72f3c9ddd701
-- title:
--   Cauchy binet 2x2: Lemma 5.1 (Lagrange-Cauchy-Binet identity for arbitrary four vectors in `Int^3`,
-- statement:
--   Lemma 5.1 (Lagrange-Cauchy-Binet identity for arbitrary four vectors in `Int^3`,
--   valid for all `Q^3` by clearing denominators):
--   For any four vectors `v1, v2, v3, v4`, the `(0,0)` and `(0,1)` entries (and by coordinate
--   symmetry all 9 entries) of `sum_{j<k} (v_j x v_k)(v_j x v_k)^T` equal `cof(sum_j v_j v_j^T)`.
--   We prove all 9 entries simultaneously via the exact polynomial identity
--   `(a1 b1 + ... + a4 b4)(c1 d1 + ... + c4 d4) - (a1 d1 + ... + a4 d4)(c1 b1 + ... + c4 b4) = sum_{j<k} (a_j c_k - a_k c_j)(b_j d_k - b_k d_j)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ForgottenOrderV2.cauchy_binet_2x2` from `lean/ForgottenOrderV2.lean` (`ARR-2026-1PT4297HNX9T4RBD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp Costs and Exact Semigroups from Forgotten Quantum Order", AIRR.SCIENCE record ARR-2026-1PT4297HNX9T4RBD, https://airr.science/papers/ARR-2026-1PT4297HNX9T4RBD/ — lean/ForgottenOrderV2.lean#L207-L224

import Definitions.hex_fe.hex_76.Def_ForgottenOrderV2_9T4RBD

open ForgottenOrderV2

theorem ForgottenOrderV2.cauchy_binet_2x2 (a1 a2 a3 a4 b1 b2 b3 b4 c1 c2 c3 c4 d1 d2 d3 d4 : Int) :
    (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) * (c1 * d1 + c2 * d2 + c3 * d3 + c4 * d4) -
    (a1 * d1 + a2 * d2 + a3 * d3 + a4 * d4) * (c1 * b1 + c2 * b2 + c3 * b3 + c4 * b4) =
    (a1 * c2 - a2 * c1) * (b1 * d2 - b2 * d1) +
    (a1 * c3 - a3 * c1) * (b1 * d3 - b3 * d1) +
    (a1 * c4 - a4 * c1) * (b1 * d4 - b4 * d1) +
    (a2 * c3 - a3 * c2) * (b2 * d3 - b3 * d2) +
    (a2 * c4 - a4 * c2) * (b2 * d4 - b4 * d2) +
    (a3 * c4 - a4 * c3) * (b3 * d4 - b4 * d3) := by sorry
