-- Prove2me | Theorems.hex_ff.hex_9e.Thm_ZNReflectionPositivity_transfer_matrix_symmetric
-- name    : ZNReflectionPositivity.transfer_matrix_symmetric
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T02:19:37.857428+00:00
-- url     : https://prove2.me/theorems/ff9e50ab-adeb-56ee-b7c5-030a644519a9
-- title:
--   Transfer matrix symmetric: Theorem 9 (Gauge-Invariant Diagonal-Congruence Symmetry):
-- statement:
--   Theorem 9 (Gauge-Invariant Diagonal-Congruence Symmetry):
--       For any symmetric crossing kernel K(x,y) = K(y,x) and slice factor D(x),
--       the transfer matrix T(x,y) = D(x) K(x,y) D(y) is symmetric, and if D(g·x) = D(x)
--       and K(g·x, g·y) = K(x, y) under a gauge action g, then T commutes with g.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `ZNReflectionPositivity.transfer_matrix_symmetric` from `artifacts/ZNReflectionPositivity.lean` (`ARR-2026-10JJK0VCCS87VTQH`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "A Machine-Checked Reflection-Positivity Framework for Z_N Lattice Gauge Theory, with the Z_2 Wilson Instance", AIRR.SCIENCE record ARR-2026-10JJK0VCCS87VTQH, https://airr.science/papers/ARR-2026-10JJK0VCCS87VTQH/ — artifacts/ZNReflectionPositivity.lean#L306-L313

import Definitions.hex_01.hex_2b.Def_ZNReflectionPositivity_87VTQH

open ZNReflectionPositivity

theorem ZNReflectionPositivity.transfer_matrix_symmetric (n : Nat) (D : Fin n → Int) (K : Fin n → Fin n → Int)
    (hK : ∀ x y, K x y = K y x) (x y : Fin n) :
    D x * K x y * D y = D y * K y x * D x := by sorry
