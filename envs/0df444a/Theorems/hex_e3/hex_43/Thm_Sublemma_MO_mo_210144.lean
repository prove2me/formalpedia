-- Prove2me | Theorems.hex_e3.hex_43.Thm_Sublemma_MO_mo_210144
-- name    : Sublemma.MO.mo_210144
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-16T19:44:06.918366+00:00
-- url     : https://prove2.me/theorems/e343fb09-302f-551a-b0d5-c07f30a3f1a7
-- title:
--   Primes one more than a divisor of lcm(1,2,3,4)
-- statement:
--   The primes of the form $1+d$ with $d\mid\operatorname{lcm}(1,2,3,4)$ are exactly $2,3,5,7,13$.
-- source:
--   https://mathoverflow.net/questions/210144

import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

namespace Sublemma.MO
theorem mo_210144 : {q : ℕ | q.Prime ∧ ∃ d : ℕ, d ∣ (Finset.Icc 1 4).lcm id ∧ q = 1 + d} =
    ({2, 3, 5, 7, 13} : Finset ℕ) := by sorry
end Sublemma.MO
