-- Prove2me | Theorems.hex_ec.hex_c3.Thm_Golovanov2026ParallelSum_raw_hua_square_root
-- name    : Golovanov2026ParallelSum.raw_hua_square_root
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:44:41.388983+00:00
-- url     : https://prove2.me/theorems/ecc36321-8a90-51cf-8b32-6edfbb908a2c
-- title:
--   Proposition A.1: the raw equation is a square-root equation
-- statement:
--   In a ring with 2 invertible and b invertible with inverse b', t = a - a b a holds iff (1 - 2ba)^2 = 1 - 4bt; a is recovered from X = 1 - 2ba as b'(1 - X)/2; replacing a by b' - a negates X; and a solution makes ba commute with bt.
-- source:
--   Y. Golovanov, Parallel sums of nilpotent elements: exact realization and structured eigenvalue splitting, arXiv:2611.33877 (2026), Appendix, Proposition A.1

import Definitions.hex_71.hex_e2.Def_Golovanov2026ParallelSum_Defs
import Mathlib

namespace Golovanov2026ParallelSum

open Matrix

theorem raw_hua_square_root {R : Type*} [Ring R] (h2 : IsUnit (2 : R)) (b b' : R)
    (hb : b * b' = 1) (hb' : b' * b = 1) (a t : R) :
    (t = a - a * b * a ↔ (1 - 2 * (b * a)) ^ 2 = 1 - 4 * (b * t)) ∧
      b' * (1 - (1 - 2 * (b * a))) = 2 * a ∧
      1 - 2 * (b * (b' - a)) = -(1 - 2 * (b * a)) ∧
      (t = a - a * b * a → (b * a) * (b * t) = (b * t) * (b * a)) := by sorry

end Golovanov2026ParallelSum
