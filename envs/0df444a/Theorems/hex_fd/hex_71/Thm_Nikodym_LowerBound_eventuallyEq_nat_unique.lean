-- Prove2me | Theorems.hex_fd.hex_71.Thm_Nikodym_LowerBound_eventuallyEq_nat_unique
-- name    : Nikodym.LowerBound.eventuallyEq_nat_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:55:12.728516+00:00
-- url     : https://prove2.me/theorems/fd71534b-2685-5aa3-ac4b-8119417979f9
-- title:
--   Lower Bound: eventually Eq nat unique
-- statement:
--   Blueprint A03: two rational polynomials agreeing at all large natural numbers are equal.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L164-L173
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L164-L173

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.eventuallyEq_nat_unique {p q : Polynomial ℚ}
    (h : ∀ᶠ t : ℕ in atTop, p.eval (t : ℚ) = q.eval (t : ℚ)) : p = q := by sorry
