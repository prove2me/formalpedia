-- Prove2me | Theorems.hex_e0.hex_07.Thm_Nikodym_LowerBound_eval_surjective
-- name    : Nikodym.LowerBound.eval_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:09:57.375694+00:00
-- url     : https://prove2.me/theorems/e00773b0-3390-56f4-98b0-c2f289c246d7
-- title:
--   Lower Bound: eval surjective
-- statement:
--   Blueprint F03: evaluation at a point is surjective onto `K`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L58-L59
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L58-L59

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {x : Fin d → K}

theorem Nikodym.LowerBound.eval_surjective (x : Fin d → K) : Function.Surjective (eval x) := by sorry
