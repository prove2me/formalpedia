-- Prove2me | Theorems.hex_ff.hex_d9.Thm_Nikodym_LowerBound_pointIdeal_pow_le_jetIdeal
-- name    : Nikodym.LowerBound.pointIdeal_pow_le_jetIdeal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:08:33.77706+00:00
-- url     : https://prove2.me/theorems/ffd953da-61bd-5d5c-b2e2-5361b582e4d1
-- title:
--   Lower Bound: point Ideal pow le jet Ideal
-- statement:
--   The Lower Bound construction uses the point Ideal pow le jet Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L300-L300
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Jets/Defs.lean#L300-L300

import Definitions.hex_20.hex_00.Def_Nikodym_LowerBound_PolynomialSpaces
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K)) (x : Fin d → K) (r : ℕ)

theorem Nikodym.LowerBound.pointIdeal_pow_le_jetIdeal : pointIdeal x ^ r ≤ jetIdeal I x r := by sorry
