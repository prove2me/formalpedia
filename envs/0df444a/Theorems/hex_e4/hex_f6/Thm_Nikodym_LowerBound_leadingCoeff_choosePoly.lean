-- Prove2me | Theorems.hex_e4.hex_f6.Thm_Nikodym_LowerBound_leadingCoeff_choosePoly
-- name    : Nikodym.LowerBound.leadingCoeff_choosePoly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:26:05.628159+00:00
-- url     : https://prove2.me/theorems/e4f67b8f-2ea8-5321-8d0f-3f678fdcbf00
-- title:
--   Lower Bound: leading Coeff choose Poly
-- statement:
--   Blueprint A03: `choosePoly d` has leading coefficient `1 / d!`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L249-L253
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean#L249-L253

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.leadingCoeff_choosePoly (d : ℕ) :
    (choosePoly d).leadingCoeff = (d.factorial : ℚ)⁻¹ := by sorry
