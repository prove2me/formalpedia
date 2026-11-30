-- Prove2me | Theorems.hex_ff.hex_1f.Thm_Nikodym_LowerBound_lineIdeal_ne_top
-- name    : Nikodym.LowerBound.lineIdeal_ne_top
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:40:23.608072+00:00
-- url     : https://prove2.me/theorems/ff1f2c3e-f903-5d37-a361-74765fc698e6
-- title:
--   Lower Bound: line Ideal ne top
-- statement:
--   Blueprint F04: `λ_{b,v}` is a proper ideal.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L119-L120
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L119-L120

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {b v : Fin d → K}

theorem Nikodym.LowerBound.lineIdeal_ne_top (b v : Fin d → K) : lineIdeal b v ≠ ⊤ := by sorry
