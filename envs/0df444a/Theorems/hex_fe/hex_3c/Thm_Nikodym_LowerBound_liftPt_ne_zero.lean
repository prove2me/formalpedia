-- Prove2me | Theorems.hex_fe.hex_3c.Thm_Nikodym_LowerBound_liftPt_ne_zero
-- name    : Nikodym.LowerBound.liftPt_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:40:51.634055+00:00
-- url     : https://prove2.me/theorems/fe3c0274-f88b-5823-9207-22089f85e92f
-- title:
--   Lower Bound: lift Pt ne zero
-- statement:
--   Blueprint F04: the lift of a nonzero direction is nonzero.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L395-L397
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Lines/Basic.lean#L395-L397

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Algebra F K]
variable (K)
variable {K}

theorem Nikodym.LowerBound.liftPt_ne_zero {v : Fin d → F} (hv : v ≠ 0) : liftPt (K := K) v ≠ 0 := by sorry
