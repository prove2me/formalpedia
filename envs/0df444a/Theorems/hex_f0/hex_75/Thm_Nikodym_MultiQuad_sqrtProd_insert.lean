-- Prove2me | Theorems.hex_f0.hex_75.Thm_Nikodym_MultiQuad_sqrtProd_insert
-- name    : Nikodym.MultiQuad.sqrtProd_insert
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:13:05.337382+00:00
-- url     : https://prove2.me/theorems/f075a618-d26e-58bc-be50-647987d8aaa8
-- title:
--   Multi Quad: sqrt Prod insert
-- statement:
--   Blueprint K01 (auxiliary).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L62-L64
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L62-L64

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad

theorem Nikodym.MultiQuad.sqrtProd_insert {p : ℕ} {T : Finset ℕ} (hp : p ∉ T) :
    sqrtProd (insert p T) = Real.sqrt p * sqrtProd T := by sorry
