-- Prove2me | Theorems.hex_e7.hex_44.Thm_Nikodym_MultiQuad_dvd_nm
-- name    : Nikodym.MultiQuad.dvd_nm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:24:09.281503+00:00
-- url     : https://prove2.me/theorems/e74413c7-0f58-5637-8148-6d5f4acd068a
-- title:
--   Multi Quad: dvd nm
-- statement:
--   Blueprint K05: `x` divides its conjugate norm.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Norm.lean#L103-L105
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Norm.lean#L103-L105

import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Definitions.hex_29.hex_6e.Def_Nikodym_MultiQuadratic_Legendre
import Definitions.hex_a1.hex_26.Def_Nikodym_MultiQuadratic_Norm
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}

theorem Nikodym.MultiQuad.dvd_nm (r : Fin m → ℕ) (x : Order r) : x ∣ nm r x := by sorry
