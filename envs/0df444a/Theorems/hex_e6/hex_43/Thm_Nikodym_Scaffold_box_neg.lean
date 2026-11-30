-- Prove2me | Theorems.hex_e6.hex_43.Thm_Nikodym_Scaffold_box_neg
-- name    : Nikodym.Scaffold.box_neg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T14:45:29.730159+00:00
-- url     : https://prove2.me/theorems/e6434d32-3123-5885-83b2-7b80e289af04
-- title:
--   Scaffold: box neg
-- statement:
--   Blueprint S03: boxes are closed under negation.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L106-L107
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L106-L107

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem Nikodym.Scaffold.box_neg {x : R} {T : ℝ} (hx : x ∈ box σ T) : -x ∈ box σ T := by sorry
