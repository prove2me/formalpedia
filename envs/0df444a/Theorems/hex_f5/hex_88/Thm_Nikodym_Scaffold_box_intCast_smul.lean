-- Prove2me | Theorems.hex_f5.hex_88.Thm_Nikodym_Scaffold_box_intCast_smul
-- name    : Nikodym.Scaffold.box_intCast_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:17:28.730715+00:00
-- url     : https://prove2.me/theorems/f5885b9a-6852-50b1-b926-ec31c5b5aa5a
-- title:
--   Scaffold: box int Cast smul
-- statement:
--   Blueprint S03: scaling by an integer scales the box radius by `|z|` (coordinatewise form).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L136-L140
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L136-L140

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem Nikodym.Scaffold.box_intCast_smul {x : R} {T : ℝ} (hx : ∀ i, |σ i x| ≤ T) (z : ℤ) :
    ∀ i, |σ i (z • x)| ≤ |z| * T := by sorry
