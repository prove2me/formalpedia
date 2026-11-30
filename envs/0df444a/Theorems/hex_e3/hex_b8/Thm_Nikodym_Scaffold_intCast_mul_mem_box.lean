-- Prove2me | Theorems.hex_e3.hex_b8.Thm_Nikodym_Scaffold_intCast_mul_mem_box
-- name    : Nikodym.Scaffold.intCast_mul_mem_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:26.059383+00:00
-- url     : https://prove2.me/theorems/e3b85c42-375c-5d4b-a996-cf9dd0c77d9b
-- title:
--   Scaffold: int Cast mul mem box
-- statement:
--   Blueprint S03: `(z : R) * box T ⊆ box (|z| * T)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L147-L150
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L147-L150

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem Nikodym.Scaffold.intCast_mul_mem_box {x : R} {T : ℝ} (hx : x ∈ box σ T) (z : ℤ) :
    (z : R) * x ∈ box σ (|z| * T) := by sorry
