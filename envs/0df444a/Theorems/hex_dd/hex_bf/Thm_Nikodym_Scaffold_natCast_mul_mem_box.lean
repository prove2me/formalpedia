-- Prove2me | Theorems.hex_dd.hex_bf.Thm_Nikodym_Scaffold_natCast_mul_mem_box
-- name    : Nikodym.Scaffold.natCast_mul_mem_box
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:57:53.611971+00:00
-- url     : https://prove2.me/theorems/ddbff1ba-6fcb-4ee7-93b0-57dc8b1cc54c
-- title:
--   Scaffold: nat Cast mul mem box
-- statement:
--   Blueprint S03: `(n : R) * box T ⊆ box (n * T)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L157-L160
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L157-L160

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R]
variable (σ : ι → R →+* ℝ)
variable {σ}

theorem Nikodym.Scaffold.natCast_mul_mem_box {x : R} {T : ℝ} (hx : x ∈ box σ T) (n : ℕ) :
    (n : R) * x ∈ box σ (n * T) := by sorry
