-- Prove2me | Theorems.hex_f0.hex_15.Thm_Nikodym_Scaffold_abs_trace_le
-- name    : Nikodym.Scaffold.abs_trace_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:31:15.500204+00:00
-- url     : https://prove2.me/theorems/f0155724-8d55-590b-9b7e-382441926e5c
-- title:
--   Scaffold: abs trace le
-- statement:
--   Blueprint S03: on the box of radius `T` the trace is bounded by `n * T`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L219-L223
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Scaffold.lean#L219-L223

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)

theorem Nikodym.Scaffold.abs_trace_le {x : R} {T : ℝ} (hx : ∀ i, |σ i x| ≤ T) :
    |trace σ x| ≤ Fintype.card ι * T := by sorry
