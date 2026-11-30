-- Prove2me | Theorems.hex_f9.hex_f1.Thm_Nikodym_MultiQuad_inv_mem_radSpan
-- name    : Nikodym.MultiQuad.inv_mem_radSpan
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:17:11.95153+00:00
-- url     : https://prove2.me/theorems/f9f1d8db-c877-4877-b609-942609d9b90a
-- title:
--   Multi Quad: inv mem rad Span
-- statement:
--   Blueprint K01 (auxiliary): `radSpan s` is closed under inversion (it is a field).
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L130-L132
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/MultiQuadratic/Kummer.lean#L130-L132

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad

theorem Nikodym.MultiQuad.inv_mem_radSpan {s : Finset ℕ} {x : ℝ} (hx : x ∈ radSpan s) : x⁻¹ ∈ radSpan s := by sorry
