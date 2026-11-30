-- Prove2me | Theorems.hex_38.hex_ab.Thm_Mpfx_Dyadic_coe_abs
-- name    : Mpfx.Dyadic.coe_abs
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T05:20:06.622944+00:00
-- url     : https://prove2.me/theorems/38ab18b0-41d3-4ff8-8790-b352d21a6981
-- title:
--   Dyadic: coe abs
-- statement:
--   The Dyadic construction uses the coe abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Mpfx/Dyadic.lean#L140-L152
-- source:
--   https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Mpfx/Dyadic.lean#L140-L152

import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Data.Int.Log
import Definitions.hex_39.hex_e3.Def_Mpfx_Utils
import Mathlib.Tactic
import Definitions.hex_f7.hex_7a.Def_Mpfx_Dyadic
set_option autoImplicit true
open Mpfx
open Mpfx.Dyadic

theorem Mpfx.Dyadic.coe_abs (x : Dyadic) : (Dyadic.abs x : ℝ) = |(x : ℝ)| := by sorry
