-- Prove2me | Theorems.hex_54.hex_0c.Thm_Mpfx_RoundsFinite_toPositive_ceil
-- name    : Mpfx.RoundsFinite.toPositive_ceil
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T05:43:49.609685+00:00
-- url     : https://prove2.me/theorems/540cd27e-5cc5-4c99-b193-86e07db09de8
-- title:
--   Rounds Finite: to Positive ceil
-- statement:
--   The ceiling point at the canonical exponent **is** the round-up.
--
--   Source: https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Mpfx/Rounding/Basic.lean#L456-L463
-- source:
--   https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Mpfx/Rounding/Basic.lean#L456-L463

import Definitions.hex_87.hex_8a.Def_Mpfx_Rounding_Defs
import Definitions.hex_17.hex_e0.Def_Mpfx_Format_CanonicalExp
import Definitions.hex_de.hex_37.Def_Mpfx_Rounding_Parity
import Definitions.hex_0a.hex_59.Def_Mpfx_Rounding_Basic
set_option autoImplicit true
open Mpfx

theorem Mpfx.RoundsFinite.toPositive_ceil (F : FiniteFormat) (x : ℝ) :
    RoundsFinite F.unbounded .toPositive x
      (Dyadic.ofIntZpow ⌈x * (2 : ℝ) ^ (-(F.canonicalExp x))⌉ (F.canonicalExp x)) := by sorry
