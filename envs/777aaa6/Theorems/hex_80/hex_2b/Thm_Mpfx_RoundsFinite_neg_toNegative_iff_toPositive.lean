-- Prove2me | Theorems.hex_80.hex_2b.Thm_Mpfx_RoundsFinite_neg_toNegative_iff_toPositive
-- name    : Mpfx.RoundsFinite.neg_toNegative_iff_toPositive
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T05:48:24.060183+00:00
-- url     : https://prove2.me/theorems/802bdcd9-c44c-4edc-ba8d-b27ab87cc2e8
-- title:
--   Rounds Finite: neg to Negative iff to Positive
-- statement:
--   Sign-symmetry: `.toNegative` ↔ `.toPositive` swaps under negation.
--
--   Source: https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Mpfx/Rounding/Basic.lean#L72-L78
-- source:
--   https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Mpfx/Rounding/Basic.lean#L72-L78

import Definitions.hex_87.hex_8a.Def_Mpfx_Rounding_Defs
import Definitions.hex_17.hex_e0.Def_Mpfx_Format_CanonicalExp
import Definitions.hex_de.hex_37.Def_Mpfx_Rounding_Parity
import Definitions.hex_0a.hex_59.Def_Mpfx_Rounding_Basic
set_option autoImplicit true
open Mpfx

theorem Mpfx.RoundsFinite.neg_toNegative_iff_toPositive (F : FiniteFormat) (x : ℝ)
    (y : Dyadic) :
    RoundsFinite F .toNegative x y ↔ RoundsFinite F .toPositive (-x) (-y) := by sorry
