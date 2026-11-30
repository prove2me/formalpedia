-- Prove2me | Theorems.hex_fa.hex_22.Thm_Mpfx_RoundsFinite_isFaithfulRound
-- name    : Mpfx.RoundsFinite.isFaithfulRound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T05:43:15.309488+00:00
-- url     : https://prove2.me/theorems/fa221be5-bb50-4550-941c-ecfd53af2a1d
-- title:
--   Rounds Finite: is Faithful Round
-- statement:
--   Whatever the mode, the rounded value is the round-down or the round-up of
--   `x`. `isFaithfulRound_iff_directed` reads the result back as the two-sided
--   disjunction (Flocq `Zrnd_DN_or_UP`, `Rnd_N_pt_DN_or_UP`).
--
--   Source: https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Mpfx/Rounding/Basic.lean#L267-L286
-- source:
--   https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Mpfx/Rounding/Basic.lean#L267-L286

import Definitions.hex_87.hex_8a.Def_Mpfx_Rounding_Defs
import Definitions.hex_17.hex_e0.Def_Mpfx_Format_CanonicalExp
import Definitions.hex_de.hex_37.Def_Mpfx_Rounding_Parity
import Definitions.hex_0a.hex_59.Def_Mpfx_Rounding_Basic
set_option autoImplicit true
open Mpfx

theorem Mpfx.RoundsFinite.isFaithfulRound {F : FiniteFormat} {rm : RoundingMode} {x : ℝ}
    {y : Dyadic} (h : RoundsFinite F rm x y) :
    IsFaithfulRound F x y := by sorry
