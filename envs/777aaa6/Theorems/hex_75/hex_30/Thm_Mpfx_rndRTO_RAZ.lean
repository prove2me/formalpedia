-- Prove2me | Theorems.hex_75.hex_30.Thm_Mpfx_rndRTO_RAZ
-- name    : Mpfx.rndRTO_RAZ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T06:33:03.757228+00:00
-- url     : https://prove2.me/theorems/75300292-d7ca-4364-82ad-eef363b8091c
-- title:
--   Mpfx: rnd RTO RAZ
-- statement:
--   **rnd-RTO-RAZ** with special and overflow maps.
--
--   Source: https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Mpfx/DoubleRounding/Special.lean#L277-L287
-- source:
--   https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Mpfx/DoubleRounding/Special.lean#L277-L287

import Definitions.hex_41.hex_1d.Def_Mpfx_DoubleRounding_Total
import Definitions.hex_f5.hex_f6.Def_Mpfx_Rounding_Special
import Definitions.hex_9a.hex_a3.Def_Mpfx_DoubleRounding_Special
set_option autoImplicit true
open Mpfx

theorem Mpfx.rndRTO_RAZ {F₁ F₂ : FiniteFormat} {S₁ : SpecialMap F₁.toFormat}
    {O₁ : OverflowMap F₁.toFormat} {S₂ : SpecialMap F₂.toFormat}
    {O₂ : OverflowMap F₂.toFormat}
    (hsub : (F₁.extend 1).toFormat ⊆ F₂.toFormat) (hp_F₂ : ((2 : ℕ) : Prec) ≤ F₂.p)
    (hov : OverflowAgrees F₁ S₁ O₁ .awayZero F₂ O₂ .toOdd)
    (hS : S₂.Composes S₁ O₁ .awayZero) (hO : O₂.Composes S₁ O₁ .awayZero)
    {v : WithSpecial ℝ} {u : WithSpecial Dyadic}
    (hu : rnd F₂ S₂ O₂ .toOdd v = .value u) :
    rnd F₁ S₁ O₁ .awayZero u.toReal = rnd F₁ S₁ O₁ .awayZero v := by sorry
