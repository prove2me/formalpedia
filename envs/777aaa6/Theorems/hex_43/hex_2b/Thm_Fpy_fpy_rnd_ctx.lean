-- Prove2me | Theorems.hex_43.hex_2b.Thm_Fpy_fpy_rnd_ctx
-- name    : Fpy.fpy_rnd_ctx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-21T06:37:53.997768+00:00
-- url     : https://prove2.me/theorems/432bc6ca-e825-4d79-b9dc-d89100dea52f
-- title:
--   Fpy: fpy rnd ctx
-- statement:
--   The Fpy construction uses the fpy rnd ctx property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Fpy/Rewrite/Separate.lean#L259-L261
-- source:
--   https://github.com/bksaiki/mpfx-lean/blob/5085537ae18450579719a16ac4808b20472de1f3/Fpy/Rewrite/Separate.lean#L259-L261

import Definitions.hex_28.hex_5f.Def_Fpy_Rewrite_Basic
import Definitions.hex_b7.hex_c3.Def_Fpy_FormatInference_Domain
import Definitions.hex_9a.hex_a3.Def_Mpfx_DoubleRounding_Special
import Definitions.hex_49.hex_7f.Def_Fpy_Rewrite_Separate
set_option autoImplicit true
open Fpy
open Mpfx
variable {L : Signature} {D : FormatDomain} {Φ : Program L} {X : Set Var}
variable {A : Analysis L D}
variable {decode : List (Label × Val) → Option RoundCtx}

theorem Fpy.fpy_rnd_ctx {fs : List (Label × Val)} {c : RoundCtx} (h : decode fs = some c) :
    (Val.ctx fs).rnd (fpy decode) = some c.round := by sorry
