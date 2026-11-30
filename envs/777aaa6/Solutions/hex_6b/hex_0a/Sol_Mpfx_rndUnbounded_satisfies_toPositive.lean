-- Prove2me | solution 1 for Mpfx.rndUnbounded_satisfies_toPositive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:13:52.442172+00:00
-- url     : https://prove2.me/submissions/e3832d20-50b1-4ff7-968b-ee182be6a295

import Definitions.hex_e0.hex_a5.Def_Mpfx_Rounding_Op_Defs
import Definitions.hex_0a.hex_59.Def_Mpfx_Rounding_Basic
import Definitions.hex_51.hex_d0.Def_Mpfx_Rounding_Op_Directed
import Theorems.hex_54.hex_0c.Thm_Mpfx_RoundsFinite_toPositive_ceil


set_option autoImplicit true
open Mpfx
attribute [local instance] Classical.propDecidable
namespace Mpfx
theorem _root_.solution (F : FiniteFormat) (x : ℝ)
    (h : ¬ F.IsUndefined .toPositive) :
    RoundsFinite F.unbounded .toPositive x (rndUnbounded F .toPositive x h) :=
  RoundsFinite.toPositive_ceil F x
end Mpfx
