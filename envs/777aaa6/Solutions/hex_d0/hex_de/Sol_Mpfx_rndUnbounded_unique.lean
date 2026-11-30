-- Prove2me | solution 1 for Mpfx.rndUnbounded_unique
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:31:21.188473+00:00
-- url     : https://prove2.me/submissions/983c49b6-a861-42da-8e93-26199a416e77

import Definitions.hex_e0.hex_a5.Def_Mpfx_Rounding_Op_Defs
import Definitions.hex_51.hex_d0.Def_Mpfx_Rounding_Op_Directed
import Definitions.hex_87.hex_6e.Def_Mpfx_Rounding_Op_ToOdd
import Definitions.hex_a2.hex_b0.Def_Mpfx_Rounding_Op_Nearest
import Definitions.hex_62.hex_bf.Def_Mpfx_Rounding_Op
import Theorems.hex_d7.hex_55.Thm_Mpfx_rndUnbounded_satisfies
import Theorems.hex_83.hex_9b.Thm_Mpfx_RoundsFinite_unique


set_option autoImplicit true
open Mpfx
attribute [local instance] Classical.propDecidable
namespace Mpfx
theorem _root_.solution (F : FiniteFormat) (rm : RoundingMode) (x : ℝ)
    (h : ¬ F.IsUndefined rm) {y : Dyadic}
    (hy : RoundsFinite F.unbounded rm x y) :
    y = rndUnbounded F rm x h :=
  RoundsFinite.unique h hy (rndUnbounded_satisfies F rm x h)
end Mpfx
