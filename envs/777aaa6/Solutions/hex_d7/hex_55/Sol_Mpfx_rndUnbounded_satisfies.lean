-- Prove2me | solution 1 for Mpfx.rndUnbounded_satisfies
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:26:59.132197+00:00
-- url     : https://prove2.me/submissions/95b8cdd7-dc3b-42da-9673-b42b846c0141

import Definitions.hex_e0.hex_a5.Def_Mpfx_Rounding_Op_Defs
import Definitions.hex_51.hex_d0.Def_Mpfx_Rounding_Op_Directed
import Definitions.hex_87.hex_6e.Def_Mpfx_Rounding_Op_ToOdd
import Definitions.hex_a2.hex_b0.Def_Mpfx_Rounding_Op_Nearest
import Definitions.hex_62.hex_bf.Def_Mpfx_Rounding_Op
import Theorems.hex_58.hex_70.Thm_Mpfx_rndUnbounded_satisfies_awayZero
import Theorems.hex_6c.hex_16.Thm_Mpfx_rndUnbounded_satisfies_nearest
import Theorems.hex_0d.hex_9a.Thm_Mpfx_rndUnbounded_satisfies_toNegative
import Theorems.hex_da.hex_4a.Thm_Mpfx_rndUnbounded_satisfies_toOdd
import Theorems.hex_6b.hex_0a.Thm_Mpfx_rndUnbounded_satisfies_toPositive
import Theorems.hex_48.hex_fe.Thm_Mpfx_rndUnbounded_satisfies_toZero


set_option autoImplicit true
open Mpfx
attribute [local instance] Classical.propDecidable
namespace Mpfx
theorem _root_.solution (F : FiniteFormat) (rm : RoundingMode) (x : ℝ)
    (h : ¬ F.IsUndefined rm) :
    RoundsFinite F.unbounded rm x (rndUnbounded F rm x h) := by
  cases rm with
  | toNegative => exact rndUnbounded_satisfies_toNegative F x h
  | toPositive => exact rndUnbounded_satisfies_toPositive F x h
  | toZero => exact rndUnbounded_satisfies_toZero F x h
  | awayZero => exact rndUnbounded_satisfies_awayZero F x h
  | toOdd => exact rndUnbounded_satisfies_toOdd F x h
  | nearest tb => exact rndUnbounded_satisfies_nearest F tb x h
end Mpfx
