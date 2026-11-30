-- Prove2me | solution 1 for Mpfx.overflows_iff_not_roundsInBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:34:37.642928+00:00
-- url     : https://prove2.me/submissions/e20385f6-45aa-4e7f-aef0-50b70578bdda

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
theorem _root_.solution {F : FiniteFormat} {rm : RoundingMode} {x : ℝ}
    (h : ¬ F.IsUndefined rm) : Overflows F rm x ↔ ¬ ∃ y, RoundsInBound F rm x y := by
  constructor
  · rintro ⟨y, hy, hnb⟩ ⟨y', hy', hb⟩
    exact hnb (RoundsFinite.unique h hy' hy ▸ hb)
  · intro hn
    refine ⟨rndUnbounded F rm x h, rndUnbounded_satisfies F rm x h, fun hb => hn ?_⟩
    exact ⟨_, rndUnbounded_satisfies F rm x h, hb⟩
end Mpfx
