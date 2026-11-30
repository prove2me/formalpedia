-- Prove2me | solution 1 for Mpfx.RoundsFinite.unique_toZero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:13:48.885178+00:00
-- url     : https://prove2.me/submissions/b4a63715-fb57-4362-b574-87977d1dd9e1

import Definitions.hex_87.hex_8a.Def_Mpfx_Rounding_Defs
import Definitions.hex_17.hex_e0.Def_Mpfx_Format_CanonicalExp
import Definitions.hex_de.hex_37.Def_Mpfx_Rounding_Parity
import Definitions.hex_0a.hex_59.Def_Mpfx_Rounding_Basic
import Theorems.hex_e0.hex_05.Thm_Mpfx_RoundsFinite_toPositive_iff_toZero_of_nonpos
import Theorems.hex_de.hex_fc.Thm_Mpfx_RoundsFinite_toNegative_iff_toZero_of_nonneg
import Theorems.hex_d0.hex_86.Thm_Mpfx_RoundsFinite_unique_toNegative
import Theorems.hex_40.hex_a6.Thm_Mpfx_RoundsFinite_unique_toPositive

set_option autoImplicit true
open Mpfx
namespace Mpfx
namespace RoundsFinite
theorem _root_.solution {F : FiniteFormat} {x : ℝ} {y₁ y₂ : Dyadic}
    (h₁ : RoundsFinite F .toZero x y₁) (h₂ : RoundsFinite F .toZero x y₂) :
    y₁ = y₂ := by
  rcases le_total 0 x with hx | hx
  · exact unique_toNegative
      ((RoundsFinite.toNegative_iff_toZero_of_nonneg F hx y₁).mpr h₁)
      ((RoundsFinite.toNegative_iff_toZero_of_nonneg F hx y₂).mpr h₂)
  · exact unique_toPositive
      ((RoundsFinite.toPositive_iff_toZero_of_nonpos F hx y₁).mpr h₁)
      ((RoundsFinite.toPositive_iff_toZero_of_nonpos F hx y₂).mpr h₂)
end RoundsFinite
end Mpfx
