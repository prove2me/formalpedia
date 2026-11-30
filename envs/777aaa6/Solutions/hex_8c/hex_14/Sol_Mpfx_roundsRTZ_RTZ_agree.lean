-- Prove2me | solution 1 for Mpfx.roundsRTZ_RTZ_agree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:39:57.335127+00:00
-- url     : https://prove2.me/submissions/1c57fc72-e25a-4d19-96e4-b71261565c80

import Definitions.hex_0c.hex_72.Def_Mpfx_DoubleRounding_Nearest
import Definitions.hex_1c.hex_57.Def_Mpfx_Rounding_Restrict
import Definitions.hex_41.hex_1d.Def_Mpfx_DoubleRounding_Total
import Theorems.hex_11.hex_7b.Thm_Mpfx_eq_of_rule
import Theorems.hex_dc.hex_86.Thm_Mpfx_FiniteFormat_subset_unbounded
import Theorems.hex_a6.hex_4e.Thm_Mpfx_not_isUndefined_toZero
import Theorems.hex_ff.hex_e4.Thm_Mpfx_roundsRTZ_RTZ_finite

section
namespace Mpfx
private theorem eq_of_inBound {F₁ F₂ : FiniteFormat} {rm₁ rm₂ : RoundingMode}
    (h₁u : ¬ F₁.IsUndefined rm₁)
    (rule : ∀ {x : ℝ} {z w : Dyadic}, RoundsFinite F₂.unbounded rm₂ x z →
      RoundsFinite F₁ rm₁ (z : ℝ) w → RoundsFinite F₁ rm₁ x w)
    {x : ℝ} {z w y : Dyadic} (hz : RoundsInBound F₂ rm₂ x z)
    (hw : RoundsInBound F₁ rm₁ (z : ℝ) w) (hy : RoundsInBound F₁ rm₁ x y) : w = y :=
  eq_of_rule (B := F₁.b) h₁u rule hz.1 hw.1 hy.1 hw.2 hy.2
end Mpfx
end

set_option autoImplicit true
open Mpfx
namespace Mpfx
theorem _root_.solution {F₁ F₂ : FiniteFormat} (hsub : F₁.toFormat ⊆ F₂.toFormat)
    {x : ℝ} {z w y : Dyadic} (hz : RoundsInBound F₂ .toZero x z)
    (hw : RoundsInBound F₁ .toZero (z : ℝ) w) (hy : RoundsInBound F₁ .toZero x y) :
    w = y :=
  eq_of_inBound (not_isUndefined_toZero F₁)
    (roundsRTZ_RTZ_finite (hsub.trans F₂.subset_unbounded)) hz hw hy
end Mpfx
