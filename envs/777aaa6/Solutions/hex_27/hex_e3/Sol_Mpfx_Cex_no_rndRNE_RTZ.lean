-- Prove2me | solution 1 for Mpfx.Cex.no_rndRNE_RTZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:53:39.872732+00:00
-- url     : https://prove2.me/submissions/09de2a9c-1677-4d07-82ec-78a4a4697b36

import Definitions.hex_e9.hex_e0.Def_Mpfx_DoubleRounding_Counterexample_Basic
import Definitions.hex_60.hex_20.Def_Mpfx_Format_Discrete
import Definitions.hex_97.hex_15.Def_Mpfx_DoubleRounding_Counterexample
import Theorems.hex_c0.hex_15.Thm_Mpfx_Cex_Disagrees_rnd_ne
import Theorems.hex_1d.hex_ee.Thm_Mpfx_Cex_no_roundsRNE_RTZ
import Theorems.hex_a6.hex_4e.Thm_Mpfx_not_isUndefined_toZero


set_option autoImplicit true
open Mpfx
open Mpfx.Cex
namespace Mpfx.Cex
theorem _root_.solution (F₁ : FiniteFormat) (h₁ : F₁.toFormat.HasPositive 1)
    (F₂ : FiniteFormat) (hsub : F₁.toFormat ⊆ F₂.toFormat)
    (h₂ : ¬ F₂.IsUndefined (.nearest .toEven))
    (S₂ : SpecialMap F₂.toFormat) (O₂ : OverflowMap F₂.toFormat)
    (S₁ : SpecialMap F₁.toFormat) (O₁ : OverflowMap F₁.toFormat) :
    ∃ (x : ℝ) (z : Dyadic), rnd F₂ S₂ O₂ (.nearest .toEven) (.finite x) = .value (.finite z) ∧
      rnd F₁ S₁ O₁ .toZero (.finite (z : ℝ)) ≠
        rnd F₁ S₁ O₁ .toZero (.finite x) :=
  (no_roundsRNE_RTZ F₁ h₁ F₂ hsub).rnd_ne h₂
    (not_isUndefined_toZero F₁) S₂ O₂ S₁ O₁
end Mpfx.Cex
