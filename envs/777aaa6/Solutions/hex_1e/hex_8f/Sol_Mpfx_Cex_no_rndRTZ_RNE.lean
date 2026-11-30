-- Prove2me | solution 1 for Mpfx.Cex.no_rndRTZ_RNE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:54:19.537502+00:00
-- url     : https://prove2.me/submissions/dff6e709-58e4-45f1-9092-b118ee576b90

import Definitions.hex_e9.hex_e0.Def_Mpfx_DoubleRounding_Counterexample_Basic
import Definitions.hex_60.hex_20.Def_Mpfx_Format_Discrete
import Definitions.hex_97.hex_15.Def_Mpfx_DoubleRounding_Counterexample
import Theorems.hex_c0.hex_15.Thm_Mpfx_Cex_Disagrees_rnd_ne
import Theorems.hex_5b.hex_28.Thm_Mpfx_Cex_no_roundsRTZ_RNE
import Theorems.hex_7a.hex_46.Thm_Mpfx_ParityFormat_not_isUndefined
import Theorems.hex_a6.hex_4e.Thm_Mpfx_not_isUndefined_toZero


set_option autoImplicit true
open Mpfx
open Mpfx.Cex
namespace Mpfx.Cex
theorem _root_.solution (F₁ : ParityFormat) (h₁ : F₁.toFormat.HasPositive 1)
    (F₂ : FiniteFormat) (hsub : F₁.toFormat ⊆ F₂.toFormat)
    (S₂ : SpecialMap F₂.toFormat) (O₂ : OverflowMap F₂.toFormat)
    (S₁ : SpecialMap F₁.toFormat) (O₁ : OverflowMap F₁.toFormat) :
    ∃ (x : ℝ) (z : Dyadic), rnd F₂ S₂ O₂ .toZero (.finite x) = .value (.finite z) ∧
      rnd F₁.toFiniteFormat S₁ O₁ (.nearest .toEven) (.finite (z : ℝ)) ≠
        rnd F₁.toFiniteFormat S₁ O₁ (.nearest .toEven) (.finite x) :=
  (no_roundsRTZ_RNE F₁ h₁ F₂ hsub).rnd_ne (not_isUndefined_toZero F₂)
    (F₁.not_isUndefined _) S₂ O₂ S₁ O₁
end Mpfx.Cex
