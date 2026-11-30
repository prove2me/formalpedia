-- Prove2me | solution 1 for Mpfx.Cex.no_rndRAZ_RNE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:54:20.087051+00:00
-- url     : https://prove2.me/submissions/cbad411f-8ff2-48ab-8f16-aff71a9630fc

import Definitions.hex_e9.hex_e0.Def_Mpfx_DoubleRounding_Counterexample_Basic
import Definitions.hex_60.hex_20.Def_Mpfx_Format_Discrete
import Definitions.hex_97.hex_15.Def_Mpfx_DoubleRounding_Counterexample
import Theorems.hex_c0.hex_15.Thm_Mpfx_Cex_Disagrees_rnd_ne
import Theorems.hex_c9.hex_59.Thm_Mpfx_Cex_no_roundsRAZ_RNE
import Theorems.hex_7a.hex_46.Thm_Mpfx_ParityFormat_not_isUndefined
import Theorems.hex_99.hex_72.Thm_Mpfx_not_isUndefined_awayZero


set_option autoImplicit true
open Mpfx
open Mpfx.Cex
namespace Mpfx.Cex
theorem _root_.solution (F₁ : ParityFormat) (h₁ : F₁.toFormat.HasPositive 2)
    (F₂ : FiniteFormat) (hsub : F₁.toFormat ⊆ F₂.toFormat)
    (S₂ : SpecialMap F₂.toFormat) (O₂ : OverflowMap F₂.toFormat)
    (S₁ : SpecialMap F₁.toFormat) (O₁ : OverflowMap F₁.toFormat) :
    ∃ (x : ℝ) (z : Dyadic), rnd F₂ S₂ O₂ .awayZero (.finite x) = .value (.finite z) ∧
      rnd F₁.toFiniteFormat S₁ O₁ (.nearest .toEven) (.finite (z : ℝ)) ≠
        rnd F₁.toFiniteFormat S₁ O₁ (.nearest .toEven) (.finite x) :=
  (no_roundsRAZ_RNE F₁ h₁ F₂ hsub).rnd_ne (not_isUndefined_awayZero F₂)
    (F₁.not_isUndefined _) S₂ O₂ S₁ O₁
end Mpfx.Cex
