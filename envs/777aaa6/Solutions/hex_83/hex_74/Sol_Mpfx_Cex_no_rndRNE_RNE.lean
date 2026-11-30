-- Prove2me | solution 1 for Mpfx.Cex.no_rndRNE_RNE
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:54:20.628166+00:00
-- url     : https://prove2.me/submissions/d2617be1-172e-43f7-b182-076c090a3115

import Definitions.hex_e9.hex_e0.Def_Mpfx_DoubleRounding_Counterexample_Basic
import Definitions.hex_60.hex_20.Def_Mpfx_Format_Discrete
import Definitions.hex_97.hex_15.Def_Mpfx_DoubleRounding_Counterexample
import Theorems.hex_c0.hex_15.Thm_Mpfx_Cex_Disagrees_rnd_ne
import Theorems.hex_94.hex_e3.Thm_Mpfx_Cex_no_roundsRNE_RNE
import Theorems.hex_7a.hex_46.Thm_Mpfx_ParityFormat_not_isUndefined


set_option autoImplicit true
open Mpfx
open Mpfx.Cex
namespace Mpfx.Cex
theorem _root_.solution (F₁ : ParityFormat) (h₁ : F₁.toFormat.HasPositive 1)
    (F₂ : FiniteFormat) (hsub : (F₁.toFiniteFormat.extend 1).toFormat ⊆ F₂.toFormat)
    (h₂ : ¬ F₂.IsUndefined (.nearest .toEven))
    (S₂ : SpecialMap F₂.toFormat) (O₂ : OverflowMap F₂.toFormat)
    (S₁ : SpecialMap F₁.toFormat) (O₁ : OverflowMap F₁.toFormat) :
    ∃ (x : ℝ) (z : Dyadic), rnd F₂ S₂ O₂ (.nearest .toEven) (.finite x) = .value (.finite z) ∧
      rnd F₁.toFiniteFormat S₁ O₁ (.nearest .toEven) (.finite (z : ℝ)) ≠
        rnd F₁.toFiniteFormat S₁ O₁ (.nearest .toEven) (.finite x) :=
  (no_roundsRNE_RNE F₁ h₁ F₂ hsub).rnd_ne h₂
    (F₁.not_isUndefined _) S₂ O₂ S₁ O₁
end Mpfx.Cex
