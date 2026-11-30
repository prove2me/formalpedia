-- Prove2me | solution 1 for Mpfx.rndRAZ_RAZ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:44:57.591531+00:00
-- url     : https://prove2.me/submissions/a0d731ac-e4dc-40c8-aec7-10517f0aac6c

import Definitions.hex_41.hex_1d.Def_Mpfx_DoubleRounding_Total
import Definitions.hex_f5.hex_f6.Def_Mpfx_Rounding_Special
import Definitions.hex_9a.hex_a3.Def_Mpfx_DoubleRounding_Special
import Theorems.hex_50.hex_28.Thm_Mpfx_rnd_double
import Theorems.hex_99.hex_72.Thm_Mpfx_not_isUndefined_awayZero
import Theorems.hex_38.hex_19.Thm_Mpfx_roundsRAZ_RAZ_agree


set_option autoImplicit true
open Mpfx
namespace Mpfx
theorem _root_.solution {F₁ F₂ : FiniteFormat} {S₁ : SpecialMap F₁.toFormat}
    {O₁ : OverflowMap F₁.toFormat} {S₂ : SpecialMap F₂.toFormat}
    {O₂ : OverflowMap F₂.toFormat}
    (hsub : F₁.toFormat ⊆ F₂.toFormat)
    (hov : OverflowAgrees F₁ S₁ O₁ .awayZero F₂ O₂ .awayZero)
    (hS : S₂.Composes S₁ O₁ .awayZero) (hO : O₂.Composes S₁ O₁ .awayZero)
    {v : WithSpecial ℝ} {u : WithSpecial Dyadic}
    (hu : rnd F₂ S₂ O₂ .awayZero v = .value u) :
    rnd F₁ S₁ O₁ .awayZero u.toReal = rnd F₁ S₁ O₁ .awayZero v :=
  rnd_double (not_isUndefined_awayZero F₁) (fun _ _ _ _ => roundsRAZ_RAZ_agree hsub) hov
    hS hO hu
end Mpfx
