-- Prove2me | solution 1 for Mpfx.OverflowMap.ieee_toZero_composes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:50:52.544176+00:00
-- url     : https://prove2.me/submissions/1437d7ef-275e-4fa4-8d36-4fa6b088a6db

import Definitions.hex_41.hex_1d.Def_Mpfx_DoubleRounding_Total
import Definitions.hex_f5.hex_f6.Def_Mpfx_Rounding_Special
import Definitions.hex_9a.hex_a3.Def_Mpfx_DoubleRounding_Special
import Theorems.hex_ad.hex_9f.Thm_Mpfx_OverflowMap_saturate_composes
import Theorems.hex_a0.hex_be.Thm_Mpfx_OverflowMap_ieee_toZero
import Theorems.hex_a6.hex_4e.Thm_Mpfx_not_isUndefined_toZero


set_option autoImplicit true
open Mpfx
namespace Mpfx
namespace OverflowMap
theorem _root_.solution {F₁ F₂ : FiniteFormat}
    (hsub : F₁.toFormat ⊆ F₂.toFormat) (hb₁ : F₁.b ≠ ⊤) (hb₂ : F₂.b ≠ ⊤)
    (hinf₁ : ∀ s, Special.inf s ∈ F₁.specials) (hinf₂ : ∀ s, Special.inf s ∈ F₂.specials)
    {S₁ : SpecialMap F₁.toFormat} :
    (OverflowMap.ieee F₂ .toZero hb₂ hinf₂).Composes S₁
      (OverflowMap.ieee F₁ .toZero hb₁ hinf₁) .toZero := by
  rw [OverflowMap.ieee_toZero, OverflowMap.ieee_toZero]
  exact OverflowMap.saturate_composes hsub hb₁ hb₂ (not_isUndefined_toZero F₁)
end OverflowMap
end Mpfx
