-- Prove2me | solution 1 for Mpfx.rndRTO_RAZ_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-21T06:50:45.12167+00:00
-- url     : https://prove2.me/submissions/7cb6092b-b2cf-4d02-9679-c79378367c5f

import Definitions.hex_41.hex_1d.Def_Mpfx_DoubleRounding_Total
import Definitions.hex_f5.hex_f6.Def_Mpfx_Rounding_Special
import Definitions.hex_9a.hex_a3.Def_Mpfx_DoubleRounding_Special
import Theorems.hex_bf.hex_8e.Thm_Mpfx_OverflowAgrees_of_bound
import Theorems.hex_75.hex_30.Thm_Mpfx_rndRTO_RAZ
import Theorems.hex_54.hex_08.Thm_Mpfx_extend_one_subset_of_withBound_subset
import Theorems.hex_99.hex_72.Thm_Mpfx_not_isUndefined_awayZero
import Theorems.hex_01.hex_23.Thm_Mpfx_not_isUndefined_of_two_le_p
import Theorems.hex_66.hex_dd.Thm_Mpfx_roundsRTO_RAZ_inBound
import Theorems.hex_ee.hex_66.Thm_Mpfx_roundsRTO_RAZ_noOverflow
import Theorems.hex_ec.hex_d5.Thm_Mpfx_two_le_p_of_nontrivial


set_option autoImplicit true
open Mpfx
namespace Mpfx
theorem _root_.solution {F₁ F₂ : FiniteFormat} {S₁ : SpecialMap F₁.toFormat}
    {O₁ : OverflowMap F₁.toFormat} {S₂ : SpecialMap F₂.toFormat}
    {O₂ : OverflowMap F₂.toFormat}
    (hsub : ((F₁.extend 1).toFormat.withBound F₁.toFormat.boundAfterNext) ⊆ F₂.toFormat)
    (hnt : F₁.toFormat.Nontrivial)
    (hS : S₂.Composes S₁ O₁ .awayZero) (hO : O₂.Composes S₁ O₁ .awayZero)
    {v : WithSpecial ℝ} {u : WithSpecial Dyadic}
    (hu : rnd F₂ S₂ O₂ .toOdd v = .value u) :
    rnd F₁ S₁ O₁ .awayZero u.toReal = rnd F₁ S₁ O₁ .awayZero v :=
  have hp_F₂ := two_le_p_of_nontrivial hsub hnt
  rndRTO_RAZ (extend_one_subset_of_withBound_subset hsub) hp_F₂
    (.of_bound (not_isUndefined_awayZero F₁) (not_isUndefined_of_two_le_p hp_F₂)
      (roundsRTO_RAZ_inBound hsub hnt) fun _ _ _ hz hw => roundsRTO_RAZ_noOverflow hsub hnt hz hw)
    hS hO hu
end Mpfx
