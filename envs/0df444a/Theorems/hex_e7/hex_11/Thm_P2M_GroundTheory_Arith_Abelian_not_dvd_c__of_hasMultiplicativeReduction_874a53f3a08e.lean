-- Prove2me | Theorems.hex_e7.hex_11.Thm_P2M_GroundTheory_Arith_Abelian_not_dvd_c__of_hasMultiplicativeReduction_874a53f3a08e
-- name    : P2M_GroundTheory_Arith_Abelian_not_dvd_c__of_hasMultiplicativeReduction_874a53f3a08e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:02:04.359565+00:00
-- url     : https://prove2.me/theorems/e71124ed-4133-5d4e-9e0a-3c2d3f9ca1b2
-- title:
--   P2 M Ground Theory Arith Abelian not dvd c  of has Multiplicative Reduction 874a53f3a08e: P2 M Ground Theory Arith Abelian not dvd c  of has Multiplicative Reduction 874a53f3a08e
-- statement:
--   The P2 M Ground Theory Arith Abelian not dvd c  of has Multiplicative Reduction 874a53f3a08e construction uses the P2 M Ground Theory Arith Abelian not dvd c  of has Multiplicative Reduction 874a53f3a08e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L39-L42

import Mathlib
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  {π : 𝒪} (hπ : Irreducible π)
local notation "ι" => algebraMap 𝒪 K
include hπ

theorem P2M_GroundTheory_Arith_Abelian_not_dvd_c__of_hasMultiplicativeReduction_874a53f3a08e
    (h : (W.map (algebraMap 𝒪 K)).HasMultiplicativeReduction 𝒪) : ¬π ∣ W.c₄ := by sorry

alias «GroundTheory».«Arith».«Abelian».«not_dvd_c₄_of_hasMultiplicativeReduction» := P2M_GroundTheory_Arith_Abelian_not_dvd_c__of_hasMultiplicativeReduction_874a53f3a08e
