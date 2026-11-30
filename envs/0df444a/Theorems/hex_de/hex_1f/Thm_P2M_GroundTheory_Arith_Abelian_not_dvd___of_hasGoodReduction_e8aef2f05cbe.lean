-- Prove2me | Theorems.hex_de.hex_1f.Thm_P2M_GroundTheory_Arith_Abelian_not_dvd___of_hasGoodReduction_e8aef2f05cbe
-- name    : P2M_GroundTheory_Arith_Abelian_not_dvd___of_hasGoodReduction_e8aef2f05cbe
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:02:04.48252+00:00
-- url     : https://prove2.me/theorems/de1fb9b7-cc8d-506a-b01d-fc0aefa64ffc
-- title:
--   P2 M Ground Theory Arith Abelian not dvd   of has Good Reduction e8aef2f05cbe: P2 M Ground Theory Arith Abelian not dvd   of has Good Reduction e8aef2f05cbe
-- statement:
--   The P2 M Ground Theory Arith Abelian not dvd   of has Good Reduction e8aef2f05cbe construction uses the P2 M Ground Theory Arith Abelian not dvd   of has Good Reduction e8aef2f05cbe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L34-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/AbelianVarieties/KodairaNeronReduction.lean#L34-L37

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

theorem P2M_GroundTheory_Arith_Abelian_not_dvd___of_hasGoodReduction_e8aef2f05cbe (h : (W.map (algebraMap 𝒪 K)).HasGoodReduction 𝒪) :
    ¬π ∣ W.Δ := by sorry

alias «GroundTheory».«Arith».«Abelian».«not_dvd_Δ_of_hasGoodReduction» := P2M_GroundTheory_Arith_Abelian_not_dvd___of_hasGoodReduction_e8aef2f05cbe
