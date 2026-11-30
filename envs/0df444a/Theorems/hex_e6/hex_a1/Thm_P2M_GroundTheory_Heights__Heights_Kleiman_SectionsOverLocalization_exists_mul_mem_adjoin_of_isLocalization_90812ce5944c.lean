-- Prove2me | Theorems.hex_e6.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_mul_mem_adjoin_of_isLocalization_90812ce5944c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_mul_mem_adjoin_of_isLocalization_90812ce5944c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:43:58.373215+00:00
-- url     : https://prove2.me/theorems/e6a14bce-0d5d-5d3e-8b15-69a5848a941f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists mul mem adjoin of is Localization 90812ce5944c: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exi
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists mul mem adjoin of is Localization 90812ce5944c construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization exists mul mem adjoin of is Localization 90812ce5944c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsMulMemAdjoinOfIsLocalization.lean#L11-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsMulMemAdjoinOfIsLocalization.lean#L11-L41

import Mathlib
import Definitions.hex_32.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_HypsMore
import Definitions.hex_76.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMulMemAdjoinOfIsLocalization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver chartRingOver)

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_mul_mem_adjoin_of_isLocalization_90812ce5944c {S : Type*} [CommRing S] {S' : Type*} [CommRing S'] [Algebra S S']
    {Ω : Type*} [Field Ω] [Algebra S Ω] [Algebra S' Ω] [IsScalarTower S S' Ω] (M : Submonoid S)
    [IsLocalization M S'] (s : Set Ω) {w : Ω} (hw : w ∈ Algebra.adjoin S' s) :
    ∃ m ∈ M, algebraMap S Ω m * w ∈ Algebra.adjoin S s := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«exists_mul_mem_adjoin_of_isLocalization» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_mul_mem_adjoin_of_isLocalization_90812ce5944c
