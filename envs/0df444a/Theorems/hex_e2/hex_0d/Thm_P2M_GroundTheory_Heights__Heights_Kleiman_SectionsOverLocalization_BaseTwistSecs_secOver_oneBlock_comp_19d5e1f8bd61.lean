-- Prove2me | Theorems.hex_e2.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_secOver_oneBlock_comp_19d5e1f8bd61
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_secOver_oneBlock_comp_19d5e1f8bd61
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:29:56.199147+00:00
-- url     : https://prove2.me/theorems/e20d4aa8-8bb0-5a2a-bccf-ae3dd49ebf1f
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Base Twist Secs sec Over one Block comp 19d5e1f8bd61: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Base
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Base Twist Secs sec Over one Block comp 19d5e1f8bd61 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization Base Twist Secs sec Over one Block comp 19d5e1f8bd61 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEq.lean#L64-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEq.lean#L64-L78

import Mathlib
import Definitions.hex_6b.hex_bd.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisRest
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
import Definitions.hex_dc.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEq
import Theorems.hex_66.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_secOver_oneBlock_comp_0af58fe1abe2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
open GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization.BaseTwistSecs
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_secOver_oneBlock_comp_19d5e1f8bd61 {κ κ' : Type} (σ : κ' ≃ κ) (x : κ → Ω) (n : ℤ) :
    secOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock (x ∘ σ)) (fun _ => n) = secOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«BaseTwistSecs».«secOver_oneBlock_comp» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_BaseTwistSecs_secOver_oneBlock_comp_19d5e1f8bd61
