-- Prove2me | Theorems.hex_f9.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_forall_locIn_5d7e69861a7c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_forall_locIn_5d7e69861a7c
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:37:01.25198+00:00
-- url     : https://prove2.me/theorems/f93d58d8-345f-5c5b-8c3d-df7c8b198020
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of forall loc In 5d7e69861a7c: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of forall loc In 5d
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of forall loc In 5d7e69861a7c construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization mem of forall loc In 5d7e69861a7c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L169-L184
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L169-L184

import Mathlib
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_e2.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosedLocal
import Definitions.hex_e7.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PAmpleAffineGen
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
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
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_forall_locIn_5d7e69861a7c (B : Subalgebra S Ω) (z : Ω)
    (h : ∀ q : Ideal B, q.IsPrime → z ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn B q) : z ∈ B := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«mem_of_forall_locIn» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_mem_of_forall_locIn_5d7e69861a7c
