-- Prove2me | Theorems.hex_e6.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_inv_mem_of_not_mem_locMax_b471dd9d5ba6
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_inv_mem_of_not_mem_locMax_b471dd9d5ba6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:20:44.180907+00:00
-- url     : https://prove2.me/theorems/e60aa392-99a6-5bb5-87ba-90b034a0f3a8
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization inv mem of not mem loc Max b471dd9d5ba6: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization inv mem of not me
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization inv mem of not mem loc Max b471dd9d5ba6 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization inv mem of not mem loc Max b471dd9d5ba6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L107-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L107-L115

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_inv_mem_of_not_mem_locMax_b471dd9d5ba6 {A : Subalgebra S Ω} {p : Ideal A} [hp : p.IsPrime] {z : locAlg A p}
    (hz : z ∉ locMax A p) : (z : Ω) ≠ 0 ∧ (z : Ω)⁻¹ ∈ IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«inv_mem_of_not_mem_locMax» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_inv_mem_of_not_mem_locMax_b471dd9d5ba6
