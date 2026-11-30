-- Prove2me | Theorems.hex_e6.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_chartRingOver_oneBlock_21e268054f42
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_chartRingOver_oneBlock_21e268054f42
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:50.09213+00:00
-- url     : https://prove2.me/theorems/e6e32ab3-80c1-501f-ac5e-48d2108bf42b
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div mem chart Ring Over one Block 21e268054f42: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div mem ch
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div mem chart Ring Over one Block 21e268054f42 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization div mem chart Ring Over one Block 21e268054f42 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L219-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsAmpleBaseLocalizationEq.lean#L219-L221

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

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_chartRingOver_oneBlock_21e268054f42 {n : ℕ} (h : Fin n → Ω) (l b : Fin n) :
    h b / h l ∈ chartRingOver S (IndefiniteRowSideFullHecke.Kleiman2.oneBlock h) (fun _ => l) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«div_mem_chartRingOver_oneBlock» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_div_mem_chartRingOver_oneBlock_21e268054f42
