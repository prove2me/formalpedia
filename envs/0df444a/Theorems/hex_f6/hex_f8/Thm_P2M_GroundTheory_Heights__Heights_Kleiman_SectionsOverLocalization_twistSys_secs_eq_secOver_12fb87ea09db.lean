-- Prove2me | Theorems.hex_f6.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twistSys_secs_eq_secOver_12fb87ea09db
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twistSys_secs_eq_secOver_12fb87ea09db
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:17:16.66537+00:00
-- url     : https://prove2.me/theorems/f6f80b51-0d88-521f-a25f-bf85221ec7cb
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist Sys secs eq sec Over 12fb87ea09db: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist Sys secs eq
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist Sys secs eq sec Over 12fb87ea09db construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization twist Sys secs eq sec Over 12fb87ea09db property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqAlt.lean#L85-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockEqAlt.lean#L85-L106

import Mathlib
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_2d.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PHilbertPositive
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_87.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PCutRegular
import Definitions.hex_de.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqAlt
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mIdealOver mConeMapOver chartRingOver secOver secMOver)
noncomputable section
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twistSys_secs_eq_secOver_12fb87ea09db (x : Fin (N + 1) → Ω) (n : ℤ) :
    (Kleiman.twistSys F x n).secs = secOver F (IndefiniteRowSideFullHecke.Kleiman2.oneBlock x) (fun _ => n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«twistSys_secs_eq_secOver» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_twistSys_secs_eq_secOver_12fb87ea09db
