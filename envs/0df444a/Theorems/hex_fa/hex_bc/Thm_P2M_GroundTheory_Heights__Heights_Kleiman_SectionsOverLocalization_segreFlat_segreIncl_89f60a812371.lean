-- Prove2me | Theorems.hex_fa.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreFlat_segreIncl_89f60a812371
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreFlat_segreIncl_89f60a812371
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:34:39.562035+00:00
-- url     : https://prove2.me/theorems/fabce7a8-9fb8-536f-ad7a-fe0a725e387d
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Flat segre Incl 89f60a812371: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Flat segre Incl
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Flat segre Incl 89f60a812371 construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization segre Flat segre Incl 89f60a812371 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L135-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/IsWeightedHomogeneousAevalOfHom.lean#L135-L138

import Mathlib
import Definitions.hex_14.hex_68.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreLiftVal
import Definitions.hex_98.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsWeightedHomogeneousAevalOfHom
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
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing blockWeight gradedPiece hilbFn)
noncomputable section
variable {K : Type} [Fintype K] [DecidableEq K] (ι : K → Type)
variable (R : Type*) [CommRing R]
variable {ι R}
omit [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreFlat_segreIncl_89f60a812371 (p : MRing ι R) : segreFlat ι R (segreIncl ι R p) = p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«segreFlat_segreIncl» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_segreFlat_segreIncl_89f60a812371
